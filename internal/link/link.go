// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package link checks finite endpoints and recurring roles under rendezvous
// or FIFO delivery and builds certificates for the Lean checker.
package link

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"code.hybscloud.com/koto/internal/jsoninput"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

// Role can pin the peer of each successive local session action.
type Role struct {
	Name   string    `json:"name"`
	Source string    `json:"source"`
	Peers  []*string `json:"peers"`
}

func (r Role) peerHint(action int) *string {
	if r.Peers == nil {
		return nil
	}
	return r.Peers[action]
}

type Manifest struct {
	Format string `json:"format"`
	Roles  []Role `json:"roles"`
}

type Result struct {
	Name            string     `json:"name"`
	Source          string     `json:"source"`
	SourceSHA256    string     `json:"source_sha256"`
	InferredActions []int      `json:"inferred_actions,omitempty"` // one-based wire actions
	Value           lang.Value `json:"value"`
}

type Message struct {
	Sender    string     `json:"sender"`
	Recipient string     `json:"recipient"`
	Value     lang.Value `json:"value"`
}

type Report struct {
	Format       string          `json:"format"`
	Participants []Result        `json:"participants"`
	Messages     []Message       `json:"messages"`
	Proof        verify.Evidence `json:"proof"`
}

type endpoint struct {
	lang.Endpoint
	resultType lang.Type
	tree       *lang.Tree
	peers      []int
	hash       string
	raw        []byte
}

type move struct {
	sender    int
	recipient int // -1 for close or release
	value     lang.Value
}

// Read resolves sources relative to the manifest. Reusing a file at several
// roles creates a separate initial state at each occurrence.
func Read(path string) (Manifest, error) {
	manifest, _, err := readManifest(path)
	return manifest, err
}

func readManifest(path string) (Manifest, []byte, error) {
	var manifest Manifest
	data, err := readJSON(path, &manifest)
	if err != nil {
		return manifest, nil, err
	}
	if manifest.Format != "koto/link/1" || len(manifest.Roles) == 0 {
		return manifest, nil, fmt.Errorf("%s: expected format koto/link/1 and at least one role", path)
	}
	return manifest, data, nil
}

func readJSON(path string, dest any) ([]byte, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	if err := decodeJSON(path, data, dest); err != nil {
		return nil, err
	}
	return data, nil
}

func decodeJSON(path string, data []byte, dest any) error {
	read := jsoninput.Read
	switch dest.(type) {
	case *cutFile, *changeFile:
		// Here zero is a known count. Network manifests separately allow
		// null to ask the linker to infer a peer.
		read = jsoninput.ReadNonNull
	}
	if err := read(bytes.NewReader(data), dest); err != nil {
		return fmt.Errorf("%s: %w", path, err)
	}
	return nil
}

// Prepare checks declarations and constructs a candidate Lean certificate.
// The caller submits the certificate to the pinned kernel before reporting success.
func Prepare(path string) (Report, string, error) {
	net, err := load(path)
	if err != nil {
		return Report{}, "", err
	}
	return preparePairing(net)
}

func preparePairing(net network) (Report, string, error) {
	moves, values, err := schedule(net.endpoints, net.roles)
	if err != nil {
		return Report{}, "", err
	}
	report := Report{Format: "koto/link-result/1", Participants: net.results(values), Messages: []Message{}}
	for _, moved := range moves {
		if moved.recipient >= 0 {
			report.Messages = append(report.Messages, Message{net.roles[moved.sender].Name, net.roles[moved.recipient].Name, moved.value})
		}
	}
	return report, certificate(net.endpoints, moves, values, net.roles, net.wiring), nil
}

type network struct {
	manifest  []byte
	roles     []Role
	endpoints []endpoint
	wiring    *wiringProof
}

func load(path string) (network, error) {
	m, raw, err := readManifest(path)
	if err != nil {
		return network{}, err
	}
	return bindPeers(m, raw, func(_ int, r Role) (endpoint, error) { return readRole(path, r) })
}

func bindPeers(m Manifest, raw []byte, read func(int, Role) (endpoint, error)) (network, error) {
	index := make(map[string]int, len(m.Roles))
	for i, r := range m.Roles {
		if _, found := index[r.Name]; found || strings.TrimSpace(r.Name) == "" {
			return network{}, fmt.Errorf("role %d: missing or duplicate name %q", i, r.Name)
		}
		index[r.Name] = i
	}
	endpoints := make([]endpoint, len(m.Roles))
	for i, r := range m.Roles {
		ep, err := read(i, r)
		if err != nil {
			return network{}, err
		}
		if r.Peers != nil && len(ep.Program.Session) != len(r.Peers) {
			return network{}, fmt.Errorf("role %q has %d session actions and %d peer bindings", r.Name, len(ep.Program.Session), len(r.Peers))
		}
		peers := make([]int, len(ep.Program.Session))
		for j := range peers {
			hint := r.peerHint(j)
			if hint == nil {
				peers[j] = unbound
				continue
			}
			name := *hint
			peer, exists := index[name]
			if !exists || peer == i {
				return network{}, fmt.Errorf("role %q action %d: invalid peer %q", r.Name, j+1, name)
			}
			peers[j] = peer
		}
		ep.peers = peers
		endpoints[i] = ep
	}
	wiring, err := inferPeers(endpoints, m.Roles)
	if err != nil {
		return network{}, err
	}
	return network{manifest: raw, roles: m.Roles, endpoints: endpoints, wiring: wiring}, nil
}

func relativeTo(file, path string) string {
	if filepath.IsAbs(path) {
		return path
	}
	return filepath.Join(filepath.Dir(file), path)
}

func readRole(manifest string, r Role) (endpoint, error) {
	path := relativeTo(manifest, r.Source)
	data, err := os.ReadFile(path)
	if err != nil {
		return endpoint{}, fmt.Errorf("role %q: %w", r.Name, err)
	}
	input, err := lang.ReadEndpoint(path, data)
	if err != nil {
		return endpoint{}, err
	}
	tree, out, err := input.Elaborate()
	if err != nil {
		return endpoint{}, fmt.Errorf("role %q: %w", r.Name, err)
	}
	if out.HasSession || len(out.Resources) != 0 {
		return endpoint{}, fmt.Errorf("role %q returns with an open session or owned resources", r.Name)
	}
	return endpoint{Endpoint: input, resultType: out.Type, tree: tree, hash: verify.Digest(data), raw: data}, nil
}

func (net network) results(values []lang.Value) []Result {
	results := make([]Result, len(net.roles))
	for i, r := range net.roles {
		result := Result{Name: r.Name, Source: r.Source, SourceSHA256: net.endpoints[i].hash, Value: values[i]}
		for j := range net.endpoints[i].peers {
			if r.peerHint(j) == nil {
				result.InferredActions = append(result.InferredActions, j+1)
			}
		}
		results[i] = result
	}
	return results
}

type cursor struct {
	node  *lang.Tree
	peers []int
}

func schedule(endpoints []endpoint, roles []Role) ([]move, []lang.Value, error) {
	current := make([]cursor, len(endpoints))
	for i, e := range endpoints {
		current[i] = cursor{e.tree, e.peers}
	}
	var moves []move
	for {
		changed := false
		finished := 0
		for i := range current {
			c := &current[i]
			node := c.node
			if node.Kind == "return" {
				finished++
				continue
			}
			a := node.Action
			switch a.Kind {
			case "close", "release":
				moves = append(moves, move{sender: i, recipient: -1})
				c.node = node.Next
			case "recv":
				continue
			case "send":
				j := c.peers[0]
				receiver := &current[j]
				if receiver.node.Kind == "return" || receiver.node.Action.Kind != "recv" || receiver.peers[0] != i {
					continue
				}
				if a.Value.Type != receiver.node.Action.Payload {
					return nil, nil, fmt.Errorf("wire %s -> %s: sent %s, expected %s", roles[i].Name, roles[j].Name, a.Value.Type, receiver.node.Action.Payload)
				}
				moves = append(moves, move{i, j, a.Value})
				next := receiver.node.Next
				if receiver.node.Kind == "receive" && !a.Value.Bool {
					next = receiver.node.No
				}
				c.node, c.peers = node.Next, c.peers[1:]
				receiver.node, receiver.peers = next, receiver.peers[1:]
			}
			changed = true
		}
		if finished == len(current) {
			values := make([]lang.Value, len(current))
			for i, c := range current {
				values[i] = c.node.Value
			}
			return moves, values, nil
		}
		if !changed {
			var blocked []string
			for i, c := range current {
				if c.node.Kind == "return" {
					continue
				}
				op := "receive from"
				if c.node.Action.Kind == "send" {
					op = "send to"
				}
				action := len(endpoints[i].peers) - len(c.peers) + 1
				blocked = append(blocked, fmt.Sprintf("role %q action %d (%s %q)",
					roles[i].Name, action, op, roles[c.peers[0]].Name))
			}
			// A maximal prefix can certify that no other order goes further.
			return moves, nil, fmt.Errorf("no matching rendezvous for %s", strings.Join(blocked, ", "))
		}
	}
}
