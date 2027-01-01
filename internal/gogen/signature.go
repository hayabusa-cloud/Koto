// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen

import (
	"go/token"
	"go/types"
	"strings"
)

// HostABI selects the Go representation of a message. A protocol can
// declare a type named bool, so the binding key alone is insufficient.
type HostABI uint8

const (
	EndpointABI HostABI = iota // Boolean values and argument-free Unit actions
	ProtocolABI                // uint32 ranks for every message
)

func (abi HostABI) signature(key string) *types.Signature {
	param := func(t types.Type) *types.Var {
		return types.NewParam(token.NoPos, nil, "", t)
	}
	progress := param(types.Typ[types.Uint64])
	err := param(types.Universe.Lookup("error").Type())
	var input *types.Tuple
	output := types.NewTuple(progress, err)
	switch {
	case abi == ProtocolABI && strings.HasPrefix(key, "send."):
		input = types.NewTuple(param(types.Typ[types.Uint32]))
	case abi == ProtocolABI && strings.HasPrefix(key, "recv."):
		output = types.NewTuple(param(types.Typ[types.Uint32]), progress, err)
	case key == "send.bool":
		input = types.NewTuple(param(types.Typ[types.Bool]))
	case key == "recv.bool":
		output = types.NewTuple(param(types.Typ[types.Bool]), progress, err)
	}
	return types.NewSignatureType(nil, nil, nil, input, output, false)
}

// Signatures reports the types required at generated calls before a host
// implementation or a method name has been selected.
func (abi HostABI) Signatures(keys []string) map[string]string {
	result := make(map[string]string, len(keys))
	for _, key := range keys {
		result[key] = abi.signature(key).String()
	}
	return result
}
