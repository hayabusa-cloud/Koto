// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen

import (
	_ "embed"
	"encoding/json"
	"fmt"
	"go/format"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

//go:embed native/exchange.go.txt
var exchangeSource string

//go:embed native/exchange_framed.go.txt
var exchangeFramed string

//go:embed native/exchange_stream.go.txt
var exchangeStream string

// Exchange emits an importable resident service and its endpoint binding.
// Each direction has a single FIFO. The peer may be ahead by one turn.
func Exchange(r *lang.Role, peer, transport, pkg string, width int) (code, binding []byte, declarations string, err error) {
	if err := CheckPackage(pkg); err != nil {
		return nil, nil, "", err
	}
	var provider string
	switch transport {
	case "framed":
		provider = exchangeFramed
	case "stream":
		provider = exchangeStream
	default:
		return nil, nil, "", fmt.Errorf("expected -transport framed or stream")
	}
	if width < 1 || width > 16384 {
		return nil, nil, "", fmt.Errorf("native Boolean records require 1 to 16384 bytes")
	}
	p := r.Program
	b := Binding{Package: pkg, Host: "owner", Machine: "machine", Methods: map[string]string{
		"send.bool": "send", "recv.bool": "recv", "close": "end",
	}}
	for _, res := range p.Resources {
		b.Methods["release."+res.Name] = "release"
	}
	machine, err := GenerateGraph(p, b, lang.Unit, r.Code)
	if err != nil {
		return nil, nil, "", err
	}
	binding, err = json.Marshal(b)
	if err != nil {
		return nil, nil, "", err
	}
	budget := recordPolicy(1, 1, (width+8191)/8192, 1+(width+8190)/8192, transport == "framed")
	budget = strings.Replace(budget, "Residents:", "Observations: observations, Residents:", 1)
	owner := resident(exchangeSource, `w.host.bit = 0
	progress, done, err := w.host.cursor.Step(w.host)
	return progress, w.host.bit, done, err`, budget, ", observations int")
	constants := fmt.Sprintf("const width = %d\nvar lanes = [...]struct{name string}{{%q}}\n", width, peer)
	host, err := format.Source([]byte(b.header() + owner + "\n" + constants + provider + "\n" +
		fmt.Sprintf(serviceSource, "", "")))
	if err != nil {
		return nil, nil, "", err
	}
	declarations = strings.TrimPrefix(string(host), b.header())
	b.goHost = &lang.GoBlock{Declarations: declarations}
	code, err = b.WithHost(machine)
	return code, binding, declarations, err
}
