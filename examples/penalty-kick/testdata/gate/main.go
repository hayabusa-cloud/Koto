// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

// The example builds this host with each room's generated Go endpoint.
package main

import (
	"encoding/json"
	"os"

	"example.com/room/endpoint"
)

// The host carries two choices into the gate and reports both sends and the
// return value separately. Only the generated endpoint knows the gate rule.
func main() {
	const (
		returnFalse = 1
		returnTrue  = 2
		sendFalse   = 4
		sendTrue    = 5
		receiveBool = 7
		closeGate   = 8
	)
	var choices [2]int32
	if err := json.Unmarshal([]byte(os.Args[1]), &choices); err != nil {
		panic(err)
	}
	var pc int32
	for _, choice := range choices {
		if endpoint.KotoOffer(pc) != receiveBool {
			panic("expected a player choice")
		}
		pc = endpoint.KotoNext(pc, 1, choice)
	}
	var answers [3]bool
	for i := range 2 {
		send := endpoint.KotoOffer(pc)
		if send != sendFalse && send != sendTrue {
			panic("expected a gate reply")
		}
		answers[i] = send == sendTrue
		pc = endpoint.KotoNext(pc, 1, 0)
	}
	if endpoint.KotoOffer(pc) != closeGate {
		panic("expected the gate to close")
	}
	pc = endpoint.KotoNext(pc, 1, 0)
	result := endpoint.KotoOffer(pc)
	if result != returnFalse && result != returnTrue {
		panic("expected a gate result")
	}
	answers[2] = result == returnTrue
	if err := json.NewEncoder(os.Stdout).Encode(answers); err != nil {
		panic(err)
	}
}
