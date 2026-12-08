// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package endpoint

import "testing"

func TestReferee(t *testing.T) {
	const (
		returnSave = 1
		returnGoal = 2
		sendSave   = 4
		sendGoal   = 5
		recvBool   = 7
		closeRound = 8
	)
	for shot := range int32(2) {
		for dive := range int32(2) {
			var pc int32
			commit := func(offer, reply int32) {
				t.Helper()
				if got := KotoOffer(pc); got != offer {
					t.Fatalf("shot %d, dive %d: at %d got offer %d, want %d", shot, dive, pc, got, offer)
				}
				pc = KotoNext(pc, 1, reply)
			}
			commit(recvBool, shot)
			commit(recvBool, dive)
			send, result := int32(sendSave), int32(returnSave)
			if shot != dive {
				send, result = sendGoal, returnGoal
			}
			commit(send, 0)
			commit(send, 0)
			commit(closeRound, 0)
			if got := KotoOffer(pc); got != result {
				t.Fatalf("shot %d, dive %d: got result %d, want %d", shot, dive, got, result)
			}
		}
	}
}
