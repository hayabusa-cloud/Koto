// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build linux

package framed

import "code.hybscloud.com/urex"

// Only the test harness can keep an alias across release and slot reuse.
func (h *Host) Receipt() urex.Receipt { return h.receipt }
