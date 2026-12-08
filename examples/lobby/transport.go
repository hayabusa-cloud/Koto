// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"fmt"
	"io"
	"net"

	"code.hybscloud.com/iox"
)

// This demonstration stream yields to the next poll after each real TCP
// transfer. The endpoint owner counts the writes before handing off the port.
type receiptCuts struct {
	io.ReadWriteCloser
	ballots, receipts int
}

func (s *receiptCuts) Read(b []byte) (int, error) {
	n, err := s.ReadWriteCloser.Read(b)
	if n > 0 && err == nil {
		err = iox.ErrWouldBlock
	}
	return n, err
}

func (s *receiptCuts) Write(b []byte) (int, error) {
	n, err := s.ReadWriteCloser.Write(b)
	for _, octet := range b[:n] {
		if octet == 0xa5 {
			s.receipts++
		} else {
			s.ballots++
		}
	}
	if n > 0 && err == nil {
		err = iox.ErrMore
	}
	return n, err
}

// Each edge has exactly two endpoints. The demonstration binds TCP only to
// loopback and closes the temporary listener as soon as the pair is connected.
func streams(ctx context.Context, transport string) (io.ReadWriteCloser, io.ReadWriteCloser, error) {
	switch transport {
	case "pipe":
		left, right := net.Pipe()
		return left, right, nil
	case "sess":
		return sessionPair(ctx)
	case "receipt-cuts":
		left, right, err := streams(ctx, "tcp")
		if err != nil {
			return nil, nil, err
		}
		return &receiptCuts{ReadWriteCloser: left}, &receiptCuts{ReadWriteCloser: right}, nil
	case "tcp":
		var lc net.ListenConfig
		ln, err := lc.Listen(ctx, "tcp4", "127.0.0.1:0")
		if err != nil {
			return nil, nil, err
		}
		defer ln.Close()
		stop := context.AfterFunc(ctx, func() { ln.Close() })
		defer stop()
		var dial net.Dialer
		left, err := dial.DialContext(ctx, "tcp4", ln.Addr().String())
		if err != nil {
			return nil, nil, err
		}
		right, err := ln.Accept()
		if err != nil {
			left.Close()
			return nil, nil, err
		}
		return left, right, nil
	default:
		return nil, nil, fmt.Errorf("unknown transport %q (use pipe, tcp, receipt-cuts, or sess)", transport)
	}
}
