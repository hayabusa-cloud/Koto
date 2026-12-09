// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package koto supplies the compiler's self-contained proof inputs.
// Generated programs do not import this package.
package koto

import (
	"embed"
	"io/fs"
)

//go:embed lean-toolchain lakefile.toml lake-manifest.json Proof.lean Proof/*.lean
var proofFiles embed.FS

// ProofFiles returns the mathematical library, audit, and pinned build inputs.
func ProofFiles() fs.FS { return proofFiles }

//go:embed AGENTS.md
var agentGuide string

// AgentGuide returns the user and agent instructions shipped with this compiler.
func AgentGuide() string { return agentGuide }
