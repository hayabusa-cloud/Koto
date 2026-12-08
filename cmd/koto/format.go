// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bytes"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"code.hybscloud.com/koto/internal/lang"
)

func formatSource(args []string) error {
	flags := flag.NewFlagSet("fmt", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	write := flags.Bool("w", false, "replace the source file, preserving permission bits")
	check := flags.Bool("check", false, "fail if formatting would change the source; write nothing")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			fmt.Println("Usage: koto fmt [-w | -check] source.koto\n       koto fmt [-check] -\n\nFormat source with comments preserved; '-' reads standard input.\nWithout -w or -check, write formatted source to standard output.\nFormatting checks syntax, not typing or Lean proofs.\n\nFlags:")
			flags.SetOutput(os.Stdout)
			flags.PrintDefaults()
			return nil
		}
		return fmt.Errorf("fmt: %w; run 'koto fmt -h' for usage", err)
	}
	if flags.NArg() != 1 || *write && *check {
		return fmt.Errorf("fmt requires exactly one source file or '-', and at most one of -w and -check")
	}
	path := flags.Arg(0)
	if *write && path == "-" {
		return fmt.Errorf("fmt -w requires a source file, not standard input")
	}
	var source []byte
	var err error
	var info os.FileInfo
	if *write {
		info, err = os.Lstat(path)
		if err != nil {
			return err
		}
		if !info.Mode().IsRegular() {
			return fmt.Errorf("fmt -w requires a regular file: %s", path)
		}
	}
	if path == "-" {
		source, err = io.ReadAll(os.Stdin)
	} else {
		source, err = os.ReadFile(path)
	}
	if err != nil {
		return err
	}
	formatted, err := lang.Format(path, source)
	if err != nil {
		return err
	}
	changed := !bytes.Equal(source, formatted)
	if *check {
		if changed {
			return fmt.Errorf("%s needs formatting", path)
		}
		return nil
	}
	if !*write {
		_, err := os.Stdout.Write(formatted)
		return err
	}
	if !changed {
		return nil
	}
	tmp, err := os.CreateTemp(filepath.Dir(path), ".koto-format-*")
	if err != nil {
		return err
	}
	defer os.Remove(tmp.Name())
	_, writeErr := tmp.Write(formatted)
	modeErr := tmp.Chmod(info.Mode().Perm())
	closeErr := tmp.Close()
	if err := errors.Join(writeErr, modeErr, closeErr); err != nil {
		return err
	}
	return os.Rename(tmp.Name(), path)
}
