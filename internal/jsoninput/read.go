// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package jsoninput reads Koto's host contracts and replay records.
package jsoninput

import (
	jsonv1 "encoding/json"
	"encoding/json/jsontext"
	"encoding/json/v2"
	"errors"
	"fmt"
	"io"
)

// Read decodes one document. Each field may be assigned only once per
// object, including when two spellings select the same Go struct field.
func Read(r io.Reader, dst any) error {
	return read(r, dst, true, nil)
}

// ReadFields reads a subset for diagnostics before the full schema check.
// It uses the same name matching and rejects repeated assignments to dst.
func ReadFields(r io.Reader, dst any) error {
	return read(r, dst, false, nil)
}

// ReadNonNull is for schemas where omission selects a default but an
// explicit null cannot stand for a zero, an empty collection or a mode.
func ReadNonNull(r io.Reader, dst any) error {
	return read(r, dst, true, rejectNull)
}

var errNull = errors.New("unexpected null")

var rejectNull = json.UnmarshalFromFunc(func(d *jsontext.Decoder, _ any) error {
	if d.PeekKind() == 'n' {
		return errNull
	}
	// Leave the value to the standard decoder, including nested fields.
	return errors.ErrUnsupported
})

func read(r io.Reader, dst any, rejectUnknown bool, decoders *json.Unmarshalers) error {
	d := jsontext.NewDecoder(r)
	// Preserve the existing field matching rules. Map keys such as action
	// names remain case-sensitive, and underscores in field names matter.
	err := json.UnmarshalDecode(d, dst, json.WithUnmarshalers(decoders), json.RejectUnknownMembers(rejectUnknown),
		json.MatchCaseInsensitiveNames(true), jsonv1.MatchCaseSensitiveDelimiter(true))
	return finish(d, err)
}

// Check validates JSON syntax and name uniqueness when Lean interprets
// the schema directly. The caller passes on the original bytes.
func Check(r io.Reader) error {
	d := jsontext.NewDecoder(r)
	return finish(d, d.SkipValue())
}

func finish(d *jsontext.Decoder, err error) error {
	if err != nil {
		if e, ok := errors.AsType[*jsontext.SyntacticError](err); ok && e.Err == jsontext.ErrDuplicateName {
			return fmt.Errorf("duplicate field at %q", e.JSONPointer)
		}
		if e, ok := errors.AsType[*json.SemanticError](err); ok {
			switch e.Err {
			case json.ErrUnknownName:
				return fmt.Errorf("unknown field at %q", e.JSONPointer)
			case errNull:
				return fmt.Errorf("unexpected null at %q", e.JSONPointer)
			}
		}
		return err
	}
	if _, err := d.ReadToken(); err != io.EOF {
		return errors.New("expected one JSON object")
	}
	return nil
}
