// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package jsoninput_test

import (
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/jsoninput"
)

func TestReadFields(t *testing.T) {
	var record struct {
		Inputs string `json:"inputs_sha256"`
	}
	const data = `{"Inputs_SHA256":"current","other":1}`
	if err := jsoninput.ReadFields(strings.NewReader(data), &record); err != nil || record.Inputs != "current" {
		t.Fatalf("read fields: %q, %v", record.Inputs, err)
	}
	if err := jsoninput.Read(strings.NewReader(data), &record); err == nil {
		t.Fatal("full schema accepted an unknown field")
	}
	for _, invalid := range []string{
		`{"inputs_sha256":"old","Inputs_SHA256":"current"}`,
		`{"other":1,"other":2}`,
		data + ` {}`,
	} {
		if err := jsoninput.ReadFields(strings.NewReader(invalid), &record); err == nil {
			t.Errorf("accepted %s", invalid)
		}
	}
}
