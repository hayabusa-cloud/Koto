// ©Hayabusa Cloud Co., Ltd. 2027. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package verify

import (
	"bytes"
	"encoding/json"
	"errors"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/jsoninput"
	"code.hybscloud.com/koto/internal/lang"
)

// GoRecord accompanies a host-bound Go target and its Lean certificate.
type GoRecord struct {
	Format        string             `json:"format"`
	SourceSHA256  string             `json:"source_sha256"`
	BindingSHA256 string             `json:"binding_sha256"`
	TargetSHA256  string             `json:"target_sha256"`
	Proof         Evidence           `json:"proof"`
	Host          gogen.HostEvidence `json:"host_typing"`
	Residual      lang.Residual      `json:"residual"`
	Guarantees    []string           `json:"checked"`
	Assumptions   []string           `json:"assumptions"`
}

// CanonicalBytes returns the report as written beside the Go target.
func (r GoRecord) CanonicalBytes() ([]byte, error) {
	data, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		return nil, err
	}
	return append(data, '\n'), nil
}

// CheckEmbeddedReport checks the exact bytes when the Go host embeds the
// report. The report cannot contain a digest of itself.
func (r GoRecord) CheckEmbeddedReport(data []byte) error {
	for _, role := range r.Host.EmbeddedOutputs {
		if role != "report" {
			continue
		}
		want, err := r.CanonicalBytes()
		if err != nil {
			return err
		}
		if !bytes.Equal(data, want) {
			return errors.New("embedded compilation report differs from its canonical bytes")
		}
		break
	}
	return nil
}

// DecodeGoRecord checks the same schema for validation, rebuild and replay.
// Callers still need to compare the record with the selected build.
func DecodeGoRecord(data []byte) (GoRecord, error) {
	var record GoRecord
	err := jsoninput.Read(bytes.NewReader(data), &record)
	return record, err
}
