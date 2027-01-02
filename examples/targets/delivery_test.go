// ©Hayabusa Cloud Co., Ltd. 2027. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package targets_test

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

// Each history starts at the installed entry. Use the actual returned pc
// as the argument of the next call. The caller checks the offer before
// committing, including when a trace ends with the wrong request.
func roundHistories(prefix string) string {
	type poll struct{ offer, committed, received, next int }
	send := poll{5, 1, 0, 1}
	retry := poll{7, 0, 1, 1}
	stop := poll{7, 1, 0, 3}
	again := poll{7, 1, 1, 2}
	repeat := poll{4, 1, 0, 6}
	close := poll{8, 1, 0, 4}
	release := poll{9, 1, 0, 5}
	var b strings.Builder
	check := func(want string, tag int, polls ...poll) {
		pc := "0"
		for _, p := range polls {
			fmt.Fprintf(&b, "%sKotoOffer(%s) == %d &&\n", prefix, pc, p.offer)
			pc = fmt.Sprintf("%sKotoNext(%s,%d,%d)", prefix, pc, p.committed, p.received)
			fmt.Fprintf(&b, "%s == %d &&\n", pc, p.next)
		}
		fmt.Fprintf(&b, "%sKotoOffer(%s) %s %d &&\n", prefix, pc, want, tag)
	}
	check("==", 0, send, retry, stop, close, release)
	check("==", 0, poll{5, 0, 0, 0}, send, retry, again, repeat, poll{7, 1, 1, 2}, repeat,
		poll{7, 0, 0, 6}, poll{7, 1, 0, 7}, poll{8, 1, 0, 8}, poll{9, 1, 0, 9})
	check("!=", 4) // wrong first send
	check("!=", 8, send, retry)
	check("!=", 5, send, again)
	check("!=", 9, send, stop)                 // release before close
	check("!=", 8, send, stop, close, release) // second close after return
	return b.String() + "true"
}

func testDelivery(t *testing.T, root string, extensions []string) {
	source, err := os.ReadFile(filepath.Join("..", "execution", "round.koto"))
	if err != nil {
		t.Fatal(err)
	}
	role, err := lang.ReadRole("round.koto", source)
	if err != nil || role == nil {
		t.Fatalf("round: %v", err)
	}
	dir := t.TempDir()
	image := lang.EncodeImage(role.Source, role.Code)
	write(t, dir, "round.koto", string(source))
	write(t, dir, "round.kir", string(image))
	write(t, dir, "Round.lean", endpointCertificate(t, "round.kir", image))
	proof := filepath.Join(dir, "Round.lean")
	input := filepath.Join(dir, "round.kir")
	for _, ext := range extensions {
		t.Run(ext, func(t *testing.T) {
			output := t.TempDir()
			name := "endpoint." + ext
			file := filepath.Join(output, name)
			run(t, root, "lake", "env", "lean", "--run", proof, input, file)
			args := []string{"env", "lean", "--run", proof, "--check", filepath.Join(dir, "round.koto"), input, file}
			if result := run(t, root, "lake", args...); !strings.Contains(result, "verified source, image and target") {
				t.Fatalf("independent replay: %s", result)
			}
			executeProbe(t, output, ext, roundHistories)
			if ext != "go" {
				return
			}
			original, err := os.ReadFile(file)
			if err != nil {
				t.Fatal(err)
			}
			for _, change := range []struct{ name, old, new string }{
				{"reply", "5, 1, 1,", "4, 1, 1,"},
				{"branch", "7, 2, 3,", "7, 3, 2,"},
				{"retry", "return pc\n", "return pc + 1\n"},
			} {
				t.Run(change.name, func(t *testing.T) {
					bad := strings.Replace(string(original), change.old, change.new, 1)
					if bad == string(original) {
						t.Fatalf("missing driver fragment %q", change.old)
					}
					write(t, output, name, bad)
					cmd := exec.CommandContext(t.Context(), "lake", args...)
					cmd.Dir = root
					result, err := cmd.CombinedOutput()
					if err == nil || !strings.Contains(string(result), "target differs from the proved endpoint driver") {
						t.Fatalf("changed driver: %v\n%s", err, result)
					}
					if got, err := os.ReadFile(file); err != nil || string(got) != bad {
						t.Fatalf("replay changed its input: %v", err)
					}
				})
			}
		})
	}
}
