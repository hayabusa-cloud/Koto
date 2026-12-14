// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package targets_test

import (
	"os"
	"path/filepath"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func testLinkedCPP(t *testing.T, root string) {
	link := t.TempDir()
	for _, role := range []struct{ name, source, utility string }{
		{"striker", "left.koto", `["koto/roles/1",["point"],["app",1,0]]`},
		{"referee", "referee.koto", `["koto/roles/1",["point"],["app",1,["app",1,0]]]`},
	} {
		dir := t.TempDir()
		source, err := filepath.Abs(filepath.Join("..", "penalty-kick", role.source))
		if err != nil {
			t.Fatal(err)
		}
		input, err := os.ReadFile(source)
		if err != nil {
			t.Fatal(err)
		}
		write(t, dir, "Endpoint.lean", endpointCertificate(t, source, input))
		run(t, root, "lake", "env", "lean", "--run", filepath.Join(dir, "Endpoint.lean"), source, filepath.Join(dir, "endpoint.hpp"))
		cert, err := lang.UtilityTargetCertificate([]byte(role.utility), 8, "")
		if err != nil {
			t.Fatal(err)
		}
		write(t, dir, "utility.kir", role.utility)
		write(t, dir, "Utility.lean", cert)
		run(t, root, "lake", "env", "lean", "--run", filepath.Join(dir, "Utility.lean"), filepath.Join(dir, "utility.kir"), filepath.Join(dir, "utility.hpp"))

		write(t, dir, "player.cpp", `#include "endpoint.hpp"
#include "utility.hpp"
#include <array>
int point(int);
std::array<int, 3> `+role.name+`(int pc) {
    auto first = koto::KotoNext(pc, 1, 0);
    auto second = koto::KotoNext(first, 1, 0);
    return {koto::KotoOffer(pc), koto::KotoOffer(second), koto::KotoApply(0, &point)};
}
`)
		run(t, dir, "c++", "-std=c++17", "-O0", "-Wall", "-Werror", "-c", "player.cpp", "-o", filepath.Join(link, role.name+".o"))
	}

	write(t, link, "round.cpp", `#include <array>
#include <cassert>
using Result = std::array<int, 3>;
Result striker(int);
Result referee(int);
int point(int n) { return n + 1; }
int main() {
    // The striker sends left, then closes after the verdict. Two right inputs make the referee send false.
    assert((striker(0) == Result{5, 8, 1}));
    assert((referee(0) == Result{7, 4, 2}));
}
`)
	run(t, link, "c++", "-std=c++17", "-Wall", "-Werror", "-c", "round.cpp")
	for _, order := range [][2]string{{"striker.o", "referee.o"}, {"referee.o", "striker.o"}} {
		binary := filepath.Join(link, "round")
		run(t, link, "c++", order[0], order[1], "round.o", "-o", binary)
		run(t, link, binary)
	}
}
