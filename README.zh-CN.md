# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![基准测试](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go 测试覆盖率报告](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![命令行参考](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | **简体中文** | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

将多人游戏协议编译为 Go、C#、C++17、TypeScript 或 WebAssembly 代码。

## 概览

Koto 是一套用于组合多人游戏协议的类型化中间表示（IR）和编译器，采用由完成事件驱动的 I/O 模型。

一次[点球](#双人点球)需要四条消息。射手把射门方向发给裁判，守门员把扑救方向发给裁判，裁判再分别把判定发给两人。少发一条回复，就有一方还在等。两条回复要是相互矛盾，同一脚球就可能在射手看来进了，在守门员看来却被扑出了。

在 Koto 中，每个参与者的程序称为*端点*，描述它按什么顺序收发哪些消息，以及拥有哪些资源。有了裁判的端点，`koto check` 就能发现漏发的回复。

判定不一致更难察觉，因为两条回复的类型都是正确的 `Bool`。用 `koto link` 把三个端点连起来，就能在启动服务器之前看到全部四条消息，[根据射门和扑救方向核对双方收到的判定](#对照双方的判定)。

用这三个端点就能[生成服务端和客户端代码](#生成服务端和客户端代码)。生成的代码决定下一步做什么，应用程序负责执行 I/O 并报告操作何时完成。[网络示例](#生成-go-服务和两个客户端)中的 Go 服务使用 [code.hybscloud.com](https://code.hybscloud.com/) 的 I/O 运行时 `urex`，与 TypeScript 和 WebAssembly 客户端通信。

[安装](#安装) · [试踢一球](#双人点球) · [与编程智能体协作](#让编程智能体使用-koto) · [接入宿主](#让宿主执行端点的-io) · [更多示例](#多人游戏示例) · [阅读规范](#阅读语言规范)

## 安装

请安装 Go 1.27 或更高版本，以及用于管理 Lean 版本的 [elan](https://lean-lang.org/install/)。将 Go 的可执行文件目录（`GOBIN`，默认为 `$(go env GOPATH)/bin`）加入 `PATH`。

Koto 使用 Lean 验证程序证书。首次检查时，Lean 需要构建 Koto 的证明库，可能耗时几分钟。启用缓存后，后续检查可以复用已编译的模块。

```sh
export LAKE_ARTIFACT_CACHE=true
```

### 从源码安装

要运行本页示例，请使用与示例配套的编译器。在 [Koto 仓库](https://github.com/hayabusa-cloud/Koto)根目录执行以下命令。

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

先试试[自带的点球示例](examples/penalty-kick/round.json)。射手向左射门，守门员向右扑。查看 `messages` 的最后两项，两条回复都是 `true`，表示进球。

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

### 只安装命令行工具

无需克隆仓库也能试用 Koto。在空目录中安装已发布的命令行工具。

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
GOWORK=off go install code.hybscloud.com/koto/cmd/koto
koto guide
```

执行 `koto guide` 给出的 `elan toolchain install` 命令，再运行 `koto doctor`。接下来请按 `koto guide` 中的点球和编译示例操作，其中的命令与已安装的版本一致。

## 双人点球

射手和守门员各选一个方向，左为 `true`，右为 `false`。方向不同就进球。双方应收到相同的判定，`true` 表示进球，`false` 表示扑出。

### 先检查一个角色

新建一个目录，将[裁判的端点](examples/penalty-kick/referee.koto)保存为 `referee.koto`。

```text
session ?Bool.?Bool.!Bool.!Bool.end;
recv Bool as shotLeft;
recv Bool as diveLeft;
let goal = shotLeft != diveLeft;
send goal;
send goal;
close;
return goal;
```

第一行是裁判的*会话类型*。`?Bool` 表示接收一个布尔值，`!Bool` 表示发送一个布尔值。收两次、发两次后到达 `end`，裁判就可以关闭会话。`let goal = shotLeft != diveLeft;` 这一行定义了进球规则。

```sh
koto check -timeout 30m -json referee.koto
```

[报告](tooling.md#machine-readable-results)显示裁判返回布尔值（`result_type` 为 `Bool`），并已关闭会话（`residual.HasSession` 为 `false`）。试着删掉第一次回复。下面的命令通过标准输入把修改后的程序交给 Koto，原文件保持不变。

```sh
sed '5d' referee.koto | koto check -
```

Koto 会报告 `close requires the end session`，因为裁判还欠一条回复。

### 进球与扑救

两名球员的程序都只需发送方向，再把裁判的判定作为返回值。先写选择左边的程序，保存为 `left.koto`。

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

让射手运行这份程序。给守门员复制一份，把发送的方向改为右边。

```sh
sed 's/send true;/send false;/' left.koto > right.koto
```

将角色配置保存为 `round.json`。`peers` 按裁判收发消息的顺序列出四个通信对象。裁判先接收射手的方向，也先回复射手。每名球员各发一次、收一次，因此 Koto 能[推断出两处 `null` 都指向守门员](realization/linking.md#which-peers-follow-from-the-declarations)。

```json
{
  "format": "koto/link/1",
  "roles": [
    {"name": "referee", "source": "referee.koto", "peers": ["striker", null, "striker", null]},
    {"name": "striker", "source": "left.koto"},
    {"name": "keeper", "source": "right.koto"}
  ]
}
```

运行 `koto link`，这一球会进。再让守门员和射手运行相同的程序。两人都选左边，球就被扑出了。

```sh
koto link round.json
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link save.json
```

### 对照双方的判定

如果裁判发了两条回复，却判错了其中一条呢？复制一份裁判程序，让它总是告诉射手「进球」，再重放刚才被扑出的点球。

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]koto/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

两项检查都通过了。裁判发出了两个布尔值，双方各收到一个。要找出错误，请看链接报告中的 `messages`。前两条消息给出射门和扑救方向。根据这两个方向算出正确判定，再核对最后两条消息中每个 `recipient` 收到的 `value.Bool`。

| 配置 | 射门 / 扑救 | 应判结果 | 射手收到 | 守门员收到 | 裁判返回 |
| --- | --- | --- | --- | --- | --- |
| `round.json` | 左 / 右 | 进球（`true`） | `true` | `true` | `true` |
| `save.json` | 左 / 左 | 扑出（`false`） | `false` | `false` | `false` |
| `split.json` | 左 / 左 | 扑出（`false`） | `true` | `false` | `false` |

在 `split.json` 中，`participants` 里的裁判返回值正确，射手收到的判定却错了。只比较两条回复也有遗漏。如果球被扑出后两人都收到“进球”，双方的判定仍然一致。

[计分测试](examples/penalty-kick/round_test.go)读取的是 `examples/penalty-kick/` 中的程序。在仓库根目录运行测试，即可对四种方向组合逐一核对两条回复和三个返回值。

```sh
GOWORK=off go test -run '^TestPenaltyKick$' -v ./examples/penalty-kick
```

## 生成服务端和客户端代码

以下命令使用[从源码安装](#从源码安装)的编译器。如果 `koto check -h` 中没有 `-target`，请运行 `koto guide`，参照其中的编译示例操作。

回到存放点球程序的目录，将最初的裁判程序编译为 Go，射手程序编译为 TypeScript，守门员程序编译为 WebAssembly。输出文件的扩展名决定编译目标。

```sh
koto compile -o referee.go referee.koto
koto compile -o striker.ts left.koto
koto compile -o keeper.wasm right.koto

koto check -target referee.go referee.koto
koto check -target striker.ts left.koto
koto check -target keeper.wasm right.koto
go build referee.go
```

`koto check -target` 根据源程序验证每个生成文件及其证书。要生成[原生客户端](examples/penalty-kick/README.md#compile-the-striker-for-a-client)，请用 `.cs` 生成 C# 代码，或用 `.hpp` 生成 C++17 头文件。

`go build` 将裁判编译为 Go 包，由服务器提供 I/O 循环。如果两个球员也使用 Go，请把三个程序分别放在不同的包中，因为它们都定义了 `KotoOffer` 和 `KotoNext`。

### 导出可移植端点

生成代码只需要 `.koto` 文件。如果两个客户端需要使用相同的指令地址，就用 `koto ir` 将端点导出一次。生成的 `.kir` 文件保存了源码和指令图。请将 `striker.kir` 和它的证书 `striker.kir.proof.lean` 一起保存。

```sh
koto ir -o striker.kir left.koto
koto ir -check -o striker.kir left.koto
```

`koto ir -check` 根据完整的源码文本验证指令图及其证书。同一份源码可以有[多种有效的指令布局](realization/endpoint-ir.md#check-an-installed-layout)。要让 TypeScript 和 WebAssembly 版的射手使用同一种布局，就用 `striker.kir` 分别编译这两个版本。

```sh
koto compile -o replay.ts striker.kir
koto compile -o striker.wasm striker.kir
koto check -target replay.ts striker.kir
koto check -target striker.wasm striker.kir
cmp striker.ts replay.ts
```

这里 `cmp` 没有输出，两个 TypeScript 文件逐字节相同。它们的[证书](realization/endpoint-ir.md#project-to-a-host-driven-target)记录了各自的输入。`striker.ts` 来自 `left.koto`，`replay.ts` 来自 `striker.kir`。

### 等待裁判的判定

运行射手端点的应用程序就是它的宿主。宿主从地址 0 开始，用 `KotoOffer(pc)` 读取下一步操作，再用 `KotoNext(pc, committed, received)` 报告结果。在[这个指令布局](realization/endpoint-ir.md#project-to-a-host-driven-target)中，射手在地址 1 等待判定。

`received` 为零，可能表示球被扑出，也可能只是还没收到回复。看 `committed` 这一位就能区分两者。

| 接收情况 | 调用 | 下一条指令的地址 | 下一步 |
| --- | --- | ---: | --- |
| 尚未收到 | `KotoNext(1, 0, 0)` | 1 | 继续等待判定 |
| 进球 | `KotoNext(1, 1, 1)` | 2 | 关闭会话，返回 `true` |
| 扑出 | `KotoNext(1, 1, 0)` | 4 | 关闭会话，返回 `false` |

<details>
<summary>用 Node.js 24 试运行两个客户端</summary>

回到生成 `replay.ts` 和 `striker.wasm` 的目录，用 Node.js 24 分别试一下这三种调用。两个版本都会输出 `1 2 4`。

```sh
node --input-type=module <<'JS'
import { readFile } from 'node:fs/promises'
import * as striker from './replay.ts'

const { instance } = await WebAssembly.instantiate(await readFile('striker.wasm'))
for (const { KotoNext } of [striker, instance.exports]) {
  console.log(KotoNext(1, 0, 0), KotoNext(1, 1, 1), KotoNext(1, 1, 0))
}
JS
```

</details>

## 让编程智能体使用 Koto

把两个球员程序用到一个有两间密室的谜题里。每人仍然发出一个选择，等待判定。只有门的程序需要知道哪种组合能开门。

把[一条规则](intake.md#give-a-coding-agent-one-decision)、`left.koto` 和 `right.koto` 交给智能体。让它先读项目说明，再运行 `koto guide` 查看 [Koto 工作流程](AGENTS.md)。如果新项目中还没有 `AGENTS.md`，可以把指南保存到这个文件。

```sh
koto guide > AGENTS.md
```

> 每人选择太阳（`left.koto`，`true`）或月亮（`right.koto`，`false`）。只有两人选了相同的符号，第一扇门才打开。把判定发给双方，并返回该判定。`true` 表示开门。
>
> 先写 `gate.koto`，运行 `koto check -json gate.koto`。用 `koto link` 试遍四种组合，按规则核对两条回复和三个返回值。若有出入，在 Koto 源码里修正。
>
> 用 `koto ir` 和 `koto ir -check` 导出并验证指令图。将门编译成 Go 代码，两种选择都编译成 TypeScript 和 WebAssembly。用生成的代码重放四种情况。

第二扇门在符号不同时打开。让智能体复制第一扇门的程序，在副本中修改一行，再次检查四种组合。只需重新生成 Go 代码。

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

[双房间示例](examples/penalty-kick/gate.md)读取[第一扇门的程序](examples/penalty-kick/gate.koto)，在临时目录中生成第二扇门的版本。请保留示例文件的原始内容。安装 Node.js 24，确保 `PATH` 中有 `koto`，然后从仓库根目录运行脚本。

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

对比 `first sun sun open` 和 `second sun sun closed`。四种组合的结果都反了过来。改动只涉及 Go 服务端的门，两个房间共用同一套 TypeScript 和 WebAssembly 客户端。

## 让宿主执行端点的 I/O

宿主负责选择传输方式、识别对端、跟踪尚未完成的 I/O。Koto 可以把下一步操作交给宿主执行，也可以直接调用已有的 Go 方法，或根据链接后的协议生成 Go 服务。

| 已有的程序 | 命令 | 生成的代码 |
| --- | --- | --- |
| 单个端点 | `koto compile` | 由宿主逐步驱动的端点 |
| 已有 I/O 方法的 Go 宿主 | `koto compile -binding host.json -host .` | 直接调用这些方法的 [`Step` 方法](#从消息到-go-方法) |
| 已链接的 `protocol` 角色 | `koto link -protocol -role` | [能核对发送方和交互编号的端点](#生成-go-服务和两个客户端) |
| 在 `urex` 上运行的已链接角色 | 加上 `-transport framed` 或 `-transport stream` | 默认生成 Go 命令行程序，加上 `-package` 则生成可导入的 Go 包 |

后续示例都在[仓库根目录](#从源码安装)运行。[宿主指南](AGENTS.md#install-the-host-runtime)介绍了如何安装 Go 运行时依赖。

### 从消息到 Go 方法

裁判什么时候可以复用发送判定的缓冲区？即使球员已读完所有字节，运行时也可能仍在使用缓冲区。这个[发送端](examples/framed/send.koto)将关闭输出和释放缓冲区分成两步。

```text
resource buffer payload;
session !Bool.end;
send true;
close;
release payload;
return true;
```

`koto ir` 生成四条指令。`koto compile` 根据[绑定文件](examples/framed/host.json)生成 `Step` 方法，直接调用 [Go 宿主](examples/framed/host.go)的方法并返回 `(progress, result, done, err)`。宿主用 `urex` 实现三个 I/O 操作。

| 地址 | `send.kir` 中的指令 | 生成的 Go 代码 | `urex` 方法 |
| ---: | --- | --- | --- |
| 0 | `["send",true,1]` | `host.SendBool(true)` | `Framed.TrySend` |
| 1 | `["close",2]` | `host.CloseOutput()` | `Framed.End` |
| 2 | `["release",0,3]` | `host.ReleasePayload()` | `Receipt.Return` |
| 3 | `["return",true]` | `return 0, true, true, nil` | — |

`Framed.TrySend` 接受一帧后，宿主会拿到一张回执。待 `urex` 释放缓冲区后，宿主归还回执，腾出记录槽位。若 `Step` 返回 `iox.ErrWouldBlock`，工作协程从[保存的地址](examples/framed/README.md#what-to-retry)就能知道哪一步还没完成。

| 地址 | 等待原因 | 重试的操作 |
| ---: | --- | --- |
| 0 | 唯一的记录槽位仍由上一帧占用。 | 等宿主归还上一帧的回执后，再发送判定。 |
| 2 | 运行时已接受判定帧，仍在使用它的缓冲区。 | 归还这一帧的回执。 |

[回环测试](examples/framed/send_test.go)特意用 8,193 字节编码 `true`，让最后一个字节独占一块。对端已经读完整帧，而运行时尚未处理最后一次完成通知，测试就在此时暂停。接手的工作协程从地址 2 继续，通过原来的 I/O 所有者归还回执，判定只发送一次。

<details>
<summary>在 Linux 上运行发送端，与手写的 Go 实现对照</summary>

在启用 `io_uring` 的 Linux 6.18 或更高版本上，通过 TCP 回环比较生成的发送端与手写版本。竞态检测器需要 C 编译器。[从指令图构建并验证发送端](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramed(ReceiptReuse|Send)$' -v .
```

在 `TestFramedReceiptReuse` 中，宿主归还上一帧的回执后，发送端从地址 0 重试。新帧复用了同一个槽位，但旧回执的副本无法释放新帧。

</details>

### 把钥匙留到下次进门

地牢只向队员开放几秒。带钥匙的玩家只要在开放期间到达，即使回复迟到也能进门。来早了的玩家则可以保留钥匙，下次再用。

```text
role Gate {
  type Visit = (foundKey: Bool, mayEnter: Bool);
  type Turn = (open: Bool, keep: Bool);
  fn decide(ready: Bool, allowed: Bool): Turn = Turn(ready && allowed, ready && !allowed);
  fn enter(held: Bool, v: Visit): Turn = decide(held || v.foundKey, v.mayEnter);
  reduce enter(false, Visit(true, false));
  reduce fn holding(v: Visit): Turn = enter(true, v);
  serve(false, enter) {
    law access(held, v, t) = t.open == ((held || v.foundKey) && v.mayEnter);
    law inventory(held, v, t) = t.keep == ((held || v.foundKey) && !t.open);
  }
}
```

`serve` 每次接收一条 `Visit` 消息，发回 `open` 的值，并把 `keep` 的值带到下一轮。Koto 会对玩家持钥状态和到访信息的全部八种组合检查两条[定律](realization/roles.md#check-a-service)。第一条 `reduce` 得到 `Turn(false, true)`。玩家找到一把钥匙，虽然未能入场，但仍保留这把钥匙。

[房间](examples/framed/gate/room.go)用 `tempo` 跟踪队伍成员和开放时段。玩家到达时，[`NewVisit`](examples/framed/gate/gate.koto) 把入场资格记在 `mayEnter` 中。房间通过 `sess` 发送这次访问的数据。[Go 宿主](examples/framed/gate/host.go)用 `takt` 将 `kont` 挂起的操作提交给 `urex`。如果发送槽被占用，原来的判定会保留下来，等待重试。

第一条命令检查两条定律，并验证[内部归约最多连续执行两步](realization/roles.md#bound-internal-work)。第二条命令在 [Linux 上运行实测](examples/framed/README.md#run)。

```sh
koto check -max-silent 2 examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestGate$' -v .
```

[测试](examples/framed/gate_test.go)保留第一次回复的回执，直到玩家第二次到访时入口再次关闭。玩家依次看到**门关、门开、门关**。第二次到访用掉了之前留下的钥匙。入口再开放时，玩家得另找一把。[编译并检查这条规则](examples/framed/README.md#carry-a-key-between-visits)

## 生成 Go 服务和两个客户端

Ada 和 Bo 争夺最后一件物品。[服务端](examples/framed/testdata/award/table.koto)优先把物品分给北席玩家，结果与请求到达的先后无关。[Ada 坐北席，Bo 坐南席](examples/framed/testdata/award/round.json)，两个客户端都应看到 `Won(Ada)`。

在 Linux 上，从同一份角色配置生成三个角色的代码。[Go 包](realization/ports.md#run-a-role-inside-a-go-service)使用 `urex.Framed`，TypeScript 和 WebAssembly 客户端则由各自的宿主[选择传输方式](realization/ports.md#bind-a-custom-transport)。

```sh
export LAKE_ARTIFACT_CACHE=true
out=$(mktemp -d)
cp examples/framed/go.mod examples/framed/go.sum "$out/"
round=examples/framed/testdata/award/round.json
mkdir "$out/award"
koto link -timeout 30m -protocol -role table -transport framed -package award -o "$out/award/table.go" "$round"
koto link -protocol -role north -o "$out/north.ts" "$round"
koto link -protocol -role south -o "$out/south.wasm" "$round"
koto link -protocol -role south -check -o "$out/south.wasm" "$round"
GOWORK=off go -C "$out" build ./award
```

### 核对回复来自谁

两条回复的值相同。为了把消息交给正确的玩家，宿主根据连接识别发送方，并提供交换编号。Ada 的客户端等待服务端对第 2 号交换的回复。第 3 号属于 Bo。

<details>
<summary>依次尝试交换编号错误、发送方错误和完全匹配的回复</summary>

在同一终端中用 Node.js 24 模拟三次投递。调度表中两条回复的 `rank` 都是 `1`，表示 `Won(Ada)`。三次投递的区别只在于发送方和交互编号。

```sh
koto link -protocol "$round" > "$out/schedule.json"
(cd "$out" && node --input-type=module <<'JS'
import { readFileSync } from 'node:fs'
import { Endpoint } from './north.ts'

const { schedule } = JSON.parse(readFileSync('schedule.json', 'utf8'))
const sent = (from, to) => schedule.find(s =>
  s.role === from && s.peer === to && s.action.startsWith('send.'))

const bid = sent('north', 'table')
const toAda = sent('table', 'north')
const toBo = sent('table', 'south')
const table = bid.peer_code
const south = toBo.peer_code

const north = new Endpoint()
north.KotoCommitExchange(bid.exchange, table, 0)

const deliver = (reply, sender) =>
  north.KotoCommitExchange(reply.exchange, sender, reply.rank)

const wrongExchange = deliver(toBo, table)
const wrongSender = deliver(toAda, south)
const accepted = deliver(toAda, table)
console.log(wrongExchange, wrongSender, accepted)
JS
)
```

程序输出 `0 0 1`。第一条回复来自裁判，收件人却是 Bo。第二条回复的交互编号与 Ada 等待的一致，发送方却是南席。前两次，Ada 的客户端都继续等待。只有回复来自裁判且交互编号匹配时，客户端才执行下一条指令。

</details>

### 回复丢失后如何继续

即使裁判已经做出判定，第一条回复也可能丢失，而 I/O 运行时还在使用发送缓冲区。接手的工作进程必须把原来的判定送达，避免重复发放道具。

宿主报告已有的调用和投递记录，`koto link` 据此[安排后续操作](realization/ports.md#plan-a-route-change)。如果运行时保留原始帧，直到两人都收到回复，宿主就[至少需要两个缓冲区槽位](examples/framed/README.md#check-the-cost-of-the-retry)。一个保存原始帧，另一个先给 Bo 发送回复，再给 Ada 重发。

[在线示例](examples/framed/README.md#retry-an-award-on-a-new-route)让 Go 服务端和 TypeScript、WebAssembly 客户端按这个顺序执行。运行示例需要 Node.js 24 和相应的 [Linux I/O 环境](examples/framed/README.md#run)。

```sh
sh examples/framed/award.sh
```

两个客户端都显示 Ada 获胜。交换座位后，两个客户端都显示 Bo 获胜。无论谁获胜，最初负责 I/O 的一方都要等到处理完最后一条完成通知，才能归还第一个缓冲区。

要用 Go 运行整轮游戏，可以执行 `sh examples/framed/native.sh`，[生成裁判和两名玩家的程序](examples/framed/README.md#generate-the-table-and-both-players)。脚本会用分帧消息和字节流各玩一轮。

## 多人游戏示例

[游戏大厅](examples/lobby/README.md#checking-a-recorded-room)中有八名玩家投票决定是否开局。六张桌子两两汇总选票，由一名裁判宣布结果。回放一轮记录，可以检查全部 15 个参与者之间的 28 条消息和 6 次工作协程交接。

同一组角色也可以通过[有界队列](examples/lobby/README.md#bounded-session-transport)传递选票。队列满时，工作协程保留待发送的操作，等有空位再继续。[Go 宿主](examples/lobby/wire/port.go)用 `tempo` 同时跟踪会话进度和选票的归属。只有会话已关闭且宿主仍拥有选票缓冲区时，`cove` 定义的条件才允许宿主释放缓冲区。

| 问题 | 示例 |
| --- | --- |
| 裁判收到下一次扑救的方向了吗？ | [查看队列](examples/penalty-kick/README.md#which-messages-are-still-in-flight)，[确定每条路径的容量](realization/linking.md#buffered-delivery)。 |
| 回复到达前能更换射手程序吗？ | [根据队列中的判定检查能否切换](examples/penalty-kick/README.md#switch-with-a-queued-verdict)。 |
| 接手时要保留哪些信息？ | [连续统计进球数](realization/roles.md#move-to-the-state-reached-by-this-match)或[继续复核比分](examples/pure.md#keeping-a-review-ready-for-another-move)。 |
| 发奖后还能改规则吗？ | 回复还在传输时，[修改平局规则](examples/framed/README.md#change-a-tie-breaker-during-play)或[调整 64 人游戏的路由](examples/framed/README.md#change-routes-with-an-award-in-flight)。 |
| 接下来谁能加入？ | [在成员变动时保留访客的原导游](realization/discovery.md)。 |
| 玩家能独自作出什么决定？ | [只凭一比特信息选择安全出口](realization/ports.md#choose-from-one-observation)。 |
| 哪些操作还没完成？ | [回放双方的操作](realization/ports.md#check-a-running-game)、[检查借出的缓冲区](examples/branching/README.md#inspect-the-remaining-source)或[跟踪迟到的回复](examples/ports/handoff.md#follow-replies-after-the-cut)。 |

[全部示例](examples/INDEX.md) · [命令行参考](tooling.md#workflow) · [跟踪一张选票在 Go 运行时中的流转](rules/runtime/packages.md#follow-one-ballot)

## 阅读语言规范

规范明确区分了 Koto 能验证的性质和宿主承担的责任。对于由顺序执行和分支组成的有限端点，Lean 检查在收到相同回复时，源码和指令图是否给出相同的后续操作并返回相同的值。对于[循环角色](realization/roles.md#checking-a-cycle)，这项检查涵盖任意有限的轮询序列。

[投票端点的两个版本](realization/branching.md#when-the-release-order-matters)都会把玩家的投票原样发回。收到 `false` 后，一个版本先释放右侧缓冲区，另一个先释放左侧缓冲区。如果 I/O 仍在使用左侧缓冲区，只有前者能完成下一步操作。[玩家和宿主各自能观察到什么？](realization/finite-contract.md)

宿主负责调度参与者、执行 I/O，并跟踪尚未结束的借用。轮询次数的上界取决于宿主允许的重试次数。要保证在实际期限内完成，还要限制每次轮询的耗时和每个参与者等待调度的时间。

[内存中的消息交换示例](examples/compiler/README.md#follow-one-exchange)对比了生成的 Go `Step` 方法和手写版本。在测试使用的 Go 工具链下，两者的指令字节和重定位项完全相同。生成的端点执行完四步操作，无需在堆上分配内存。可以在相同的宿主和轮询顺序下[复现这一对比](examples/compiler/README.md#reproduce-cost-checks)。

| 主题 | 相关文档 |
| --- | --- |
| 语言 | [语言概览](KOTO.md) · [核心演算](kernel.md) · [记号](notation.md) · [证明与假设](correspondence.md) |
| 执行 | [交接与 I/O 所有权](realization/execution.md#worker-retries-at-a-surviving-custodian) · [释放顺序](realization/retirement.md) · [回执检查](realization/causality.md) |
| 代码生成 | [可移植目标](realization/endpoint-ir.md) · [辅助函数直接调用宿主的示例](examples/pure.md#native-calls) |
| 验证与限制 | [验证说明](validation.md) · [轮询上界](realization/progress.md) · [架构](architecture.md) · [证明义务](metatheory/properties.md) · [仓库索引](INDEX.md) |

## 平台支持

有了 Go 和 Lean，就能在本地模拟点球，无需启动网络服务器。浏览器客户端示例使用 Node.js 24 在浏览器外运行 TypeScript 和 WebAssembly。[实际收发消息的 Go 示例](examples/framed/README.md#run)使用 `urex`，需要 Linux 6.18 或更高版本，并启用 `io_uring`。

## 许可证

[MIT 许可证](LICENSE)。© 2026 Robin He 和 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
