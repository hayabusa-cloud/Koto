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

Koto 提供了一门描述多人游戏中各个角色如何通信的语言，以及检查这些通信规则的编译器。

在[点球示例](#双人点球)中，裁判用一个布尔值告诉每名球员球进了没有。假设射手往左射，守门员也往左扑，球就被扑出了。如果射手看到「进球」，守门员看到「扑出」，两条回复的类型都对，却只有一条符合比赛结果。

在 Koto 中，每个角色都有一段称为「端点」的小程序，描述该角色收发的消息和拥有的资源。判分规则只需写在裁判的端点里。

`koto check` 检查单个端点收发消息的类型和顺序。即使裁判给出了相互矛盾的判定，它的程序也能通过这项检查。用 `koto link` 把三个端点链接起来，写网络代码之前就能模拟一次点球，[核对双方收到的判定](#对照双方的判定)是否符合预期。[编程智能体](#让编程智能体使用-koto)可以只修改裁判程序，再用原来的球员程序重放这一轮。

这些端点也是协议的类型化中间表示（IR），Koto 据此[生成服务端和客户端代码](#生成服务端和客户端代码)。在 [Go 服务示例](#生成-go-服务和两个客户端)中，TypeScript 和 WebAssembly 客户端连接到 Go 服务端。服务端运行在 [code.hybscloud.com](https://code.hybscloud.com/) 的 I/O 运行时 `urex` 上。

[安装](#安装) · [第一轮](#双人点球) · [生成代码](#生成服务端和客户端代码) · [编程智能体](#让编程智能体使用-koto) · [Go 服务](#生成-go-服务和两个客户端) · [Go I/O](#让宿主执行端点的-io) · [多人游戏示例](#多人游戏示例) · [平台支持](#平台支持) · [语言规范](#阅读语言规范)

## 安装

请安装 Go 1.27 或更高版本以及 [elan](https://lean-lang.org/install/)。Koto 使用 Lean 检查为程序生成的证书。以下两种安装方式都说明了如何选择匹配的 Lean 版本。请将 Go 的可执行文件目录（`GOBIN`，默认为 `$(go env GOPATH)/bin`）加入 `PATH`。

### 只安装命令行工具

如果只想试试点球，可以在空目录中安装已发布的命令行工具，无需克隆仓库。如需运行全部示例，请[从源码安装](#从源码安装)，确保工具与示例版本一致。

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
GOWORK=off go install code.hybscloud.com/koto/cmd/koto
koto guide
```

执行 `koto guide` 输出的 `elan toolchain install` 命令，再运行 `koto doctor` 确认工具可用。接下来可以直接[试玩第一轮点球](#双人点球)，跳过从源码构建的步骤。

### 从源码安装

要运行[编程智能体练习](#让编程智能体使用-koto)、[Go 服务](#生成-go-服务和两个客户端)和[多人游戏示例](#多人游戏示例)，请先在仓库根目录执行以下命令。

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

运行仓库中的[点球示例](examples/penalty-kick/round.json)来检查安装结果。射手向左射门，守门员向右扑，双方都收到 `true`，表示进球。

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

## 双人点球

射手选择射门方向，守门员选择扑救方向。两人都向裁判发送一个布尔值，`true` 表示左，`false` 表示右。方向不同时裁判向双方回复 `true`（进球），相同时回复 `false`（扑出）。

### 先检查一个角色

先写[裁判](examples/penalty-kick/referee.koto)。新建一个目录，把以下程序保存为 `referee.koto`。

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

从左到右读第一行的会话声明。每个 `?Bool` 表示接收一个布尔值，每个 `!Bool` 表示发送一个布尔值。到达 `end` 后，裁判就可以关闭会话。两条回复和最终返回值都取自同一个表达式 `shotLeft != diveLeft`。

还没写球员程序，就可以先检查裁判。末尾的 `-` 表示从标准输入读取程序，`-json` 让 Koto 输出[结构化报告](tooling.md#machine-readable-results)。

```sh
koto check -timeout 30m -json - < referee.koto
```

报告中，`result_type` 为 `Bool`，`residual.HasSession` 为 `false`，说明裁判返回一个布尔值，且会话已关闭。`required_bindings` 列出宿主需要实现的三个操作，分别是 `recv.bool`、`send.bool` 和 `close`。

反复修改端点时，可以在当前终端执行 `export LAKE_ARTIFACT_CACHE=true`，让 Lake 复用已编译的证明库。每改一稿，Lean 都会检查这一稿的证书。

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

把三个角色及其连接关系保存为 `round.json`。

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

`peers` 按裁判收发消息的顺序列出通信对象。裁判先接收射手的选择，也先把判定发给射手。由于每名球员恰好发送和接收各一次，Koto 可以[推断出两个 `null` 都指守门员](realization/linking.md#which-peers-follow-from-the-declarations)。[点球示例](examples/penalty-kick/README.md)还说明了有两种分配方式都符合要求时会发生什么。

运行 `koto link`，这一球会进。再让守门员和射手运行相同的程序。两人都选左边，球就被扑出了。

```sh
koto link round.json
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link save.json
```

### 对照双方的判定

现在来重现开头的分歧。复制一份裁判程序，把第 5 行的 `send goal;` 改成 `send true;`，再重放刚才被扑出的一球。这样只会改变射手收到的回复。

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]koto/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

每份链接报告中，`messages` 的最后两项是裁判发给两名球员的回复。将两项中的 `value.Bool` 与 `participants` 中裁判的 `value.Bool` 对照。

| 配置 | 扑救方向 | 射手收到 | 守门员收到 | 裁判返回 |
| --- | --- | --- | --- | --- |
| `round.json` | 右 | `true` | `true` | `true` |
| `save.json` | 左 | `false` | `false` | `false` |
| `split.json` | 左 | `true` | `false` | `false` |

三轮都能通过协议检查，但在 `split.json` 中，只有射手看到了「进球」。[判分测试](examples/penalty-kick/round_test.go)直接检验比赛规则，遍历射门和扑救方向的四种组合，逐一核对两条回复和三个返回值是否都等于 `shotLeft != diveLeft`。

## 生成服务端和客户端代码

| 已有的程序 | 命令 | 生成的代码 |
| --- | --- | --- |
| 单个端点 | `koto target` | 由宿主逐步驱动的端点 |
| 已链接的 `protocol` 角色 | `koto link -protocol -role` | [核对宿主所报通信对象的端点](#生成-go-服务和两个客户端) |
| 在 `urex` 上运行的已链接角色 | 加上 `-transport framed` 或 `-transport stream` | 默认生成 Go 命令行程序，加上 `-package` 则生成可导入的 Go 包 |
| 已有 I/O 方法的 Go 宿主 | `koto compile` | 直接调用这些方法的 [`Step` 方法](#从消息到-go-方法) |

### 导出可移植端点

运行 `koto target -o striker.ts left.koto` 即可从源码直接生成客户端。如果要用同一份指令图生成多个目标，可以先用 `koto ir` 导出指令图。请将每个 `.kir` 文件和对应的 Lean 证书保存在一起。以裁判为例，这两个文件是 `referee.kir` 和 `referee.kir.proof.lean`。

回到最初的裁判和射手程序。下面的命令先导出两份指令图，再用 `-check` 将保存的文件与重新导出的结果逐一比对。`koto target` 根据输出文件的扩展名选择目标语言或二进制格式。

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto

koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
koto target -check -o striker.wasm striker.kir
```

运行 `koto target -check` 时，请使用生成代码时的输入。这里的 `striker.wasm` 由 `striker.kir` 生成，证书核对的是这份指令图。直接编译 `left.koto` 也可能得到[相同的代码，但证书不同](realization/endpoint-ir.md#project-to-a-host-driven-target)。

| 目标平台 | 如何使用生成的代码 |
| --- | --- |
| Go 服务端 | `referee.go` 定义了 `endpoint` 包。`go build` 检查它能否编译，I/O 循环由服务端提供。 |
| 浏览器 | 直接加载 `striker.wasm`，或导入由 `striker.ts` 编译出的 JavaScript。发出射门方向，把裁判的回复传给射手程序，再显示程序返回的判定。 |
| [原生客户端](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | 输出文件名以 `.cs` 结尾时生成 C# 源码，以 `.hpp` 结尾时生成 C++17 头文件。 |

这张指令图在五种目标上都提供[相同的两个函数](realization/endpoint-ir.md#project-to-a-host-driven-target)。宿主从地址 0 开始，调用 `KotoOffer(pc)` 读取下一步操作或返回值。每次尝试 I/O 后，调用 `KotoNext(pc, committed, received)` 取得下一条指令的地址。

射手在地址 1 等待判定。`received` 为 0 可能表示还没收到回复，也可能表示球被扑出了。`committed` 这一位区分了两种情况。

| 接收情况 | 调用 | 下一条指令的地址 | 下一步 |
| --- | --- | ---: | --- |
| 尚未收到 | `KotoNext(1, 0, 0)` | 1 | 继续等待判定 |
| 进球 | `KotoNext(1, 1, 1)` | 2 | 关闭会话，返回 `true` |
| 扑出 | `KotoNext(1, 1, 0)` | 4 | 关闭会话，返回 `false` |

用 Node.js 24 运行上表中的三次调用，输出为 `1 2 4`。

```sh
node --input-type=module <<'JS'
import { readFile } from 'node:fs/promises'
const { instance } = await WebAssembly.instantiate(await readFile('striker.wasm'))
const { KotoNext } = instance.exports
console.log(KotoNext(1, 0, 0), KotoNext(1, 1, 1), KotoNext(1, 1, 0))
JS
```

射手只需知道接收是否完成以及收到的值。宿主负责选择连接，并记录已经传输的字节数。

## 让编程智能体使用 Koto

假设一位创作者正在设计一道双人谜题。每名玩家选择太阳或月亮，然后等着看门会不会打开。点球示例里的球员程序正好能用在这里。它发送一个布尔值，再接收一个布尔值。

把两个玩家程序 [`left.koto`](examples/penalty-kick/left.koto) 和 [`right.koto`](examples/penalty-kick/right.koto) 交给智能体。请它先阅读项目说明，再运行 `koto guide`，了解[如何检查、链接和编译端点](AGENTS.md)。

如果新项目中还没有 `AGENTS.md`，可以把指南保存为这个文件。

```sh
koto guide > AGENTS.md
```

先说清楚两名玩家应该看到什么。

> 两名玩家各自选择太阳（`left.koto`）或月亮（`right.koto`）。只有两人选择相同图案时才开门。把同一个判定结果发给两人，并将它作为门的返回值。`true` 表示开门，`false` 表示门保持关闭。
>
> 先写 `gate.koto`，用 `koto check -json gate.koto` 检查。针对四种图案组合，分别把门的端点与两名玩家的端点链接起来。按照规则核对两条回复和三个端点的返回值。如有偏差，在 Koto 源码中修正。
>
> 导出并检查 `.kir` 指令图。为门生成 Go 代码，为两名玩家分别生成 TypeScript 和 WebAssembly 客户端。每名玩家的两种选择都要编译，再用生成的代码重放四种组合。

接下来，创作者想再加一个房间。

> 只有两人选择不同图案时才开门。保留两个客户端，重新测试四种组合。

只需改一处判定逻辑。

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

玩家仍然只需发送一次选择、显示收到的答复。智能体无需读取生成的客户端代码就能修改[开门规则](examples/penalty-kick/gate.koto)。将修改后的端点与保存的玩家指令图重新链接，核对四种组合的新结果，然后只重新生成 Go 端点。

安装 Node.js 24，确保 `PATH` 中有 `koto`，然后从仓库根目录运行[双房间示例](examples/penalty-kick/gate.md)。

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

同一组 TypeScript 和 WebAssembly 客户端分别与两个房间的 Go 程序交互。两人都选太阳时，第一个房间输出 `first sun sun open`，第二个房间输出 `second sun sun closed`。消息类型没有变，四种组合的结果却都反了。

## 生成 Go 服务和两个客户端

在开门谜题中，互换两名玩家的位置不影响结果。在接下来的游戏里，座次决定了谁能拿到道具。Ada 和 Bo 都想拿到最后一件道具，[裁判](examples/framed/testdata/award/table.koto)优先处理北席的请求。按这份[座次配置](examples/framed/testdata/award/round.json)，Ada 坐北席，Bo 坐南席。即使 Bo 的请求先到，道具也归 Ada。

用这份配置生成[可导入的 Go 服务包](realization/ports.md#run-a-role-inside-a-go-service)和[两个客户端端点](realization/ports.md#portable-linked-endpoints)。服务端使用 `urex.Framed`，两个客户端各自由宿主选择传输方式。请在 Linux 上从[仓库根目录](#从源码安装)运行以下命令。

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

Ada 的客户端在等裁判回复。此时 `KotoPeer()` 返回裁判的角色编号 `1`。宿主会记下当前请求对应的指令位置，并根据连接识别实际发送者。在同一终端中用 Node.js 24 模拟三次回复，三次给出的获胜者都一样。

```sh
(cd "$out" && node --input-type=module <<'JS'
import { Endpoint } from './north.ts'

const north = new Endpoint()
const table = 1, south = 3
const wonByAda = 1

const send = north.KotoPosition()
north.KotoCommit(table, 0)
const receive = north.KotoPosition()

console.log(north.KotoCommitAt(send, table, wonByAda))
console.log(north.KotoCommitAt(receive, south, wonByAda))
console.log(north.KotoCommitAt(receive, table, wonByAda))
JS
)
```

第一条回复对应的是上一条指令，第二条回复来自南席（角色 `3`）。这两次调用 `KotoCommitAt` 都返回 `0`，客户端继续等待。第三条回复来自裁判，也与当前请求匹配，调用返回 `1`，客户端继续执行下一条指令。

### 回复丢失后如何继续

即使裁判已经做出判定，第一条回复也可能丢失，而 I/O 运行时还在使用发送缓冲区。接手的工作进程必须把原来的判定送达，避免重复发放道具。

`koto link` 能根据已有的调用和投递记录[推导后续执行顺序和所需的最少缓冲区槽位数](realization/ports.md#plan-a-route-change)。这一轮需要两个槽位。第一个仍保存着原始帧，第二个先给 Bo 发送回复，再给 Ada 重发。

[在线示例](examples/framed/README.md#retry-an-award-on-a-new-route)让 Go 服务端和 TypeScript、WebAssembly 客户端按这个顺序执行。运行示例需要 Node.js 24 和相应的 [Linux I/O 环境](examples/framed/README.md#run)。

```sh
sh examples/framed/award.sh
```

两个客户端都显示 Ada 获胜。交换座位后，两个客户端都显示 Bo 获胜。无论谁获胜，最初负责 I/O 的一方都要等到处理完最后一条完成通知，才能归还第一个缓冲区。

要用 Go 运行整轮游戏，可以执行 `sh examples/framed/native.sh`，[生成裁判和两名玩家的程序](examples/framed/README.md#generate-the-table-and-both-players)。脚本会用分帧消息和字节流各玩一轮。

## 让宿主执行端点的 I/O

前面的示例都由宿主执行 I/O。运行可移植端点时，宿主通过 `KotoOffer` 读取下一步操作。在 Go 中，还可以在编译时就把每个操作绑定到宿主方法。这样，生成的 `Step` 就会直接调用这些方法。

请从[仓库根目录](#从源码安装)运行以下示例。可以使用[内存中的宿主](#检查程序)、[回放通信记录](#检查执行轨迹)，或运行[基于 `urex` 的 TCP 发送端](#在-urex-上运行发送端)。

[安装宿主运行时](AGENTS.md#install-the-host-runtime) · [Go I/O 包](https://code.hybscloud.com/)

### 检查程序

这个端点发送 `true`，等待确认，关闭会话，最后释放自己的缓冲区。[交互源码](examples/compiler/exchange.koto)

```text
resource buffer payload;
session !Bool.?Unit.end;
send true;
recv Unit;
close;
release payload;
return true;
```

这里的 `?Unit` 表示接收一条不带数据的确认消息。执行 `close` 后，端点仍然拥有 `payload`，必须先释放缓冲区才能返回。

可以先检查示例程序，再选择宿主。Koto 会报告检查了多少项操作，以及端点返回时仍持有哪些资源。

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions; 0 residual resources; session present: false
```

要看看会话声明能检查什么，可以复制示例文件，把 `send true;` 改为 `send ();`，然后对副本运行 `koto check`。它会指向改动的那一行，提示 `expected send Bool`。这里的 `()` 是 `Unit` 类型的值。

### 编译并运行程序

[绑定文件](examples/compiler/host.json)为每个操作指定一个 Go 方法，由[内存中的宿主](examples/compiler/exchange/host.go)实现。以下命令重新生成示例的 Go 文件、Lean 证书和记录验证输入的 JSON 文件，再对照源码和宿主验证生成的代码，最后运行示例。

```sh
GOWORK=off koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

[Go 测试](examples/compiler/exchange/exchange_test.go)的预期输出是 `true [1 2 3 4]`。端点返回 `true`。宿主用 `1` 表示发送、`2` 表示接收、`3` 表示关闭会话、`4` 表示释放缓冲区。[编译器与宿主契约](compiler.md)

在这个内存宿主上，用同一套 Go 工具链编译时，测试显示生成的 `Step` 与手写实现有完全相同的指令字节和重定位记录。生成的状态机执行完四个操作，堆分配次数为零。[复现 Go 开销比较](examples/compiler/README.md#reproduce-cost-checks)

### 检查执行轨迹

内存宿主会立即响应。换成套接字，一次接收可能需要多次轮询。先检查[回显程序](examples/branching/echo.koto)的[可移植指令图](examples/branching/echo.kir)，再回放[宿主的应答记录](examples/branching/trace.json)，看看端点发回了哪个值。

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

第一次轮询返回 `wouldBlock`，端点会忽略占位值 `true`。第二次轮询才收到 `false`。端点把它发回对方，也把它作为返回值。

[报告](realization/execution.md#acceptance-and-output)分别记录两件事。`execution.source_done` 表示端点是否已返回，`execution.requests_drained` 表示已受理的 I/O 请求是否全部结束。在这段记录里，两项都是 `true`。

复制这份记录，把最后一条完成通知里的 `"more": false` 改成 `"more": true`，再回放一次。请求 7 仍在借用缓冲区，因此 Koto 拒绝 `release payload`。[记录格式与借用检查](realization/execution.md)

### 从消息到 Go 方法

在真实连接上，球员可能已经读到了判定，而运行时仍在使用发送缓冲区。宿主接受这一帧后，[发送端](examples/framed/send.koto)就可以关闭输出，等运行时用完缓冲区再释放它。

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

`Framed.TrySend` 接受这一帧时会返回一张回执。关闭输出后不能再发送新帧。宿主根据回执判断何时可以释放缓冲区。

在 `["release",0,3]` 中，`0` 指第一个资源 `payload`，`3` 是释放成功后要前往的地址。如果 `Receipt.Return` 返回 `ErrWouldBlock`，`Step` 就停在地址 2。再次调用时只会重试释放操作，不会重发判定。释放成功时，本次调用就会返回 `true` 并将 `done` 置为真。

### 在 urex 上运行发送端

为了观察这段等待过程，[测试宿主](examples/framed/host.go)特意用 8,193 个值为 `1` 的字节表示 `true`，让最后一个字节单独占用一个数据块。这样，[测试](examples/framed/send_test.go)就能在对端读完整条消息之后、运行时处理最后一条完成通知之前暂停。

在启用 `io_uring` 的 Linux 6.18 或更高版本上，通过 TCP 回环比较生成的发送端与手写版本。竞态检测器需要 C 编译器。[从指令图构建并验证发送端](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramedSend$' -v .
```

对端已读完 8,193 个字节，此时 `Receipt.Return` 仍返回 `ErrWouldBlock`。只要还能访问原来的 I/O 所有者，新的工作协程就可以从地址 2 接手。等运行时释放缓冲区，下一次调用 `Step` 就会向 `urex` 归还回执并返回 `true`。对端只收到一帧。[TCP 帧发送示例](examples/framed/README.md) · [交接测试](examples/framed/send_test.go)

## 多人游戏示例

一轮结束后，比赛可以继续，也可能有玩家加入或工作进程交接。以下示例展示如何检查这些变化。请在[仓库根目录](#从源码安装)使用同一份源码构建的命令行工具运行示例。[工具指南](tooling.md) · [示例索引](examples/INDEX.md)

| 任务 | 示例 |
| --- | --- |
| 延续对局 | [连续踢点球](#连续踢点球) · [中途切换射手程序](#在一轮游戏中切换球员程序) |
| 管理游戏大厅 | [连接 15 个参与者](#连接多人游戏大厅) · [安排玩家进出](#当玩家加入和离开时) |
| 用有限的信息做决策 | [接手比分复核](#交接时需要保留的状态) · [选择安全出口](#用一个比特选出口) |
| 追踪消息 | [回放一轮交互](#回放一回合中双方的操作) · [补发丢失的回复](#回复丢失后如何继续) · [通过 TCP 发送](#在-urex-上运行发送端) |

### 连续踢点球

回到点球示例，这次要[连续罚点球](realization/roles.md#carry-a-decision-into-the-next-turn)。[守门员](examples/penalty-kick/series/keeper.koto)在失球后换边，[射手](examples/penalty-kick/series/striker.koto)在球被扑出后换边。在守门员的 `repeat` 会话中，`become` 把下一次扑救的方向带到下一轮。

```text
role Keeper {
  session !Bool.?Bool.repeat;
  start Dive(false);
  state Dive(left: Bool) {
    send left;
    recv Bool as goal;
    become Dive(select(goal, !left, left));
  }
}
```

检查守门员的程序，再链接三个角色，观察点球如何循环进行。

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

链接报告中的 `period` 包含四次点球，进球和扑出交替出现。三个角色都回到各自的起始指令。

踢完四次，守门员又准备往右扑，但已经丢了两球。假如[新版守门员有一个每丢四球就归零的计数器](realization/roles.md#move-to-the-state-reached-by-this-match)，它就得区分此刻和开场时的状态。针对这两个版本，`koto relocate -history` 可以算出一张表。宿主从开场起按表更新状态，除了当前指令地址，只需多记一位。

在 [Beacon](examples/beacon/README.md) 中，裁判向第一个符合条件的申领者发送 `Award`，并记住获奖者直到本轮结束。获奖者再次申领时收到 `Receipt`，另一名玩家申领时收到 `Refused`。

### 在一轮游戏中切换球员程序

程序也可以在一轮尚未结束时切换。[原版射手](#生成服务端和客户端代码)和[练习版射手](examples/penalty-kick/practice.koto)的射门方向相同，但练习版总是返回 `true`，即使球被扑出也一样。在哪一步切换才不会改变结果？

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

[恢复表](realization/endpoint-ir.md#resume-in-another-layout)为 `[null,null,2,3,null,null]`。在地址 2 和 3，射手已经知道球进了，练习版可以[从相同地址继续执行](examples/penalty-kick/README.md#change-a-player-during-a-round)。`null` 表示仅凭本地程序无法确定切换是否安全。

在地址 1，射手仍在等待判定。如果裁判确认队列里已经有一条进球回复，`koto link -replace` 就能判定可以提前切换。用 Node.js 运行这个 [WebAssembly 示例](examples/penalty-kick/README.md#switch-with-a-queued-verdict)。

```sh
node examples/penalty-kick/queued-verdict.mjs
```

最后三行会显示每一球用的是哪个版本的射手，以及它的返回值。

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

前两球都进了。只有第一次运行提供了允许切换的报告。

### 连接多人游戏大厅

八名玩家投票决定是否开局。六个投票节点两两汇总选票，裁判再沿树把结果传回所有玩家。房间配置指定一部分通信对象，其余交给 Koto 推导。先用 `koto link` 预测消息和返回值，再运行 Go 宿主逐一核对。[房间配置](examples/lobby/inferred.json) · [裁判程序](examples/lobby/referee/role.koto)

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

`player7` 投了 `false`，因此 15 个参与者都返回 `false`。六个投票节点各自将端点交给同一进程中的另一个 Go 工作协程。将两条命令中的 `inferred.json` 都替换为 [unanimous.json](examples/lobby/unanimous.json) 后，结果变为 `all_ready=true`。两次运行都交换 28 条消息，完成 6 次交接。

同一组角色也可以通过有界队列传递选票。队列满时，工作协程保留待发送的操作，等有空位再继续。释放选票缓冲区之前，宿主需要确认会话已经关闭，而且缓冲区仍归自己所有。[有界队列通信](examples/lobby/README.md#bounded-session-transport) · [选票的生命周期](examples/lobby/wire/port.go)

对于有限轮次的房间协议，`koto link -fifo` 可以算出让所有参与者都能结束的最小统一队列容量。各条路线的容量可以不同时，用 `-placements`。在[循环接力赛](realization/roles.md#when-everyone-sends-first)中，三个队列若等大，各需两个槽位。按 2–1–1 分配也能跑完每一圈。[队列容量分配](realization/linking.md#buffered-delivery)

### 当玩家加入和离开时

大厅里的玩家名单是固定的。在[展厅](realization/discovery.md)里，Aya 和 Bo 要离开，Cy 要加入。Pip 希望在这期间一直由同一名向导带路。变动前后的名单都能保证 Pip 由 Grove 带领，但如果 Cy 先加入，Pip 就有可能暂时被分给 Lantern。

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto 把 Aya 的离开列在 `handoff.wait_for` 里，把 Cy 的加入列在 `handoff.hold` 里。按这个方案，Aya 一离开，Cy 就能加入。Bo 随时都能离开。用 `-applied` [重放变动记录](realization/discovery.md#did-the-host-follow-the-plan)，在 `applied.enabled` 中就能看到宿主接下来可以执行哪些变动。

### 交接时需要保留的状态

要保留哪些信息，取决于接下来可能由谁接手。在[比分复核](examples/lobby/README.md#choosing-a-referee-at-handoff)中，复核员每次都调用 `inspect`。如果后续工作都由复核员处理，就不必记录回复次数。若要随时交还给任意一名裁判，就得记住这个次数。一名裁判循环调用 `camera, score`，另一名循环调用 `camera, camera, score`。

两个周期每六次回复对齐一次。根据[允许的交接路径](examples/lobby/referee/routes.json)，Koto 推导出复核员除了保留当前值，还需要记录回复次数除以六的余数。[如何解读结果](examples/pure.md#keeping-a-review-ready-for-another-move)

### 用一个比特选出口

三个出口中有一个关闭了。玩家只能看到东门是否关闭。如果东门开着，无论关闭的是北门还是西门，玩家唯一能确定畅通的就是东门。如果东门关着，北门和西门就都开着。[玩家程序](examples/ports/exit.koto)用 `choose` 按 `East | North | West` 的声明顺序，选出第一个确定能通行的出口。

```sh
koto check examples/ports/exit.koto
koto trace -events examples/ports/exit-closed.json examples/ports/exit.koto
```

在[这一回合的记录](examples/ports/exit-closed.json)中，东门关着。第一次发送返回 `wouldBlock`，编号为 1 的工作协程接手后发出 `North`。出口从零开始编号，所以报告里显示 `"returned": 1`。[试着把发送的值改为 `West`](realization/ports.md#choose-from-one-observation)。

### 回放一回合中双方的操作

[玩家](examples/ports/player.koto)发送 `Play(Turn(Scout, true))`，再把缓冲区交给[赛场](examples/ports/court.koto)。赛场回复 `Scout`，只确认了动作，没有说明玩家是否准备就绪。重放[调用记录](realization/ports.md#check-a-running-game)，同时核对这两个字段和缓冲区所有权的转移。

```sh
koto link -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

每个操作最多可以重试两次。`execution.roles` 显示玩家轮询了七次，赛场轮询了六次。试着[只回放玩家的前六个事件和赛场的前两个事件](realization/ports.md#which-call-can-commit-next)。此时赛场已经知道玩家选了什么动作，玩家还得等请求 7 完成才能交出缓冲区。

有时，工作协程交接时还有请求尚未完成。在[记分牌示例](realization/ports.md#derive-a-handoff-table)中，`koto trace -updates` 为发送方生成查找表，并确定接手的一方需要哪些更新。[传输方式](realization/network.md)由宿主选择。同一组表可用于管道、有界会话队列和 TCP。

交接前发出的回复可能在交接后才到达。在[双人示例](examples/ports/handoff.md#follow-replies-after-the-cut)中，`live.json` 列出了每种送达报告可能对应的消息。运行 `koto handoff -monitor monitor.go live.json` 即可生成一个 Go 监视器，跟踪交接前发出的哪些回复仍可能到达。

## 平台支持

有了 Go 和 Lean，就能在本地模拟点球，无需启动网络服务器。浏览器客户端示例使用 Node.js 24 在浏览器外运行 TypeScript 和 WebAssembly。[实际收发消息的 Go 示例](examples/framed/README.md#run)使用 `urex`，需要 Linux 6.18 或更高版本，并启用 `io_uring`。

## 阅读语言规范

规范明确区分了 Koto 能验证的性质和宿主承担的责任。对于由顺序执行和分支组成的有限端点，Lean 检查在收到相同回复时，源码和指令图是否给出相同的后续操作并返回相同的值。对于[循环角色](realization/roles.md#checking-a-cycle)，这项检查涵盖任意有限的轮询序列。

宿主负责调度参与者、执行 I/O，并跟踪尚未结束的借用。轮询次数的上界取决于宿主允许的重试次数。要保证在实际期限内完成，还要限制每次轮询的耗时和每个参与者等待调度的时间。

新版端点可以从通过检查的指令继续执行，尚未完成的 I/O 请求仍由原所有者处理。如果各条执行通道的事件顺序已知，Koto 还能推导出每条通道至少要推进到哪一步，宿主才能释放共享缓冲区。

[验证指南](validation.md#full-acceptance)介绍了如何检查发行包。下面的文档说明了每项保证适用于哪些语言特性，以及它成立所需的前提。

| 主题 | 相关文档 |
| --- | --- |
| 语言 | [语言概览](KOTO.md) · [核心演算](kernel.md) · [记号](notation.md) · [证明与假设](correspondence.md) |
| 执行 | [交接与 I/O 所有权](realization/execution.md#worker-retries-at-a-surviving-custodian) · [释放顺序](realization/retirement.md) · [回执检查](realization/causality.md) |
| 代码生成 | [可移植目标](realization/endpoint-ir.md) · [辅助函数直接调用宿主的示例](examples/pure.md#native-calls) |
| 验证与限制 | [验证说明](validation.md) · [轮询上界](realization/progress.md) · [架构](architecture.md) · [证明义务](metatheory/properties.md) · [仓库索引](INDEX.md) |

## 许可证

[MIT 许可证](LICENSE)。© 2026 Robin He 和 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
