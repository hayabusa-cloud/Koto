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

Koto 是一套用于多人游戏通信协议的类型化中间表示（IR）和编译器。你为每个参与者编写一个程序，称为「端点」。端点描述参与者收发哪些消息、按什么顺序收发，以及拥有哪些资源。

以[点球](#双人点球)为例，裁判先收到射门方向和扑救方向，再把判定发给两名球员。如果射手向左射门，守门员也向左扑，双方都应该看到「扑出」。

只写好裁判的程序就可以运行 `koto check`。裁判的会话类型要求先接收两个布尔值，再发送两个布尔值。只回复一次就关闭会话，Koto 会报错。可如果裁判告诉射手「进球」（`true`），告诉守门员「扑出」（`false`），两条回复仍然符合会话类型。

用 `koto link` 在本地模拟这一球，报告会列出两名球员的选择和各自收到的回复。你或[编程智能体](#让编程智能体使用-koto)可以[按规则核对判定](#对照双方的判定)，修改裁判的程序，再用原来的球员程序重放这一球。

确认规则无误后，就可以用测试过的端点[生成服务端和客户端代码](#生成服务端和客户端代码)。接下来的示例会[让 TypeScript 和 WebAssembly 客户端连接 Go 服务](#生成-go-服务和两个客户端)。服务运行在 [code.hybscloud.com](https://code.hybscloud.com/) 的 Go I/O 运行时 `urex` 上。[地下城入口](#把钥匙留到下次进门)的示例则展示了回复暂时发不出去时，端点如何记住已经做出的决定。

[安装](#安装) · [第一轮](#双人点球) · [生成代码](#生成服务端和客户端代码) · [编程智能体](#让编程智能体使用-koto) · [Go 服务](#生成-go-服务和两个客户端) · [Go I/O](#让宿主执行端点的-io) · [多人游戏示例](#多人游戏示例) · [平台支持](#平台支持) · [语言规范](#阅读语言规范)

## 安装

请安装 Go 1.27 或更高版本，以及用于管理 Lean 版本的 [elan](https://lean-lang.org/install/)。将 Go 的可执行文件目录（`GOBIN`，默认为 `$(go env GOPATH)/bin`）加入 `PATH`。

任选下方一种方式安装 Koto。Koto 用 Lean 检查每个程序的证书。首次检查前，运行 `export LAKE_ARTIFACT_CACHE=true`，让 Lake 在后续检查中复用证明库。首次构建可能需要几分钟。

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

运行仓库中的[点球示例](examples/penalty-kick/round.json)。射手向左射门，守门员向右扑。`messages` 数组中最后两条消息的值应该都是 `true`，表示进球。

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

从左往右读 `session` 这一行。每个 `?Bool` 表示接收一个布尔值，每个 `!Bool` 表示发送一个布尔值。到达 `end` 后，裁判就可以关闭会话。

表达式 `shotLeft != diveLeft` 就是判分规则。裁判只计算一次 `goal`，把结果分别发给两名球员，最后返回同一个值。

还没写球员程序，就可以先检查裁判。末尾的 `-` 表示从标准输入读取程序，`-json` 让 Koto 输出[结构化报告](tooling.md#machine-readable-results)。

```sh
koto check -timeout 30m -json - < referee.koto
```

报告中的 `result_type` 为 `Bool`，`residual.HasSession` 为 `false`，说明裁判关闭会话后返回一个布尔值。

运行端点的程序称为「宿主」。裁判收发四条消息，宿主只需提供三个操作。报告中的 `required_bindings` 列出了这三个操作，分别是 `recv.bool`、`send.bool` 和 `close`。如果用 Go 编写宿主，可以在 `go_signatures` 中查看每个方法的签名。

试着省去第一条回复，看看会话类型能发现什么问题。运行 `sed '5d' referee.koto | koto check -` 即可，原文件不会改变。裁判还欠一条回复就试图关闭会话，因此 Koto 报告 `close requires the end session`。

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

在这三个程序所在的目录中，把下面的配置保存为 `round.json`。它为每个角色指定要运行的程序和收发消息的对象。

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

少发一条回复就通不过局部检查。如果只改回复的值呢？复制一份裁判程序，让它总是告诉射手「进球」，再用它重放刚才被扑出的一球。

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]koto/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

`koto check` 和 `koto link` 都能通过。裁判按顺序发送了两个布尔值，两名球员也各收到一个。要判断裁判是否遵守了判分规则，还得看链接报告里每条回复的值。

先看 `messages` 的前两项，根据射门和扑救方向判断这一球的结果。再看最后两项，`recipient` 表示收件人，`value.Bool` 表示这名球员收到的判定。裁判自己的返回值则列在 `participants` 中。

| 配置 | 射门 / 扑救 | 应判结果 | 射手收到 | 守门员收到 | 裁判返回 |
| --- | --- | --- | --- | --- | --- |
| `round.json` | 左 / 右 | 进球（`true`） | `true` | `true` | `true` |
| `save.json` | 左 / 左 | 扑出（`false`） | `false` | `false` | `false` |
| `split.json` | 左 / 左 | 扑出（`false`） | `true` | `false` | `false` |

在 `split.json` 中，裁判正确地返回了 `false`，射手收到的却是 `true`。只检查裁判的返回值就会漏掉这个错误。如果只检查两条回复是否一致，即使裁判每次都告诉双方「进球」，也能通过测试。

[判分测试](examples/penalty-kick/round_test.go)遍历射门和扑救方向的四种组合，逐一核对两条回复和三个返回值是否都等于 `shotLeft != diveLeft`。在仓库根目录运行 `GOWORK=off go test -v ./examples/penalty-kick` 即可测试仓库自带的示例程序。

## 生成服务端和客户端代码

点球示例用 `koto compile` 分别编译每个端点，由宿主负责投递消息。要让生成的端点核对宿主提供的发送方和交互编号，可以编译已链接的 `protocol` 角色。

| 已有的程序 | 命令 | 生成的代码 |
| --- | --- | --- |
| 单个端点 | `koto compile` | 由宿主逐步驱动的端点 |
| 已链接的 `protocol` 角色 | `koto link -protocol -role` | [能核对发送方和交互编号的端点](#生成-go-服务和两个客户端) |
| 在 `urex` 上运行的已链接角色 | 加上 `-transport framed` 或 `-transport stream` | 默认生成 Go 命令行程序，加上 `-package` 则生成可导入的 Go 包 |
| 已有 I/O 方法的 Go 宿主 | `koto compile` | 直接调用这些方法的 [`Step` 方法](#从消息到-go-方法) |

### 导出可移植端点

回到最初的 `referee.koto` 和 `left.koto`。你在 `.koto` 文件中编辑源码。先直接用射手的源码生成 TypeScript 客户端。

```sh
koto compile -o direct.ts left.koto
koto check -target direct.ts left.koto
```

这里要生成两个指令地址相同的射手客户端。用 `koto ir` 把源码和指令图保存为 `.kir` 镜像。请将每份镜像和对应的证书放在一起，例如 `striker.kir` 和 `striker.kir.proof.lean`。

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
```

上面的两条 `ir -check` 命令以源文件的完整内容为准，核验保存的指令图和证书。同一份源码可以对应[多种有效的指令布局](realization/endpoint-ir.md#check-an-installed-layout)。如果还要求指令地址一致，就把命令末尾的 `.koto` 文件换成作为比对基准的 `.kir` 文件。

接下来，把裁判编译成 Go 代码，把射手编译成 TypeScript 和 WebAssembly 两个版本。`koto compile` 根据输出文件的扩展名选择目标格式。

```sh
koto compile -o referee.go referee.kir
koto compile -o striker.ts striker.kir
koto compile -o striker.wasm striker.kir

koto check -target referee.go referee.kir
koto check -target striker.ts striker.kir
koto check -target striker.wasm striker.kir
go build referee.go
cmp direct.ts striker.ts
```

`koto check -target` 根据编译时的输入核验生成的文件及其证明。这里 `cmp` 没有输出，因为 `direct.ts` 和 `striker.ts` 的内容逐字节相同。两份文件的[证书却不同](realization/endpoint-ir.md#project-to-a-host-driven-target)，一份对应 `left.koto`，另一份对应 `striker.kir`。

| 目标平台 | 如何使用生成的代码 |
| --- | --- |
| Go 服务端 | `referee.go` 定义了 `endpoint` 包。`go build` 检查它能否编译，I/O 循环由服务端提供。 |
| 浏览器 | 直接加载 `striker.wasm`，或导入由 `striker.ts` 编译出的 JavaScript。发出射门方向，把裁判的回复传给射手程序，再显示程序返回的判定。 |
| [原生客户端](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | 输出文件名以 `.cs` 结尾时生成 C# 源码，以 `.hpp` 结尾时生成 C++17 头文件。 |

这张指令图在五种目标上都提供[相同的两个函数](realization/endpoint-ir.md#project-to-a-host-driven-target)。宿主从地址 0 开始，调用 `KotoOffer(pc)` 读取下一步操作或返回值。每次尝试 I/O 后，调用 `KotoNext(pc, committed, received)` 取得下一条指令的地址。

打开 `striker.kir`，查看地址 1 的指令 `["branch",2,4]`。射手正在等待判定。`received` 为 `0` 可能表示球被扑出了，也可能表示回复还没到。`committed` 这一位告诉端点是否可以进入相应的分支。

| 接收情况 | 调用 | 下一条指令的地址 | 下一步 |
| --- | --- | ---: | --- |
| 尚未收到 | `KotoNext(1, 0, 0)` | 1 | 继续等待判定 |
| 进球 | `KotoNext(1, 1, 1)` | 2 | 关闭会话，返回 `true` |
| 扑出 | `KotoNext(1, 1, 0)` | 4 | 关闭会话，返回 `false` |

用 Node.js 24 在两个客户端上分别运行表中的三次调用。第一行是 TypeScript 的结果，第二行是 WebAssembly 的结果，两行都输出 `1 2 4`。

```sh
node --input-type=module <<'JS'
import { readFile } from 'node:fs/promises'
import * as striker from './striker.ts'

const { instance } = await WebAssembly.instantiate(await readFile('striker.wasm'))
for (const { KotoNext } of [striker, instance.exports]) {
  console.log(KotoNext(1, 0, 0), KotoNext(1, 1, 1), KotoNext(1, 1, 0))
}
JS
```

射手只需知道接收是否完成以及收到的值。宿主负责选择连接，并记录已经传输的字节数。

## 让编程智能体使用 Koto

假设你正在设计一道双人谜题。每人选太阳或月亮，门收到两人的选择后，告诉双方是否开门。玩家的通信方式和点球时一样，都是发送一次选择，再等一次回复。两个球员程序可以直接复用。

把两个玩家程序 [`left.koto`](examples/penalty-kick/left.koto) 和 [`right.koto`](examples/penalty-kick/right.koto) 交给智能体。请它先阅读项目说明，再运行 `koto guide` 查看 [Koto 使用指南](AGENTS.md)。

如果新项目中还没有 `AGENTS.md`，可以把指南保存为这个文件。

```sh
koto guide > AGENTS.md
```

把规则和验收方法一起告诉智能体。

> 两名玩家各选太阳（`left.koto`，`true`）或月亮（`right.koto`，`false`）。图案相同就开门，不同就保持关闭。把同一个判定发给两名玩家，并将它作为门的返回值。`true` 表示开门。
>
> 先写 `gate.koto`，运行 `koto check -json gate.koto`，再用 `koto link` 试遍四种图案组合。按规则核对两条回复和三个返回值。如有偏差，在 Koto 源码中修正。
>
> 用 `koto ir` 导出 `.kir` 指令图，用 `koto ir -check` 核对。再用 `koto compile` 为门生成 Go 代码，为两名玩家分别生成 TypeScript 和 WebAssembly 客户端。每个客户端都要编译太阳和月亮两种选择，再用生成的代码重放四种组合。

接下来，创作者想再加一个房间。

> 第二个房间里，图案不同就开门，相同就保持关闭。复用两个客户端，重新测试四种组合。

只需改一处判定逻辑。

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

只有[门的程序](examples/penalty-kick/gate.koto)会比较图案，客户端直接返回收到的判定。因此，智能体可以把修改后的门与已保存的玩家指令图链接，只重新生成门的 Go 代码。如果客户端也要预测结果，就得同步修改客户端的判定规则。

安装 Node.js 24，确保 `PATH` 中有 `koto`，然后从仓库根目录运行[双房间示例](examples/penalty-kick/gate.md)。

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

同一组 TypeScript 和 WebAssembly 客户端分别与两个房间的 Go 程序交互。两人都选太阳时，第一个房间输出 `first sun sun open`，第二个房间输出 `second sun sun closed`。消息类型没有变，四种组合的结果却都反了。

## 生成 Go 服务和两个客户端

在开门谜题中，互换两名玩家的位置不影响结果。在接下来的游戏里，座次决定了谁能拿到道具。Ada 和 Bo 都想拿到最后一件道具，[裁判](examples/framed/testdata/award/table.koto)优先处理北席的请求。按这份[座次配置](examples/framed/testdata/award/round.json)，Ada 坐北席，Bo 坐南席。即使 Bo 的请求先到，道具也归 Ada。

用这份配置生成[可导入的 Go 服务包](realization/ports.md#run-a-role-inside-a-go-service)和[两个客户端端点](realization/ports.md#portable-linked-endpoints)。服务端使用 `urex.Framed`，两个客户端各自由宿主选择传输方式。

请在 Linux 上从[仓库根目录](#从源码安装)运行以下命令。临时 Go 模块使用[与帧发送示例相同的运行时依赖](validation.md#check-the-go-modules)。`GOWORK=off` 可避免外层工作区影响版本选择。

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

裁判给两名玩家发去同样的结果，都是“Ada 获胜”。Ada 的客户端怎么知道哪条回复是发给自己的？

[链接报告](realization/ports.md#bind-a-custom-transport)为每条消息分配一个交互编号。裁判在第 `3` 号指令发送给 Ada 的回复，Ada 的客户端在第 `1` 号指令接收。两端对应的交互编号都是 `2`。发给 Bo 的回复则是 `3` 号交互。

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

在实际对局中，宿主从消息读取结果，根据连接识别发送方，从消息或原始请求中取得交互编号。在[双人示例](examples/framed/testdata/award/seats.mjs)中，每名玩家通过一条专用连接发送一次请求、接收一次回复。运行 `node examples/ports/channels.mjs` 可以看到如何将交互编号和结果一起发送。

### 回复丢失后如何继续

即使裁判已经做出判定，第一条回复也可能丢失，而 I/O 运行时还在使用发送缓冲区。接手的工作进程必须把原来的判定送达，避免重复发放道具。

宿主报告已有的调用和投递记录，`koto link` 据此[安排后续操作](realization/ports.md#plan-a-route-change)。如果运行时保留原始帧，直到两人都收到回复，宿主就[至少需要两个缓冲区槽位](examples/framed/README.md#check-the-cost-of-the-retry)。一个保存原始帧，另一个先给 Bo 发送回复，再给 Ada 重发。

[在线示例](examples/framed/README.md#retry-an-award-on-a-new-route)让 Go 服务端和 TypeScript、WebAssembly 客户端按这个顺序执行。运行示例需要 Node.js 24 和相应的 [Linux I/O 环境](examples/framed/README.md#run)。

```sh
sh examples/framed/award.sh
```

两个客户端都显示 Ada 获胜。交换座位后，两个客户端都显示 Bo 获胜。无论谁获胜，最初负责 I/O 的一方都要等到处理完最后一条完成通知，才能归还第一个缓冲区。

要用 Go 运行整轮游戏，可以执行 `sh examples/framed/native.sh`，[生成裁判和两名玩家的程序](examples/framed/README.md#generate-the-table-and-both-players)。脚本会用分帧消息和字节流各玩一轮。

在 [64 人对局](examples/framed/README.md#change-routes-with-an-award-in-flight)中，宿主需要调整路由时，已有 8 名玩家知道 Ada 获胜。按两种方案重新分组，赢家都是 Ada，但只有一种方案与已经完成的消息交换一致。Koto 根据各个中继节点的执行进度，判断哪种方案可行，并算出还要发送哪些消息。

## 让宿主执行端点的 I/O

端点决定下一步执行什么操作，宿主决定如何执行。使用可移植端点时，宿主通过 `KotoOffer` 读取下一步操作。在 Go 中，`koto compile` 可以把每个操作绑定到宿主方法，让生成的 `Step` 直接调用该方法。

例如，在[多人游戏大厅](examples/lobby/README.md#bounded-session-transport)中，可以把 TCP 换成有界队列。宿主等待投票的方式随之改变，判断能否开局的仍是原来那组程序。

请从[仓库根目录](#从源码安装)运行以下示例。可以使用[内存中的宿主](#检查程序)、[回放通信记录](#检查执行轨迹)，或运行[基于 `urex` 的 TCP 发送端](#在-urex-上运行发送端)。

[安装宿主运行时](AGENTS.md#install-the-host-runtime) · [跟踪一张选票在 Go 运行时中的流转](rules/runtime/packages.md#follow-one-ballot) · [Go I/O 包](https://code.hybscloud.com/)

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
GOWORK=off koto check -binding examples/compiler/host.json -host examples/compiler/exchange \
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

[报告](realization/execution.md#acceptance-and-output)分别记录端点是否已返回（`execution.source_done`）和已受理的 I/O 请求是否全部结束（`execution.requests_drained`）。这里两项都是 `true`。在[取消请求的示例](examples/execution/README.md#replay-the-cancellation)中，端点可以在取消请求尚未完成时返回。

复制这份记录，把最后一条完成通知里的 `"more": false` 改成 `"more": true`，再回放一次。请求 7 仍在借用缓冲区，因此 Koto 拒绝 `release payload`。[记录格式与借用检查](realization/execution.md)

请求还在借用缓冲区时，剩下的代码可以怎么改？[在 `close` 之后暂停回放](examples/branching/README.md#inspect-the-remaining-source)，用 `koto trace -edit` 比较三种写法。只有一种既释放了缓冲区，又返回了收到的值。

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

`Framed.TrySend` 接受这一帧时会返回一张回执。关闭输出后不能再发送新帧。宿主保留这张回执，直到运行时用完缓冲区。

两条不同的指令都可能返回 `iox.ErrWouldBlock`。接手的工作协程根据保存的地址就能知道[该重试哪一步](examples/framed/README.md#what-to-retry)。

| 地址 | 等待原因 | 重试的操作 |
| ---: | --- | --- |
| 0 | 唯一的记录槽位仍由上一帧占用。 | 等宿主归还上一帧的回执后，再发送判定。 |
| 2 | 运行时已接受判定帧，仍在使用它的缓冲区。 | 归还这一帧的回执。 |

在 `["release",0,3]` 中，`0` 指资源 `payload`，`3` 是释放成功后前往的地址。成功释放缓冲区的这次 `Step` 调用会返回 `true`，同时将 `done` 置为真。

### 在 urex 上运行发送端

为了观察这段等待过程，[测试宿主](examples/framed/host.go)特意用 8,193 个值为 `1` 的字节表示 `true`，让最后一个字节单独占用一个数据块。这样，[测试](examples/framed/send_test.go)就能在对端读完整条消息之后、运行时处理最后一条完成通知之前暂停。

在启用 `io_uring` 的 Linux 6.18 或更高版本上，通过 TCP 回环比较生成的发送端与手写版本。竞态检测器需要 C 编译器。[从指令图构建并验证发送端](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramed(ReceiptReuse|Send)$' -v .
```

在 `TestFramedReceiptReuse` 中，宿主归还上一帧的回执后，发送端从地址 0 重试。新帧复用了同一个槽位，但旧回执的副本无法释放新帧。

在 `TestFramedSend` 中，对端已读完 8,193 个字节，`Receipt.Return` 却仍返回 `ErrWouldBlock`。新的工作协程从地址 2 接手，继续访问原来的 I/O 所有者。最后一条完成通知处理完毕后，`Step` 归还回执。对端只收到一次判定，测试输出 `records=0, receipts=0`。

[TCP 帧发送示例](examples/framed/README.md) · [交接测试](examples/framed/send_test.go)

### 把钥匙留到下次进门

如果回复还在等空闲的帧槽位，游戏里的情况却变了，该怎么办？假设在一座地牢里，每名玩家最多能带一把钥匙。入口开放时，队员可以消耗钥匙进门。来得太早，就把钥匙留到下次用。

房间根据玩家到达时的情况判断其是否有资格进入。[门的程序](examples/framed/gate/gate.koto)记住玩家手里有没有钥匙。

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

`serve` 每次接收一条 `Visit` 消息，发回 `open` 的值，并把 `keep` 的值带到下一轮。两条[定律](realization/roles.md#check-a-service)检查玩家持钥状态和到访信息的全部八种组合，验证实际判定结果。第一次归约得到 `Turn(false, true)`。玩家刚找到一把钥匙，虽然未能入场，但仍保留这把钥匙。

第二次归约得到 `fn holding(v: Visit): Turn = Turn(v.mayEnter, !v.mayEnter);`。玩家已有钥匙时，是否开门只取决于入场资格。端点仍会接收 `Visit` 的两个字段。

[房间](examples/framed/gate/room.go)用 `tempo` 跟踪玩家是否在队伍中、入口是否开放。角色定义下方的 [Go 代码块](compiler.md#embedding-go)里，`NewVisit` 在玩家到达时用 `cove` 检查这两个条件。房间通过 `sess` 发送一条 `Visit` 消息。代码块还定义了 `ReceiveBool`，连续调用两次就能读出同一次到访的两个字段。

`koto compile` 把这些声明和[生成的方法](examples/framed/gate/gate_koto.go)写入同一个 Go 文件。发送回复时，生成的方法会调用 [`SendBool`](examples/framed/gate/host.go)。宿主用 `takt` 把 `kont` 挂起的操作提交给 `urex`。槽位仍被占用时，`iox.ErrWouldBlock` 让这条回复留待重试。

门禁角色收到 `foundKey` 后，先绑定这一位的值，再判断真假，然后才请求 `mayEnter`。第一条命令检查每次到访期间[连续的内部归约是否都不超过两步](realization/roles.md#bound-internal-work)。等待 I/O 的时间不计入这两步。

第二条命令运行 [TCP 回环测试](examples/framed/README.md#run)，需要启用 `io_uring` 的 Linux 6.18 或更高版本，以及供竞态检测器使用的 C 编译器。

```sh
koto check -max-silent 2 examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestGate$' -v .
```

[测试](examples/framed/gate_test.go)保留第一次回复的回执，直到玩家第二次到访时入口再次关闭。玩家依次看到**门关、门开、门关**。第二次到访用掉了之前留下的钥匙。入口再开放时，玩家得另找一把。[编译并检查这条规则](examples/framed/README.md#carry-a-key-between-visits)

## 多人游戏示例

一轮结束后，比赛可以继续，也可能有玩家加入或工作进程交接。以下示例展示如何检查这些变化。请在[仓库根目录](#从源码安装)使用同一份源码构建的命令行工具运行示例。[工具指南](tooling.md) · [示例索引](examples/INDEX.md)

| 任务 | 示例 |
| --- | --- |
| 延续对局 | [连续踢点球](#连续踢点球) · [中途切换射手程序](#在一轮游戏中切换球员程序) |
| 在对局中调整规则 | [更改平局判定规则](realization/roles.md#change-a-rule-during-a-request) · [向双方发送结果时保留已作出的裁决](examples/framed/README.md#change-a-tie-breaker-during-play) |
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

把比赛暂停在第一个进球之后。守门员已经发出了下一次扑救的方向，裁判收到了吗？为每条单向通信路径设置一个队列，重放[三名参与者各自的记录](examples/penalty-kick/README.md#which-messages-are-still-in-flight)。

```sh
koto link -repeat -fifo -calls "$series/cut.json" "$series/series.json"
```

报告的 `in_flight` 字段里还有守门员发出的方向（`true` 表示向左）。重放这组记录，每个队列只需一位。去掉 `-fifo` 再运行一次，要求每次发送和对应的接收同时完成。这时 Koto 会报告 `role "keeper" action 3 (send to "referee")`，说明守门员的第 3 个操作还没有对应的接收。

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

八名玩家全部准备好才能开局。六个投票节点两两汇总选票，裁判再沿树把结果传回所有玩家。[房间配置](examples/lobby/inferred.json) 指定了每个投票节点和[裁判](examples/lobby/referee/role.koto) 分别从谁那里收票。其余通信对象由 Koto 推导。

先用 `koto link` 预测投票结果。Go 宿主逐一核对消息和返回值是否符合预测（`-expect`），同时记录实际的调用（`-record-calls`）。

```sh
room=$(mktemp -d)
koto link examples/lobby/inferred.json > "$room/expected.json"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json \
  -expect "$room/expected.json" -record-calls "$room/calls.json" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

`player7` 投了 `false`，因此 15 个参与者都返回 `false`。每个投票节点都把端点交给同一进程中的另一个 Go 工作协程。要核对交接前后的执行过程，可以用同一份房间配置回放调用记录。

```sh
koto link -calls "$room/calls.json" examples/lobby/inferred.json
```

Lean 检查每张选票由谁发给谁、发送与接收的时间区间是否重叠，以及每个参与者是否关闭了会话并释放了选票缓冲区。`koto/checked-calls/1` 报告中的 `calls_sha256` 是所检查记录的摘要。[用同一份证书检查另一份记录](examples/lobby/README.md#checking-a-recorded-room)

将三条命令中的 `inferred.json` 都替换为 [unanimous.json](examples/lobby/unanimous.json) 后，结果变为 `all_ready=true`。房间仍然交换 28 条消息，完成 6 次交接。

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
koto link -timeout 30m -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

`execution.roles` 显示玩家轮询了七次，赛场轮询了六次。每个操作最多可以重试两次。从[调用记录](examples/ports/calls.json)中可以看到，玩家首次移交缓冲区时受阻，新的工作协程接手后再次尝试。两次记录中都有 `"exchange":1`。只要宿主记录了交互编号，Koto 就会[对照执行计划核对它](realization/ports.md#record-and-replay-calls)。

试着[只回放玩家的前六个事件和赛场的前两个事件](realization/ports.md#which-call-can-commit-next)。此时赛场已经知道玩家选了什么动作，玩家还得等请求 7 完成才能交出缓冲区。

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
