# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![基准测试](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go 测试覆盖率报告](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![命令行参考](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | **简体中文** | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Koto 是一种描述多人游戏协议的中间表示语言。每个参与者的程序称为「端点」，描述它收发的消息和拥有的资源。

同一脚[点球](#双人点球)，射手看到「进球」，守门员却看到「扑出」。两人都按约定收到了一个布尔值。要找出判定为何不一致，可以先单独检查裁判的端点，再把三个端点链接起来，对照裁判发出的两条回复。

Koto 用这些端点生成 Go 服务端和客户端的协议代码。传输方式由你选择。在 [TCP 帧发送示例](#从消息到-go-方法)中，`send` 编译为对 Go 方法的直接调用。这个方法通过 [code.hybscloud.com](https://code.hybscloud.com/) 的 I/O 运行时 `urex` 发送数据帧。

[安装](#安装) · [第一轮](#双人点球) · [生成代码](#生成服务端和客户端代码) · [编程智能体](#让编程智能体使用-koto) · [多人游戏示例](#多人游戏示例) · [Go I/O](#让宿主执行端点的-io) · [语言规范](#阅读语言规范)

## 安装

请准备 Go 1.27 或更高版本，并用 [elan](https://lean-lang.org/install/) 安装配套的 Lean。将 Go 的可执行文件目录（`GOBIN`，默认为 `$(go env GOPATH)/bin`）加入 `PATH`。下面两种安装方式任选其一。

### 只安装命令行工具

只安装命令行工具就可以[试踢一轮点球](#双人点球)，并生成服务端和客户端的代码。在空目录中执行以下命令。

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

执行 `koto guide` 输出中的 `elan toolchain install` 命令，再运行 `koto doctor` 检查环境。

### 从源码安装

[多人游戏示例](#多人游戏示例)和 [Go I/O 示例](#让宿主执行端点的-io)需要仓库中的文件。请在仓库根目录安装配套的 Lean 工具链、命令行工具和验证工具。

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

射手选择射门方向，守门员选择扑救方向。双方都用 `true` 表示左，`false` 表示右。方向不同就进球，裁判给两人都发 `true`。方向相同则扑出，裁判给两人都发 `false`。

### 先检查一个角色

新建一个目录，把[裁判的程序](examples/penalty-kick/referee.koto)保存为 `referee.koto`。裁判只计算一次 `goal`，再将结果分别发送给两名球员。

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

从裁判的角度读第一行。先接收两个布尔值（`?Bool`），再发送两个布尔值（`!Bool`），到 `end` 就可以关闭会话。计分规则写在 `let goal = shotLeft != diveLeft;` 这一行。

还没写球员程序，就可以先检查裁判。末尾的 `-` 表示从标准输入读取程序，`-json` 让 Koto 输出[结构化报告](tooling.md#machine-readable-results)。

```sh
koto check -timeout 30m -json - < referee.koto
```

报告显示，裁判返回布尔值（`result_type` 为 `Bool`）时，会话已经关闭（`residual.HasSession` 为 `false`）。`required_bindings` 列出了宿主需要提供的三个操作，分别是 `recv.bool`、`send.bool` 和 `close`。

反复修改端点时，可以在当前终端执行 `export LAKE_ARTIFACT_CACHE=true`，让 Lake 复用已编译的证明库。每改一稿，Lean 都会检查这一稿的证书。

### 进球与扑救

两名球员遵循相同的协议。各自发出方向，收到裁判的判定后将其返回。把选择左边的球员程序保存为 `left.koto`。

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

让选择左边的球员担任射手。用 `koto ir` 导出裁判和射手的程序，再复制一份球员程序，改成向右扑救的守门员。

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

编辑端点时，修改 `.koto` 源文件。导出的 `.kir` 文件包含这份源码和一张可移植的指令图。请将指令图与对应的 Lean 证书一起保存，例如 `referee.kir` 和 `referee.kir.proof.lean`。

将下面的阵容保存为 `round.json`。这里用两张指令图和守门员的源码组成一轮比赛。

```json
{
  "format": "koto/link/1",
  "roles": [
    {"name": "referee", "source": "referee.kir", "peers": ["striker", null, "striker", null]},
    {"name": "striker", "source": "striker.kir"},
    {"name": "keeper", "source": "right.koto"}
  ]
}
```

`peers` 中的四项依次对应裁判的两次接收和两次发送。第 1、3 项指定射手，表示裁判先接收射手的选择，也先给射手回复。每名球员各收发一次，因此 Koto 可以[推断出两处 `null` 都是守门员](realization/linking.md#which-peers-follow-from-the-declarations)。[试试有歧义的配置](examples/penalty-kick/README.md)

把三个参与者链接起来，试踢两次。射手两次都射向左边，守门员第一次扑向右边，第二次扑向左边。

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

### 对照双方的判定

再试一次刚才被扑出的点球。这次只改裁判程序副本的第 5 行，把发给射手的第一条回复改成 `send true;`。这样射手收到的判定就总是「进球」。

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]kir/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

每份链接报告中，`messages` 的最后两项记录了两名球员收到的回复。读出各自的 `value.Bool`，再与 `participants` 中裁判的返回值对照。

| 配置 | 扑救方向 | 射手收到 | 守门员收到 | 裁判返回 |
| --- | --- | --- | --- | --- |
| `round.json` | 右 | `true` | `true` | `true` |
| `save.json` | 左 | `false` | `false` | `false` |
| `split.json` | 左 | `true` | `false` | `false` |

连 `split.json` 也能通过协议检查。第一条回复的类型和接收者都正确，只有值不符合计分规则。[计分测试](examples/penalty-kick/round_test.go)遍历射门和扑救方向的四种组合，确认两条回复和三个返回值都等于 `shotLeft != diveLeft`。

## 生成服务端和客户端代码

用 `round.json` 和 `save.json` 中的 `referee.kir` 生成服务端代码。只有 `split.koto` 包含那条错误的回复。如果修改了原版裁判程序，请重新导出指令图，再链接这两轮。

`koto ir -check` 根据源码核对指令图和证书。`koto target` 根据文件扩展名选择输出格式。加上 `-check` 后，它会从同一张指令图重新生成 WebAssembly 模块和证书，与已保存的文件逐一比对。

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
koto target -check -o striker.wasm striker.kir
```

| 目标平台 | 如何使用生成的代码 |
| --- | --- |
| Go 服务端 | `referee.go` 定义了 `endpoint` 包。`go build` 检查它能否编译，I/O 循环由服务端提供。 |
| 浏览器 | 直接加载 `striker.wasm`，或导入由 `striker.ts` 编译出的 JavaScript。发出射门方向，把裁判的回复传给射手程序，再显示程序返回的判定。 |
| [原生客户端](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | 输出文件名以 `.cs` 结尾时生成 C# 源码，以 `.hpp` 结尾时生成 C++17 头文件。 |

这张指令图在五种目标上都提供[相同的两个函数](realization/endpoint-ir.md#project-to-a-host-driven-target)。宿主从地址 0 开始，调用 `KotoOffer(pc)` 读取下一步操作或返回值。每次尝试 I/O 后，调用 `KotoNext(pc, committed, received)` 取得下一条指令的地址。

射手在地址 1 等待判定。`received` 为 0 时，可能还没收到回复，也可能已经收到「扑出」的判定。只有接收完成后，宿主才把 `committed` 设为 1。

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

宿主按链接时确定的通信关系收发消息，并记录已传输的字节数。在服务端，`koto compile` 可以将各项操作直接绑定到 Go 方法。[帧发送示例](#从消息到-go-方法)展示了生成的 `Step` 方法如何与 `code.hybscloud.com/urex` 配合。[安装宿主运行时](AGENTS.md#install-the-host-runtime) · [Go I/O 软件包](https://code.hybscloud.com/)

## 让编程智能体使用 Koto

点球游戏里的球员程序可以直接用来解谜开门。每人仍然发出一个选择，等待一条回复。这次，`true` 表示太阳，`false` 表示月亮。

在存放 [`left.koto`](examples/penalty-kick/left.koto) 和 [`right.koto`](examples/penalty-kick/right.koto) 的目录里，让编程智能体先阅读项目说明，再运行 `koto guide`。如果还没有 `AGENTS.md`，可以将[指南](AGENTS.md)保存为这个文件。

```sh
koto guide > AGENTS.md
```

告诉智能体游戏规则和验收方法。

> 设计一扇门。两名玩家选择相同的图案时门就打开，否则关闭。两人看到的结果必须一致。用 `left.koto` 表示太阳，`right.koto` 表示月亮。
>
> 先用 Koto 编写门的程序，用 `koto check -json -` 逐一检查端点。链接全部四种选择组合，把两条回复分别与预期结果对照。如有差异，修改 Koto 源码。
>
> 导出并验证 `.kir` 指令图。为门生成 Go 代码，给两名玩家分别生成 TypeScript 和 WebAssembly 代码。每个客户端都要支持太阳和月亮两种选择。用生成的代码重放这四种组合。

接着，只改一条规则。

> 现在只有图案不同才开门。保留两个客户端，重新测试四种组合。

只需改动门的判断条件。

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

原来两人都选太阳就能开门，现在门会保持关闭。玩家收发消息的方式不变，智能体可以把原有的玩家指令图与新版的门链接起来，只重新生成 Go 代码。

## 多人游戏示例

请在[仓库根目录](#从源码安装)用这份源码构建的命令行工具运行以下示例。[工具指南](tooling.md) · [示例索引](examples/INDEX.md)

| 任务 | 示例 |
| --- | --- |
| 延续对局 | [连续踢点球](#连续踢点球) · [中途切换射手程序](#在一轮游戏中切换球员程序) |
| 管理游戏大厅 | [连接 15 个参与者](#连接多人游戏大厅) · [安排玩家进出](#当玩家加入和离开时) |
| 用有限的信息做决策 | [接手比分复核](#交接时需要保留的状态) |
| 追踪消息 | [回放一轮交互](#回放一回合中双方的操作) · [通过 TCP 发送](#在-urex-上运行发送端) |

### 连续踢点球

连续踢点球时，[守门员](examples/penalty-kick/series/keeper.koto)第一球往右扑，丢球后换边。[射手](examples/penalty-kick/series/striker.koto)则在球被扑出后换边。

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

`repeat` 指定每轮收发消息的顺序，`become` 把守门员选定的方向带入下一轮。以下命令依次检查代码格式和守门员的程序，再链接三个角色。

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

守门员的指令图有四条指令（`graph_nodes`）。每个方向对应两条指令，一条发送扑救方向，另一条接收判定。链接报告中的 `period` 依次为进球、扑出、进球、扑出。三个角色都回到各自的起始指令，因此[这一序列可以重复执行](realization/roles.md#carry-a-decision-into-the-next-turn)。

踢完四次，守门员又准备往右扑，但已经丢了两球。假如[新版守门员有一个每丢四球就归零的计数器](realization/roles.md#move-to-the-state-reached-by-this-match)，它就得区分此刻和开场时的状态。针对这两个版本，`koto relocate -history` 可以算出一张表。宿主从开场起按表更新状态，除了当前指令地址，只需多记一位。

在 [Beacon](examples/beacon/README.md) 中，裁判向第一个符合条件的申领者发送 `Award`，并记住获奖者直到本轮结束。获奖者再次申领时收到 `Receipt`，另一名玩家申领时收到 `Refused`。

### 在一轮游戏中切换球员程序

[练习版射手](examples/penalty-kick/practice.koto)与原版发送相同的射门方向，接收相同的判定。即使球被扑出，它也总是返回 `true`。`koto relocate` 逐条检查原程序的指令，找出切换后仍能保持后续操作和返回值不变的位置。

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

```text
[null,null,2,3,null,null]
```

用[原版射手的指令地址](#生成服务端和客户端代码)查表，下标从 0 开始。数字表示练习版可以从哪个地址继续。`null` 表示仅凭两个程序无法保证在此处安全切换。

| 原地址 | 状态 | 只看端点，练习版能否接手 |
| --- | --- | --- |
| 0 或 1 | 尚未射门，或正在等待判定 | 不能。球仍有可能被扑出。 |
| 2 或 3 | 进球 | 可以。两版都返回 `true`，从原地址继续即可。 |
| 4 或 5 | 扑出 | 不能。原版必须返回 `false`。 |

[运行切换示例](examples/penalty-kick/README.md#change-a-player-during-a-round) · [恢复地址的含义](realization/endpoint-ir.md#resume-in-another-layout)

在地址 1，还可以从整轮交互中获得更多信息。裁判先给射手回复。如果守门员已经读到判定，而射手还在等待，射手的回复一定已经入队。用 Node.js 运行[三个 WebAssembly 程序](examples/penalty-kick/README.md#switch-with-a-queued-verdict)，看看 `koto link -replace` 如何利用这条信息。

```sh
node examples/penalty-kick/queued-verdict.mjs
```

最后三行会显示每一球用的是哪个版本的射手，以及它的返回值。

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

前两球都进了。守门员已经读到判定，所以宿主知道射手的回复已经入队。第一次，裁判还报告了回复的值 `true`，宿主因此可以切换程序。如果没有报告，或报告确认球被扑出，就由原版射手完成这一轮。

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

### 交接时需要保留的状态

在[比分复核](examples/lobby/README.md#choosing-a-referee-at-handoff)中，复核员每次都调用 `inspect`。如果后续工作都由它处理，就可以忘掉已收到多少次回复。如果还可能交给两名裁判中的任意一名，这个计数就很重要。一名裁判循环调用 `camera, score`，另一名循环调用 `camera, camera, score`。

两个周期每六次回复对齐一次。根据[允许的交接路径](examples/lobby/referee/routes.json)，Koto 推导出复核员除了保留当前值，还需要记录回复次数除以六的余数。[如何解读结果](examples/pure.md#keeping-a-review-ready-for-another-move)

### 当玩家加入和离开时

大厅里的玩家名单是固定的。在[展厅](realization/discovery.md)里，Aya 和 Bo 要离开，Cy 要加入。Pip 希望在这期间一直由同一名向导带路。变动前后的名单都能保证 Pip 由 Grove 带领，但如果 Cy 先加入，Pip 就有可能暂时被分给 Lantern。

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto 把 Aya 的离开列在 `handoff.wait_for` 里，把 Cy 的加入列在 `handoff.hold` 里。按这个方案，Aya 一离开，Cy 就能加入。Bo 随时都能离开。用 `-applied` [重放变动记录](realization/discovery.md#did-the-host-follow-the-plan)，在 `applied.enabled` 中就能看到宿主接下来可以执行哪些变动。

### 回放一回合中双方的操作

[玩家](examples/ports/player.koto)发送 `Play(Turn(Scout, true))`，再把缓冲区交给[赛场](examples/ports/court.koto)。赛场回复 `Scout`。双方记录的动作可能相同，对玩家是否已准备就绪的记录却可能不同。用[双方的调用记录](realization/ports.md#check-a-running-game)核对完整消息和缓冲区的交接过程。

```sh
koto link -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

每个操作最多可以重试两次。`execution.roles` 显示玩家轮询了七次，赛场轮询了六次。试着[只回放玩家的前六个事件和赛场的前两个事件](realization/ports.md#which-call-can-commit-next)。此时赛场已经知道玩家选了什么动作，玩家还得等请求 7 完成才能交出缓冲区。

有时，工作协程交接时还有请求尚未完成。在[记分牌示例](realization/ports.md#derive-a-handoff-table)中，`koto trace -updates` 为发送方生成查找表，并确定接手的一方需要哪些更新。[传输方式](realization/network.md)由宿主选择。同一组表可用于管道、有界会话队列和 TCP。

交接前发出的回复可能在交接后才到达。在[双人示例](examples/ports/handoff.md#follow-replies-after-the-cut)中，`live.json` 列出了每种送达报告可能对应的消息。运行 `koto handoff -monitor monitor.go live.json` 即可生成一个 Go 监视器，跟踪交接前发出的哪些回复仍可能到达。

## 让宿主执行端点的 I/O

射手的宿主通过 `KotoOffer` 查询下一步操作。在 Go 服务端，你也可以告诉 `koto compile` 每个操作由哪个方法实现。生成的 `Step` 方法会直接调用宿主的方法，每次尝试一个操作。

请从[仓库根目录](#从源码安装)运行以下示例。可以使用[内存中的宿主](#检查程序)、[回放通信记录](#检查执行轨迹)，或运行[基于 `urex` 的 TCP 发送端](#在-urex-上运行发送端)。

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
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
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

回到点球的例子，裁判只需一个比特就能传达判定。宿主一旦接受这一帧，端点就可以执行 `send` 之后的操作。即使球员已经读到了判定，运行时也可能仍在使用缓冲区。因此，[发送端](examples/framed/send.koto)把关闭输出和释放缓冲区分成两步。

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

为了演示这段时间差，[测试宿主](examples/framed/host.go)特意将一帧的 8,193 个数据字节全部设为 `1`，表示 `true`。前 8,192 个字节填满第一块，最后一个字节单独占用第二块。[测试](examples/framed/send_test.go)因此可以在运行时处理最后一条完成通知前暂停。

请在启用了 `io_uring` 的 Linux 6.18 或更高版本上，从仓库根目录执行以下命令。标准 Go 即可，竞态检测需要 C 编译器。也可以选用 Atomix Go。

这些命令在[示例模块](examples/framed/go.mod)的临时副本中编译 `send.kir`，对照指令图和宿主验证生成的 Go 代码，再通过本机 TCP 回环连接比较生成的发送端和手写实现。

```sh
work=$(mktemp -d)
cp -R examples/framed "$work/"
(
  set -e
  cd "$work/framed"
  export GOWORK=off
  go mod download
  koto ir -timeout 30m -o send.kir send.koto
  cat send.kir
  koto compile -binding host.json -host . -o send_koto.go send.kir
  koto verify -binding host.json -host . -target send_koto.go send.kir
  go test -race -count=1 -run '^TestFramedSend$' -v .
)
```

对端已读完 8,193 个字节，此时 `Receipt.Return` 仍返回 `ErrWouldBlock`。只要还能访问原来的 I/O 所有者，新的工作协程就可以从地址 2 接手。等运行时释放缓冲区，下一次调用 `Step` 就会向 `urex` 归还回执并返回 `true`。对端只收到一帧。[TCP 帧发送示例](examples/framed/README.md) · [交接测试](examples/framed/send_test.go)

## 阅读语言规范

对于顺序执行和分支组成的有限端点，Lean 检查源码和指令图在收到相同回复时，是否给出相同的后续操作并返回相同的值。对于[循环角色](realization/roles.md#checking-a-cycle)，这种比较涵盖任意有限次轮询。

宿主负责调度参与者、执行 I/O，并跟踪尚未结束的借用。轮询次数的上界取决于宿主允许的重试次数。要保证在实际期限内完成，还要限制每次轮询的耗时和每个参与者等待调度的时间。

新版端点可以从通过检查的指令继续执行，尚未完成的 I/O 请求仍由原所有者处理。如果各条执行通道的事件顺序已知，Koto 还能推导出每条通道至少要推进到哪一步，宿主才能释放共享缓冲区。

从仓库根目录运行 `koto-validate -timeout 2h`，即可检查独立发行包。下列文档介绍完整的语言设计、已经证明的性质及其前提。

| 主题 | 相关文档 |
| --- | --- |
| 语言 | [语言概览](KOTO.md) · [核心演算](kernel.md) · [记号](notation.md) · [证明与假设](correspondence.md) |
| 执行 | [交接与 I/O 所有权](realization/execution.md#worker-retries-at-a-surviving-custodian) · [释放顺序](realization/retirement.md) · [回执检查](realization/causality.md) |
| 代码生成 | [可移植目标](realization/endpoint-ir.md) · [辅助函数直接调用宿主的示例](examples/pure.md#native-calls) |
| 验证与限制 | [验证说明](validation.md) · [轮询上界](realization/progress.md) · [架构](architecture.md) · [证明义务](metatheory/properties.md) · [仓库索引](INDEX.md) |

## 许可证

[MIT 许可证](LICENSE)。© 2026 Robin He 和 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
