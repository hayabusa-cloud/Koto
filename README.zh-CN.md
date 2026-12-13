# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![基准测试](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go 测试覆盖率报告](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![命令行参考](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | **简体中文** | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Koto 是一门面向多人交互的系统编程语言。每个参与者都有一个小程序，称为「端点」，描述它收发的消息和拥有的资源。

以点球为例，进球与否由裁判判定。如果更新游戏时还有一名球员在等裁判的回复，双方最终看到的结果也应该一致。

先单独检查裁判的程序，再把它和射手、守门员的程序连起来，就能看到双方各自收到了什么。Koto 可以把检查过的程序保存为可移植的指令图，这就是它的中间表示（IR）。用同一组指令图，可以为采用 `code.hybscloud.com` 运行时的 Go 服务端生成裁判程序，为浏览器生成球员程序。

[试踢一球](#双人点球) · [与编程智能体协作](#让编程智能体使用-koto) · [连续踢点球](#连续踢点球)

## 安装

请准备 Go 1.27 或更高版本和 [elan](https://lean-lang.org/install/)。把 Go 安装可执行文件的目录加入 `PATH`（由 `GOBIN` 指定，默认为 `$(go env GOPATH)/bin`）。

**从源码安装。** 要运行仓库里的示例，请在仓库根目录安装与源码配套的 Lean 工具链、编译器和验证工具。

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

**安装已发布的命令行工具。** 没有下载源码也能试用 Koto。在空目录中为工具单独创建一个 Go 模块。

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

按照指南中的 `elan` 命令安装与编译器配套的 Lean 工具链，再用 `koto doctor` 检查环境。

反复修改端点时，可以在当前终端执行 `export LAKE_ARTIFACT_CACHE=true`，让 Lake 复用已编译的证明库。每改一稿，Lean 都会检查这一稿的证书。

## 双人点球

在仓库根目录运行[点球示例](examples/penalty-kick/round.json)。射手往左踢，守门员往右扑，双方都收到 `true`，表示球进了。

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

要自己搭建这一轮点球，在空目录中把下面的[裁判程序](examples/penalty-kick/referee.koto)保存为 `referee.koto`。守门员扑向射门的另一侧就算进球。裁判只比较一次方向，把同一个 `goal` 值发给双方。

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

从裁判的角度读第一行。每个 `?Bool` 表示接收一个布尔值，每个 `!Bool` 表示发送一个布尔值，`end` 表示可以关闭会话。

### 先检查一个角色

还没写球员程序时，就可以先检查裁判。末尾的 `-` 让 Koto 从标准输入读取草稿，`-json` 则输出[机器可读的报告](tooling.md#machine-readable-results)。

```sh
koto check -timeout 30m -json - < referee.koto
```

报告里的 `result_type` 为 `Bool`，`residual.HasSession` 为 `false`。这说明裁判返回判定时已经关闭了会话。`required_bindings` 列出服务端需要提供的三个操作，即 `recv.bool`、`send.bool` 和 `close`。

### 分别试踢进球和扑救

两名球员都先发出自己选择的方向，再等裁判回复。把这个球员程序保存为 `left.koto`。方向值 `true` 表示左，`false` 表示右。

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

把裁判和射手的程序导出为 `.kir` 指令图。每份指令图和对应的 `.proof.lean` 文件放在一起。再复制一份球员程序，改成让守门员向右扑。

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

把下面的配置保存为 `round.json`。它把裁判和射手的指令图与守门员的源码连成一局。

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

裁判先接收射手的选择，也先给射手回复。每名球员各收发一次，所以 Koto 能推断出两个 `null` 位置都对应守门员。[如何推断通信对象](realization/linking.md#which-peers-follow-from-the-declarations) · [试试有歧义的配置](examples/penalty-kick/README.md)

试踢两次。第二次只改守门员的扑救方向。

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

`messages` 的最后两条记录是双方收到的判定，`participants` 列出三个程序各自的返回值。

| 配置 | 射门 | 扑救 | 双方收到的判定 | 三个程序的返回值 |
| --- | --- | --- | --- | --- |
| `round.json` | 左 | 右 | `true` | `true` |
| `save.json` | 左 | 左 | `false` | `false` |

会话规定裁判要发送两个布尔值。试踢这两球可以检验判定是否符合规则。[计分测试](examples/penalty-kick/round_test.go)覆盖射门和扑救方向的全部四种组合。

## 让编程智能体使用 Koto

> 我往左踢。守门员往左扑，双方都应该看到球被扑出。守门员往右扑，双方都应该看到进球。先核对这两次的结果，再生成 Go 服务端的裁判程序和浏览器端的球员程序。

把规则、两种预期结果和 `koto guide` 的输出交给智能体。[随编译器提供的指南](AGENTS.md)包含上面三个文件的内容和检查命令。已有项目可以保留原来的说明，让智能体同时阅读两份指南。在新建的空目录里，可以直接保存这份指南。

```sh
koto guide > AGENTS.md
```

假设有人把计分规则改成了 `let goal = true;`。裁判程序仍能通过 `koto check`，但重新导出指令图后，`save.json` 也会显示进球。智能体只需修正 `referee.koto`，重新检查并导出指令图，再把两球都试踢一遍。球员程序可以保持原样。

## 生成服务端和客户端代码

两局的结果都符合规则后，分别用源文件核对保存的指令图及其证明，再用比赛配置里指定的指令图生成两端的代码。

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
```

在生成的 Go 包 `endpoint` 中，`KotoOffer` 告诉服务端下一步该执行什么操作。宿主尝试执行后，把结果交给 `KotoNext`。如果 I/O 暂时无法完成，传入 `committed = 0`，下次还能继续同一操作。Go 服务端也可以把操作直接绑定到原生运行时。TCP 帧发送示例就用到了 `urex.Framed.TrySend`。[宿主调用](realization/endpoint-ir.md#project-to-a-host-driven-target) · [Go 绑定示例](examples/framed/host.go)

浏览器可以加载 `striker.wasm`，也可以导入由 `striker.ts` 编译出来的 JavaScript。裁判的回复到达时，把它交给球员程序，再显示程序返回的判定。面向原生客户端时，`.cs` 生成 C# 源码，`.hpp` 生成 C++17 头文件。[客户端编译目标](examples/penalty-kick/README.md#compile-the-striker-for-a-client)

要运行联网的 Go 服务端，请在服务端模块中加入 `code.hybscloud.com/urex`。它需要启用 `io_uring` 的 Linux 6.18 或更高版本。标准 Go 即可，也可以选用 Atomix Go。[安装宿主运行时](AGENTS.md#install-the-host-runtime) · [Go I/O 软件包](https://code.hybscloud.com/)

接下来的示例都在 Koto 仓库根目录运行，请使用与源码配套的命令行工具。[工具指南](tooling.md)

## 连续踢点球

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

`repeat` 让每轮按相同顺序收发消息，`become` 把选好的方向带入下一轮。先检查格式，再检查守门员的程序，最后把三个角色连起来。

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

守门员的指令图只有四条指令（`graph_nodes`）。左右两个方向各对应两种情况，准备发送方向或正在等判定。链接报告里的 `period` 依次是进球、扑出、进球、扑出。四球之后，三方都回到各自的起始指令，[这组点球就能重复进行](realization/roles.md#carry-a-decision-into-the-next-turn)。

踢完四次，守门员又准备往右扑，但已经丢了两球。假如[新版守门员有一个每丢四球就归零的计数器](realization/roles.md#move-to-the-state-reached-by-this-match)，它就得区分此刻和开场时的状态。针对这两个版本，`koto relocate -history` 可以算出一张表。宿主从开场起按表更新状态，除了当前指令地址，只需多记一位。

在 [Beacon](examples/beacon/README.md) 中，裁判向第一个符合条件的申领者发送 `Award`，并记住获奖者直到本轮结束。获奖者再次申领时收到 `Receipt`，另一名玩家申领时收到 `Refused`。

## 在一轮游戏中切换球员程序

回到只踢一球的例子。假设给射手加一个练习模式。它照常射门、接收裁判的判定，最后总是返回 `true`。如果一球已经踢出，什么时候可以切换到练习模式，又能兑现原程序应当返回的结果？`koto relocate` 会逐一检查旧程序的每个指令位置。

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

```text
[null,null,2,3,null,null]
```

用旧程序当前的指令地址查表。单看射手的程序，在地址 1 可能收到两种判定中的任何一种。进球后可以在地址 2 切换，然后关闭会话并返回 `true`。扑救成功后则会到达地址 4，该项为 `null`，因为原程序此时应当向调用方返回 `false`。[运行切换示例](examples/penalty-kick/README.md#change-a-player-during-a-round) · [恢复地址的含义](realization/endpoint-ir.md#resume-in-another-layout)

裁判先答复射手，再答复守门员。如果守门员收到判定时射手还在等待，宿主就知道射手的队列里已经有了回复。能否在地址 1 切换程序，还要看回复的值。用 Node.js 运行三个角色的 WebAssembly 程序就能看到区别。[运行判定已入队的切换示例](examples/penalty-kick/README.md#switch-with-a-queued-verdict)

```sh
node examples/penalty-kick/queued-verdict.mjs
```

最后三行会显示每一球用的是哪个版本的射手，以及它的返回值。

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

前两次跑的是同一粒进球。报告给出队列里的值 `true`，宿主就可以切换射手程序。如果没有报告这个值，射手仍须能处理两种判定。如果报告的是 `false`，就要保留原版射手，因为练习版会在球被扑出时也返回 `true`。

## 连接多人游戏大厅

同样的连接方法也适用于八名玩家投票决定是否开局的房间。六个投票节点两两汇总选票，裁判再沿树把结果传回所有玩家。房间配置指定一部分通信对象，其余交给 Koto 推导。运行一个房间，就能把实际收发的消息和各方返回值与链接器的预测逐一核对。[房间配置](examples/lobby/inferred.json) · [裁判程序](examples/lobby/referee/role.koto)

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

一名玩家投了 `false`，因此所有参与者都返回 `false`。六个投票节点各将运行中的端点交给另一个 Go 工作协程。

同一个房间也能通过有界 `sess` 队列通信。队列满时，适配器会保留 `takt.Step` 返回的 `kont` 挂起操作，等队列有了空位再重试同一次发送。宿主用 `tempo` 记录会话进度和选票是否已经释放。释放前，它用 `cove` 确认会话已经关闭，而且自己仍持有选票。[有界队列通信](examples/lobby/README.md#bounded-session-transport) · [选票的生命周期](examples/lobby/wire/port.go)

对于有限轮次的房间协议，`koto link -fifo` 可以算出让所有参与者都能结束的最小统一队列容量。各条路线的容量可以不同时，用 `-placements`。在[循环接力赛](realization/roles.md#when-everyone-sends-first)中，三个队列若等大，各需两个槽位。按 2–1–1 分配也能跑完每一圈。[队列容量分配](realization/linking.md#buffered-delivery)

### 当玩家加入和离开时

大厅里的玩家名单是固定的。在[展厅](realization/discovery.md)里，Aya 和 Bo 要离开，Cy 要加入。Pip 希望在这期间一直由同一名向导带路。变动前后的名单都能保证 Pip 由 Grove 带领，但如果 Cy 先加入，Pip 就有可能暂时被分给 Lantern。

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto 把 Aya 的离开列在 `handoff.wait_for` 里，把 Cy 的加入列在 `handoff.hold` 里。按这个方案，Aya 一离开，Cy 就能加入。Bo 随时都能离开。用 `-applied` [重放变动记录](realization/discovery.md#did-the-host-follow-the-plan)，在 `applied.enabled` 中就能看到宿主接下来可以执行哪些变动。

## 让宿主执行端点的 I/O

玩家离开时，服务端可能还在发送消息。即使对方已经读完消息，运行时也可能还在使用发送方的缓冲区。宿主怎样判断什么时候可以释放它？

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

从左到右读 `!Bool.?Unit.end`。`!Bool` 表示发送布尔值，`?Unit` 表示接收一条不带数据的确认消息，`end` 表示此时可以关闭会话。执行 `close` 后，端点仍持有 `payload`，所以还要在返回前释放缓冲区。

可以先检查示例程序，再选择宿主。Koto 会报告检查了多少项操作，以及端点返回时仍持有哪些资源。

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions; 0 residual resources; session present: false
```

要看看会话声明能检查什么，可以复制示例文件，把 `send true;` 改为 `send ();`，然后对副本运行 `koto check`。它会指向改动的那一行，提示 `expected send Bool`。这里的 `()` 是 `Unit` 类型的值。

### 编译并运行程序

这次交互通过本地检查后，就可以为四个操作分别指定 Go 方法。绑定文件给出方法名，内存中的宿主提供实现。编译端点，用同一份源码和宿主验证生成的 Go 文件，然后运行示例。[绑定文件](examples/compiler/host.json) · [Go 宿主](examples/compiler/exchange/host.go)

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

Go 测试检查输出是否为 `true [1 2 3 4]`。布尔值是返回值，四个数字是宿主依次记录的发送、接收、关闭会话和释放缓冲区。`koto compile` 还会在 Go 文件旁写入 Lean 证书，并用 JSON 记录验证时的输入。[可运行的 Go 示例](examples/compiler/exchange/exchange_test.go) · [编译器与宿主契约](compiler.md)

在这个内存宿主上，用同一套 Go 工具链编译时，测试显示生成的 `Step` 与手写实现有完全相同的指令字节和重定位记录。生成的状态机执行完四个操作，堆分配次数为零。[复现 Go 开销比较](examples/compiler/README.md#reproduce-cost-checks)

### 检查执行轨迹

内存宿主可以立即完成每个操作。在套接字上，一次接收可能要轮询好几次。回显示例提供了 `.koto` 源码、可移植的 `.kir` 指令图，以及宿主每次应答的记录。检查指令图并重放这些应答，就能看到端点究竟回送了哪个值。[回显源码](examples/branching/echo.koto) · [可移植 IR](examples/branching/echo.kir) · [事件记录](examples/branching/trace.json)

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

第一次接收报告 `wouldBlock`，其中的 `true` 只是占位值。下一次接收成功，得到的是 `false`，因此端点发回并返回 `false`。在对应请求收到最终完成通知前，缓冲区仍被借用。JSON 报告中的 `execution.source_done` 表示端点是否已执行完毕，`execution.requests_drained` 表示尚在处理的 I/O 请求是否已全部结束。

复制轨迹文件，把最后一条完成通知中的 `"more": false` 改成 `"more": true`。由于请求仍借用缓冲区，Koto 会拒绝 `release payload`。在真实连接上，`urex` 接受一帧数据时就会给发送方一张回执。即使对端已经读到最后一个字节，`Receipt.Return` 仍可能返回 `ErrWouldBlock`。只有发送结束、运行时已释放缓冲区，这次调用才会成功。[轨迹格式与借用检查](realization/execution.md) · [发送带帧 TCP 消息的示例](examples/framed/README.md)

## 阅读语言规范

对于有限端点，Lean 检查源码和编译所得的指令图在相同应答下是否给出相同的后续操作、返回相同的值。对于[循环角色](realization/roles.md#checking-a-cycle)，Lean 检查两者在任意有限次轮询中是否始终一致。宿主负责驱动 I/O、调度各方，并跟踪尚未归还的资源。[语言概览](KOTO.md) · [核心演算](kernel.md) · [记号](notation.md) · [证明与假设](correspondence.md)

在通过检查的位置，宿主可以让端点切换到新版程序，已经发出的 I/O 仍由原来的所有者负责。如果各条执行通道的事件顺序已知，Koto 还能推导出每条通道至少要推进到哪一步，才能释放共享缓冲区。[交接与 I/O 所有权](realization/execution.md#worker-retries-at-a-surviving-custodian) · [释放顺序](realization/retirement.md) · [回执检查](realization/causality.md)

对于会终止的工具函数，Koto 也可以生成对宿主函数的直接调用。[可移植目标](realization/endpoint-ir.md) · [辅助函数示例](examples/pure.md#native-calls)

在源码根目录运行 `koto-validate`，即可重跑独立验证。架构与元理论文档介绍更完整的语言设计，以及各项性质所需的证明。轮询次数上界取决于宿主的重试预算，能否满足实际截止时间则需要单独验证。[验证说明](validation.md) · [轮询上界](realization/progress.md) · [架构](architecture.md) · [证明义务](metatheory/properties.md) · [仓库索引](INDEX.md)

## 许可证

[MIT 许可证](LICENSE)。© 2026 Robin He 和 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
