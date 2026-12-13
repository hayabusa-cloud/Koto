# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![基准测试](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go 测试覆盖率报告](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![命令行参考](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | **简体中文** | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Koto 是一门用于编写多人交互的系统编程语言。每个参与者都有一个独立的小程序，称为「端点」，描述它收发的消息和拥有的资源。

假设你想在大家共建的世界里加一场点球对决。射手和守门员各选一边。即使日后调整进球规则，两个人的屏幕也应该显示同一个判定。把规则写在裁判那里，再把判定发给双方。

先单独检查每个端点，再把三方连成一局，就能看到两名球员各自收到了什么。检查过的程序可以导出为可移植的指令图，这就是 Koto 的中间表示（IR）。试踢用的指令图还能直接生成采用 `code.hybscloud.com` 运行时的 Go 服务端裁判代码和浏览器端的射手代码。[试踢点球](#两个人踢一次点球) · [让编程智能体使用 Koto](#让编程智能体使用-koto)

## 安装

使用 Go 1.27 或更高版本。把 Go 安装可执行文件的目录加入 `PATH`（由 `GOBIN` 指定，默认为 `$(go env GOPATH)/bin`）。使用已发布的版本时，先安装命令行工具，再打开随工具提供的指南。

```sh
go install code.hybscloud.com/koto/cmd/koto@latest
koto guide
```

指南会告诉你应当用 elan 安装哪个 Lean 工具链。如果手头有 Koto 源码，也可以在仓库根目录安装指定的工具链、命令行工具和用于验证整个发行包的 `koto-validate`。[安装 elan](https://lean-lang.org/install/)

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
```

反复修改端点时，可以在当前终端执行 `export LAKE_ARTIFACT_CACHE=true`，让 Lake 复用已编译的证明库。每改一稿，Lean 都会检查这一稿的证书。

要让 Go 服务端接入网络，请在服务端的 Go 模块中加入 `code.hybscloud.com/urex`。它需要启用 io_uring 的 Linux 6.18 或更高版本。标准 Go 即可，也可以选用 Atomix Go。[安装宿主运行时](AGENTS.md#install-the-host-runtime) · [Go I/O 软件包](https://code.hybscloud.com/)

## 两个人踢一次点球

守门员扑向射门的另一侧，就算进球。裁判只比较一次两人的方向，把得到的 `goal` 分别发给两名球员。[裁判源码](examples/penalty-kick/referee.koto)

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

从裁判的角度读第一行。`?Bool` 表示接收一个布尔值，`!Bool` 表示发送一个布尔值，`end` 表示可以关闭会话。在 Koto 仓库根目录运行下面的命令，把[示例](examples/penalty-kick/round.json)中的三方连成一局。

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

射手向左踢，守门员向右扑。`messages` 数组按顺序记录了这四条消息。

| 消息方向 | 值 | 场上含义 |
| --- | --- | --- |
| striker → referee | `true` | 向左射门 |
| keeper → referee | `false` | 向右扑救 |
| referee → striker | `true` | 进球 |
| referee → keeper | `true` | 进球 |

两名球员都能发送 `Bool`。本轮用 `["striker", null, "striker", null]` 指定裁判先接收射手的选择，也先给射手回信。每名球员各发一次、收一次，两个空位就都只能是守门员。把第一项改为 `null`，Koto 就会列出两名可能的发送者。[试试有歧义的回合](examples/penalty-kick/README.md) · [通信对象的推导依据](realization/linking.md#which-peers-follow-from-the-declarations)

会话约定了判定值的类型。要知道这一球判得对不对，还得看两人选了什么方向。计分测试跑遍射门和扑救的四种组合，每次都核对两条回复和三个角色的返回值。[计分测试](examples/penalty-kick/round_test.go)

## 让编程智能体使用 Koto

> 我往左踢。如果守门员往左扑，我们都应该看到球被扑出。如果往右扑，我们都应该看到进球。先让我看到这两次的结果，再生成 Go 服务端的裁判和浏览器里的球员程序。

`koto doctor` 检查工具是否就绪，`koto guide` 输出随编译器附带的项目指南，里面有裁判、球员和一局比赛的配置。在新的空目录里，可以把指南保存下来供智能体读取。[随编译器提供的指南](AGENTS.md)

```sh
koto doctor
koto guide > AGENTS.md
```

已有项目可以保留自己的说明，让智能体同时读取 `koto guide` 的输出。

### 先检查一个角色

先只保存指南里的 `referee.koto`。即使两名球员的程序都还没写，智能体也能通过标准输入把这份草稿交给检查器。[机器可读的检查结果](tooling.md#machine-readable-results)

```sh
koto check -timeout 30m -json - < referee.koto
```

报告里的 `result_type` 为 `Bool`，`residual.HasSession` 为 `false`。这说明裁判返回判定时已经关闭了会话。`required_bindings` 列出服务端需要提供的三个操作，即 `recv.bool`、`send.bool` 和 `close`。

### 分别试踢进球和扑救

把指南里的球员程序保存为 `left.koto`。导出裁判和射手的指令图，再复制一份球员程序，改成向右扑的守门员。请将每个 `.kir` 文件和对应的 `.proof.lean` 文件保存在一起。

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

原样保存指南里的 `round.json`。它把这两张指令图和守门员的 `right.koto` 连成一局。再复制一份配置，只改守门员的扑救方向，试一次成功的扑救。

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

两份报告的 `messages` 数组中，最后两条分别是两名球员收到的判定。

| 比赛配置 | 射手收到 | 守门员收到 |
| --- | --- | --- |
| `round.json`（进球） | `true` | `true` |
| `save.json`（扑出） | `false` | `false` |

试着把裁判里的规则改成 `let goal = true;`。会话检查仍然通过。重新导出裁判并试踢这两局，`save.json` 里的两名球员现在也都收到进球判定。恢复 `shotLeft != diveLeft`，再次导出裁判并重试扑救。

### 生成服务端和客户端代码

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

接下来的示例都在 Koto 仓库根目录运行。先用 WebAssembly 试试在点球进行到一半时换掉射手。[工具指南](tooling.md)

## 在一轮游戏中切换球员程序

假设创作者给射手加了一个练习模式。它照常射门、接收裁判的判定，最后总是返回 `true`。如果一球已经踢出，什么时候可以切换到练习模式，又能兑现原程序应当返回的结果？`koto relocate` 会逐一检查旧程序的每个指令位置。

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

## 连续踢点球

如果双方都记得上一球，接下来会怎么踢？[守门员](examples/penalty-kick/series/keeper.koto)丢球后换一边扑，[射手](examples/penalty-kick/series/striker.koto)被扑出后换一边踢。谁都不用数踢了几次。

```sh
koto link -repeat examples/penalty-kick/series/series.json
```

看报告里的 `period`。进球、扑出、进球、扑出，四球之后，三方都回到了各自的起始指令。[这组点球](realization/roles.md)就可以从头再来。在 [Beacon](examples/beacon/README.md) 里，裁判记住的是获奖者。获奖者再次申请领奖时，拿到的还是首次发奖的凭据。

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

对于有界队列，`koto link -fifo` 可以算出让有限的房间协议执行完毕所需的最小统一容量。如果各队列的容量可以不同，`-placements` 会列出所有可行且不能再缩减的分配方案。[队列容量分配](realization/linking.md#buffered-delivery)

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

使用真实网络的 TCP 帧发送示例也采用这种绑定方式。Go 方法通过 `urex` 发送一帧、关闭输出，并归还发送回执。[TCP 帧发送示例](examples/framed/README.md)

### 检查执行轨迹

内存宿主可以立即完成每个操作。在套接字上，一次接收可能要轮询好几次。回显示例提供了 `.koto` 源码、可移植的 `.kir` 指令图，以及宿主每次应答的记录。检查指令图并重放这些应答，就能看到端点究竟回送了哪个值。[回显源码](examples/branching/echo.koto) · [可移植 IR](examples/branching/echo.kir) · [事件记录](examples/branching/trace.json)

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

第一次接收报告 `wouldBlock`，其中的 `true` 只是占位值。下一次接收成功，得到的是 `false`，因此端点发回并返回 `false`。在对应请求收到最终完成通知前，缓冲区仍被借用。JSON 报告中的 `source_done` 表示端点是否已执行完毕，`requests_drained` 表示尚在处理的 I/O 请求是否已全部结束。

复制轨迹文件，把最后一条完成通知中的 `"more": false` 改成 `"more": true`。由于请求仍借用缓冲区，Koto 会拒绝 `release payload`。在真实连接上，`urex` 接受一帧数据时就会给发送方一张回执。即使对端已经读到最后一个字节，`Receipt.Return` 仍可能返回 `ErrWouldBlock`。只有发送结束、运行时已释放缓冲区，这次调用才会成功。[轨迹格式与借用检查](realization/execution.md) · [发送带帧 TCP 消息的示例](examples/framed/README.md)

## 阅读语言规范

对于有限端点，Lean 检查源码和编译所得的指令图在相同应答下是否给出相同的后续操作、返回相同的值。实际 I/O 事件由宿主提供，仍被借用的资源也由宿主标明。[语言概览](KOTO.md) · [核心演算](kernel.md) · [记号](notation.md) · [证明与假设](correspondence.md)

在通过检查的位置，宿主可以让端点切换到新版程序，已经发出的 I/O 仍由原来的所有者负责。如果各条执行通道的事件顺序已知，Koto 还能推导出每条通道至少要推进到哪一步，才能释放共享缓冲区。[交接与 I/O 所有权](realization/execution.md#worker-retries-at-a-surviving-custodian) · [释放顺序](realization/retirement.md) · [回执检查](realization/causality.md)

对于会终止的工具函数，Koto 也可以生成对宿主函数的直接调用。[可移植目标](realization/endpoint-ir.md) · [辅助函数示例](examples/pure.md#native-calls)

在源码根目录运行 `koto-validate`，即可重跑独立验证。架构与元理论文档介绍更完整的语言设计，以及各项性质所需的证明。轮询次数上界取决于宿主的重试预算，能否满足实际截止时间则需要单独验证。[验证说明](validation.md) · [轮询上界](realization/progress.md) · [架构](architecture.md) · [证明义务](metatheory/properties.md) · [仓库索引](INDEX.md)

## 许可证

[MIT 许可证](LICENSE)。© 2026 Robin He 和 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
