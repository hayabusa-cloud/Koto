# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-5B5B8A.svg)](lean-toolchain)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | **简体中文** | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

在用户创作内容的平台上，一位创作者请 AI 编程智能体给多人世界加上点球玩法。守门员扑错方向就算进球，这条规则一行就写得下。要让两名玩家在线踢这粒点球，两个客户端还得各自把选好的方向发给裁判，并收到同一个判定。

Koto 是一门系统编程语言，可以从每个参与者的角度分别编写多人游戏规则。每个参与者的程序称为“端点”，它声明自己按什么顺序收发哪些消息，以及拥有哪些资源。智能体可以只改裁判的程序并单独检查。连接三个角色后，创作者在选择传输方式之前就能查看整轮交互。Koto 会推导每条消息从谁发给谁，遇到无法唯一确定的通信对象时会列出候选者。

Koto 把每个端点编译成经过检查的中间表示（IR）。Go 服务端可以把生成的端点绑定到 Koto 原生使用的 `code.hybscloud.com` I/O 运行时。同一份 IR 既能为游戏客户端生成 C# 源码或 C++17 头文件，也能为浏览器生成 TypeScript 或 WebAssembly。

## 两个人踢一次点球

射手往哪边踢，守门员往哪边扑？裁判收到两个方向后，只算一次 `goal`，再把同一个判定发给两名球员。[裁判源码](examples/penalty-kick/referee.koto)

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

第一行就是裁判的本地契约。每个 `?Bool` 表示接收一个布尔值，每个 `!Bool` 表示发送一个布尔值。在源码根目录先单独检查裁判，再将它与射手和守门员连接起来。[安装](#安装) · [本轮配置](examples/penalty-kick/round.json)

```sh
koto check examples/penalty-kick/referee.koto
koto link examples/penalty-kick/round.json
```

射手向左踢、守门员向右扑时，链接器给出四条消息。

| 消息方向 | 值 | 场上含义 |
| --- | --- | --- |
| striker → referee | `true` | 向左射门 |
| keeper → referee | `false` | 向右扑救 |
| referee → striker | `true` | 进球 |
| referee → keeper | `true` | 进球 |

本轮为裁判指定的通信对象是 `["striker", null, "striker", null]`。裁判先接收射手的选择，也先把判定发给射手。如果把第一项也留空，两名球员都可能是第一个发送方，Koto 会列出两人的名字。[试试扑救成功和通信对象不明确的情况](examples/penalty-kick/README.md)

表格展示了这一轮的一种合法过程。为了填补空位，Koto 把每次发送与另一名参与者的一次同类型接收配对，每个收发操作都只用一次。Lean 会验证，只要配对符合已指定的两处连接，两个空位就一定都是守门员。[Koto 如何推导通信对象](realization/linking.md#which-peers-follow-from-the-declarations)

如果把裁判的进球逻辑写成 `let goal = true;`，程序也能通过会话检查，发出的四条消息也和表中完全一样。让守门员改扑左边，问题就显出来了。球被扑出，两条回复和三个程序的返回值都应该是 `false`。运行计分测试，可以检验射门和扑救方向的全部四种组合。[计分测试](examples/penalty-kick/round_test.go)

```sh
GOWORK=off go test -count=1 -v ./examples/penalty-kick
```

## 安装

准备好 Go 1.27 或更高版本和 elan。把 `go install` 安装可执行文件的目录加入 `PATH`（由 `GOBIN` 指定，默认为 `$(go env GOPATH)/bin`）。从 Koto 源码安装时，在仓库根目录安装指定的 Lean 工具链和两个命令行工具。[安装 elan](https://lean-lang.org/install/)

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
```

也可以从已发布的模块安装。运行下面两条命令，再按随工具提供的指南安装 Lean，即可得到与所装 Koto 匹配的工具链。

```sh
go install code.hybscloud.com/koto/cmd/koto@latest code.hybscloud.com/koto/cmd/koto-validate@latest
koto guide
```

### 用一个文件构建裁判程序

新建一个空目录，把上面的裁判程序保存为 `referee.koto`。Koto 命令行工具自带证明源码，可以直接在这个目录里验证并构建裁判程序。

```sh
koto doctor
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -check -o referee.kir referee.koto
koto target -o referee.go referee.kir
go build referee.go
```

`ir -check` 会根据源码验证可移植指令图 `referee.kir` 及其证明文件 `referee.kir.proof.lean`。如果修改了进球规则，再检查旧的指令图就会失败。生成的 Go 包告诉宿主下一步要执行什么操作，由宿主提供应答。[可移植 IR 与宿主调用](realization/endpoint-ir.md)

要在这个目录里踢完一轮点球，按 `koto guide` 的示例加上两名球员的程序和 `round.json`。运行 `koto link round.json` 就能看到各方收发的消息和返回的结果。[连接点球的三个角色](AGENTS.md#link-a-round)

Go 服务端需要用 TCP 连接玩家时，指南里也有把 `code.hybscloud.com/urex` 加入服务端模块的步骤。后续示例和 `koto-validate` 都在对应版本的 Koto 源码目录里运行。[TCP 帧发送示例](examples/framed/README.md) · [运行时软件包](https://code.hybscloud.com/) · [工具指南](tooling.md)

## 检查程序

假设一个端点要发送 `true`，等对方确认后再释放缓冲区。下面是完整的[示例程序](examples/compiler/exchange.koto)。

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

## 编译并运行程序

在 Go 服务端，`koto compile` 为每个操作绑定一个具体的宿主方法。示例的[绑定文件](examples/compiler/host.json)将四个操作映射到[内存宿主](examples/compiler/exchange/host.go)的方法。先编译程序，用同一份源码和宿主验证生成的 Go 文件，再运行示例。

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

Go 示例检查的结果是 `true [1 2 3 4]`。`true` 是返回值，四个数字依次记录发送、接收、关闭会话和释放缓冲区。`compile` 还会写出 Lean 证书，并用 JSON 记录编译输入。[可运行的 Go 示例](examples/compiler/exchange/exchange_test.go) · [编译器与宿主的约定](compiler.md)

如果射手在浏览器中运行，可以把射手的程序编译成 WebAssembly 模块。客户端发送射门方向，再把裁判的答复交给生成的端点程序。[为不同客户端编译射手程序](examples/penalty-kick/README.md#compile-the-striker-for-a-client)

```sh
koto target -o /tmp/striker.wasm examples/penalty-kick/left.koto
```

## 检查执行轨迹

前面的内存宿主会立即完成每个操作。[回显示例](examples/branching/echo.koto)演示了接收需要等待时会发生什么。`.koto` 是源文件，[`.kir` 文件](examples/branching/echo.kir)则保存可移植的控制流图，Koto 可以单独检查它。用这张图重放[宿主记录的事件](examples/branching/trace.json)。

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

第一次接收报告 `wouldBlock`，其中的 `true` 只是占位值。下一次接收成功，得到的是 `false`，因此端点发回并返回 `false`。在对应请求收到最终完成通知前，缓冲区仍被借用。JSON 报告中的 `source_done` 表示端点是否已执行完毕，`requests_drained` 表示尚在处理的 I/O 请求是否已全部结束。

复制轨迹文件，把最后一条完成通知中的 `"more": false` 改成 `"more": true`，再重放一次。由于请求仍借用缓冲区，Koto 会拒绝 `release payload`。在实际的 `urex` 套接字上也能看到这种区别。即便对端已收到最后一个字节，发送方仍可能需要保留缓冲区。[轨迹格式与借用检查](realization/execution.md) · [发送带帧 TCP 消息的示例](examples/framed/README.md)

## 连接多人游戏大厅

八名玩家投票决定是否开始。六个投票节点逐层汇总，每次合并两票。[裁判](examples/lobby/referee/role.koto)把最终决定沿原路传回。`koto link` 根据[房间配置](examples/lobby/inferred.json)推断未指定的通信对端。运行一个房间，将实际消息和返回值与预测结果比较。

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

一名玩家投了 `false`，因此所有参与者都返回 `false`。六个投票节点各将运行中的端点交给另一个 Go 工作协程。同一房间也能在有界 `sess` 队列上运行。`kont` 和 `takt` 处理挂起的操作，`cove` 和 `tempo` 检查会话与选票的状态。[传输方式与协程交接](examples/lobby/README.md)

对于有界队列，`koto link -fifo` 可以算出让有限的房间协议执行完毕所需的最小统一容量。如果各队列的容量可以不同，`-placements` 会列出所有可行且不能再缩减的分配方案。[队列容量分配](realization/linking.md#buffered-delivery)

## 在一轮游戏中切换球员程序

把运行中的端点交给另一个工作协程时，它仍然执行同一段程序。如果交接时还要换代码，就得看球员接下来该做什么。假设练习版射手总是向调用方返回 `true`。两个版本发送相同的射门方向，也接收相同的判定。已经上场的客户端要在什么位置切换，才能兑现原先的返回值？可以让 Koto 算出这些位置。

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

裁判先回复射手，再回复守门员。如果守门员已经收到进球判定，而射手仍在等待接收，这条判定就一定已经进入射手的队列。此时 Koto 可以允许射手在地址 1 切换，再由新程序接收这条判定。[运行判定已入队的切换示例](examples/penalty-kick/README.md#switch-with-a-queued-verdict)

## 阅读语言规范

编译器支持有限的操作序列和根据接收值选择的分支。Lean 检查在收到相同应答时，编码后的源码与编译得到的状态机是否执行相同的操作并返回相同的值。实际 I/O 事件以及被借用资源的身份由宿主提供。[语言概览](KOTO.md) · [核心演算](kernel.md) · [记号](notation.md) · [证明与假设](correspondence.md)

`koto target` 也接受已指定指令地址并通过检查的控制流图。对于能够终止的辅助函数，它可以生成直接调用宿主函数的代码。[目标格式](realization/endpoint-ir.md) · [辅助函数示例](examples/pure.md#native-calls)

在检查通过的位置，端点可以切换到能保留后续操作、返回值和资源义务的新版程序。已发出的 I/O 仍由原宿主管理。如果每条执行通道的事件序列已知，Koto 还能推导出各通道至少要执行到哪一步，才能释放共享缓冲区。[运行时替换](realization/endpoint-ir.md#resume-in-another-layout) · [释放顺序](realization/retirement.md) · [回执检查](realization/causality.md)

[架构说明](architecture.md)介绍更广泛的系统契约及其[证明义务](metatheory/properties.md)。轮询次数的上界取决于宿主的重试预算。实际耗时能否满足截止时间，以及运行开销有多大，都需要单独验证。在源码根目录运行 `koto-validate` 可重跑整套独立验收检查。[轮询上界](realization/progress.md) · [与手写 Go 代码的开销比较](examples/compiler/README.md#reproduce-cost-checks) · [验收说明](validation.md) · [仓库索引](INDEX.md)

## 许可证

[MIT 许可证](LICENSE)。© 2026 Robin He，[Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
