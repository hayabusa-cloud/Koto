# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-5B5B8A.svg)](lean-toolchain)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | **简体中文** | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Koto 是一种系统编程语言，面向开发多人游戏和共享虚拟世界的编程智能体。智能体可以只关注一个参与者收发的消息和持有的资源，编写并检查它的程序。随后，Koto 可以连接各个参与者，并将每个端点编译成 Go 代码，交给采用 `code.hybscloud.com` I/O 栈的宿主运行。

## 两个人踢一次点球

射手选择射门方向，守门员选择扑救方向。[裁判](examples/penalty-kick/referee.koto)收到双方的选择后，如果方向不同，就判定进球。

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

在会话声明中，`?Bool` 表示接收一个布尔值，`!Bool` 表示发送一个布尔值。[这一球](examples/penalty-kick/round.json)中，射手踢向左边（`true`），守门员扑向右边（`false`），所以裁判向双方都发送 `true`。

```sh
koto link examples/penalty-kick/round.json
```

安装后可以试着[改变守门员的扑救方向](examples/penalty-kick/README.md)，看看扑出这一球时的结果。

## 安装

先安装 Go 1.27 或更高版本以及 [elan](https://lean-lang.org/install/)。在仓库根目录按 [lean-toolchain](lean-toolchain) 安装指定的 Lean 版本，再构建两个命令行工具。要运行 `koto doctor`，请将 Go 安装可执行文件的目录加入 `PATH`。这个目录由 `GOBIN` 指定，默认为 `$(go env GOPATH)/bin`。

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto guide
koto doctor
```

要安装已发布的版本，请将 `version` 设为相应的标签。运行验证工具和多人示例时，请使用同一标签的完整源码包。

```sh
go install "code.hybscloud.com/koto/cmd/koto@$version" "code.hybscloud.com/koto/cmd/koto-validate@$version"
```

编译示例中的宿主在内存中运行，只用到 Go 标准库。应用需要网络 I/O 时，将宿主用到的包添加到自己的 Go 模块即可。例如，`go get code.hybscloud.com/iox` 提供非阻塞 I/O 的结果类型和判定函数。生成的 Go 代码只依赖所选宿主使用的包。[运行时包目录](https://code.hybscloud.com/) · [工具指南](tooling.md)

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

要运行检查通过的程序，需要为每个操作提供 Go 实现。示例的[绑定文件](examples/compiler/host.json)将四个操作映射到[内存宿主](examples/compiler/exchange/host.go)的方法。先编译程序，用同一份源码和宿主验证生成的 Go 文件，再运行示例。

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

Go 示例检查的结果是 `true [1 2 3 4]`。`true` 是返回值，四个数字依次记录发送、接收、关闭会话和释放缓冲区。`compile` 还会写出 Lean 证书，并用 JSON 记录编译输入。[可运行的 Go 示例](examples/compiler/exchange/exchange_test.go) · [编译器与宿主的约定](compiler.md)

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

## 阅读语言规范

编译器支持有限的操作序列和根据接收值选择的分支。Lean 检查在收到相同应答时，编码后的源码与编译得到的状态机是否执行相同的操作并返回相同的值。实际 I/O 事件以及被借用资源的身份由宿主提供。[语言概览](KOTO.md) · [核心演算](kernel.md) · [记号](notation.md) · [证明与假设](correspondence.md)

`koto target` 可以把通过检查的程序映像转换为 Go、C++17、C#、TypeScript 或 WebAssembly，由宿主的事件循环驱动。它也能把会终止的辅助函数编译为对宿主回调的直接调用。[可移植目标](realization/endpoint-ir.md) · [辅助函数示例](examples/pure.md#native-calls)

在检查通过的位置，端点可以切换到能保留后续操作、返回值和资源义务的新版程序。已发出的 I/O 仍由原宿主管理。如果每条执行通道的事件序列已知，Koto 还能推导出各通道至少要执行到哪一步，才能释放共享缓冲区。[运行时替换](realization/endpoint-ir.md#resume-in-another-layout) · [释放顺序](realization/retirement.md) · [回执检查](realization/causality.md)

[架构说明](architecture.md)介绍更广泛的系统契约及其[证明义务](metatheory/properties.md)。轮询次数的上界取决于宿主的重试预算。实际耗时能否满足截止时间，以及运行开销有多大，都需要单独验证。在源码根目录运行 `koto-validate` 可重跑整套独立验收检查。[轮询上界](realization/progress.md) · [与手写 Go 代码的开销比较](examples/compiler/README.md#reproduce-cost-checks) · [验收说明](validation.md) · [仓库索引](INDEX.md)

## 许可证

[MIT 许可证](LICENSE)。© 2026 Robin He，[Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
