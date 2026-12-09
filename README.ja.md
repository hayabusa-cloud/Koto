# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-5B5B8A.svg)](lean-toolchain)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | **日本語** | [Français](README.fr.md)

Koto は、マルチプレイヤーゲームや共有世界を開発するコーディングエージェントのためのシステム言語です。エージェントは、ある参加者がやり取りするメッセージと所有するリソースに着目して、その参加者のプログラムを記述し、検査できます。Koto は参加者同士を接続し、各エンドポイントを Go にコンパイルできます。生成したコードは、`code.hybscloud.com` の I/O スタックを使うホストで実行できます。

## 2 人で行う PK

キッカーは蹴る方向を、キーパーは飛ぶ方向を選びます。[審判](examples/penalty-kick/referee.koto)は両方の選択を受け取り、方向が違えばゴールと判定します。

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

セッション宣言の `?Bool` は真偽値の受信、`!Bool` は送信を表します。[この例](examples/penalty-kick/round.json)では、キッカーが左（`true`）に蹴り、キーパーが右（`false`）に飛ぶので、審判は両者に `true` を送ります。

```sh
koto link examples/penalty-kick/round.json
```

インストールしたら、[キーパーが飛ぶ方向を変えて](examples/penalty-kick/README.md)、シュートを止めたときの結果も確かめてみてください。

## インストール

Go 1.27 以降と [elan](https://lean-lang.org/install/) を用意します。リポジトリのルートで、[lean-toolchain](lean-toolchain) が指定するバージョンの Lean をインストールし、2 つのコマンドをビルドします。`koto doctor` を実行できるよう、Go の実行ファイルのインストール先（`GOBIN`、既定では `$(go env GOPATH)/bin`）に `PATH` を通してください。

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto guide
koto doctor
```

公開されたバージョンをインストールする場合は、`version` にタグ名を設定します。検証ツールやマルチプレイヤーのサンプルを実行するには、同じタグのソースアーカイブ一式を使ってください。

```sh
go install "code.hybscloud.com/koto/cmd/koto@$version" "code.hybscloud.com/koto/cmd/koto-validate@$version"
```

コンパイルの例で使うホストは Go の標準ライブラリだけを使い、メモリ内で動作します。ネットワーク I/O を扱う場合は、ホストが使うパッケージをアプリケーションの Go モジュールに追加します。たとえば `go get code.hybscloud.com/iox` で、ノンブロッキング I/O の結果を判定するパッケージを追加できます。生成された Go コードに Koto のランタイムは不要です。[ランタイムパッケージ一覧](https://code.hybscloud.com/) · [ツールガイド](tooling.md)

## プログラムを検査する

ワーカーが `true` を送り、相手からの確認応答を待ってバッファを解放する例を見てみましょう。[プログラムの全体](examples/compiler/exchange.koto)は次のとおりです。

```text
resource buffer payload;
session !Bool.?Unit.end;
send true;
recv Unit;
close;
release payload;
return true;
```

`!Bool.?Unit.end` は左から順に読みます。`!Bool` で真偽値を送り、`?Unit` でデータを伴わない確認応答を受け取ると、`end` でセッションを閉じられます。`close` の後も `payload` はワーカーの所有下にあるため、値を返す前にバッファを解放します。

ホストを選ぶ前に、先ほどのプログラムを検査できます。Koto は検査した操作の数と、値を返す時点でエンドポイントが何を所有しているかを表示します。

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions; 0 residual resources; session present: false
```

セッション宣言の働きは、ファイルをコピーして `send true;` を `send ();` に変えると確かめられます。コピーに対して `koto check` を実行すると、変更した行に `expected send Bool` と表示されます。`()` は `Unit` 型の値です。

## コンパイルして実行する

検査したプログラムを実行するには、それぞれの操作に Go の実装を与えます。この例の[バインディングファイル](examples/compiler/host.json)は、4 つの操作を[メモリ内で動くホスト](examples/compiler/exchange/host.go)のメソッドに対応付けます。プログラムをコンパイルし、生成された Go ファイルを同じソースとホストに照らして検証してから、サンプルを実行します。

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

Go のサンプルが確認する結果は `true [1 2 3 4]` です。`true` は戻り値で、4 つの数字は送信、受信、セッションの終了、バッファの解放を実行順に記録したものです。`compile` は Lean の証明書と入力を記録した JSON ファイルも出力します。[実行可能な Go の例](examples/compiler/exchange/exchange_test.go) · [コンパイラとホストの契約](compiler.md)

## 実行トレースを検査する

ここまでの例では、メモリ内のホストが各操作をすぐに完了させます。[エコーの例](examples/branching/echo.koto)では、受信を待つ場合の動作を確認できます。`.koto` ファイルはそのソースです。[`.kir` ファイル](examples/branching/echo.kir)は移植可能な制御フローグラフで、Koto はこのファイルだけでも検査できます。このグラフ上で[ホストのイベント記録](examples/branching/trace.json)を再生します。

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

最初の受信は `wouldBlock` で、仮の値として `true` が入っています。次の受信で `false` が確定するため、エンドポイントは `false` を送り返し、戻り値も `false` になります。対応する要求の最終完了通知が届くまで、バッファは貸し出されたままです。JSON レポートの `source_done` はエンドポイントの終了を、`requests_drained` はすべての I/O 要求の完了を表します。

トレースをコピーし、最後の完了通知にある `"more": false` を `"more": true` に変えて再生してみてください。要求がまだバッファを使用中なので、Koto は `release payload` を拒否します。`urex` を使う実際のソケットでも、相手が最後の 1 バイトを受け取った後に、送信側がまだバッファを保持しなければならない場合があります。[トレースの形式と貸し出しの検査](realization/execution.md) · [TCP フレームを送る例](examples/framed/README.md)

## マルチプレイヤーロビーをつなぐ

8 人のプレイヤーがゲームを開始するか投票します。6 つの集計役が 2 票ずつまとめ、最後に[審判](examples/lobby/referee/role.koto)が集計用の木を逆にたどって結果を伝えます。`koto link` は[ルームの定義](examples/lobby/inferred.json)で省略された通信相手を推論します。1 ルームを実行し、実際のメッセージと戻り値を予測と照合します。

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

プレイヤーの 1 人が `false` に投票したので、全員が `false` を返します。6 つの集計役はそれぞれ、実行中のエンドポイントを別の Go ワーカーに引き継ぎます。同じルームを容量制限付きの `sess` キューでも実行できます。その場合、`kont` と `takt` が中断中の処理を扱い、`cove` と `tempo` がセッションと投票用バッファの状態を検査します。[通信方式とワーカーの引き継ぎ](examples/lobby/README.md)

有界キューを使う場合、`koto link -fifo` で有限のルームプロトコルを最後まで実行できる最小の共通容量が求まります。キューごとに容量を変えられる場合は、`-placements` で極小な容量の割り当てを列挙できます。[キュー容量の割り当て](realization/linking.md#buffered-delivery)

## 仕様を読む

コンパイラは有限個の操作からなる列と、受信値に応じた分岐を検査します。Lean は、同じ応答を与えたとき、形式化したソースと生成した状態機械で操作と戻り値が一致することを検査します。実際の I/O イベントを報告し、貸し出し中のリソースを特定するのはホストです。[言語の概要](KOTO.md) · [核となる計算体系](kernel.md) · [記法](notation.md) · [証明と前提](correspondence.md)

`koto target` は検査済みのイメージから Go、C++17、C#、TypeScript、WebAssembly のコードを生成し、ホストのイベントループから実行できるようにします。停止する補助関数を、ホストのコールバックへの直接呼び出しにコンパイルすることもできます。[出力先と実行方式](realization/endpoint-ir.md) · [補助関数の例](examples/pure.md#native-calls)

残りの操作、戻り値、リソースに関する責務が保たれることを確認できた位置では、改訂後のプログラムでエンドポイントの実行を再開できます。処理中の I/O は引き続きホストが管理します。各実行レーンのイベント列が決まっていれば、共有バッファの解放前に各レーンの処理がどこまで進む必要があるかも導出できます。[実行中のプログラムの置き換え](realization/endpoint-ir.md#resume-in-another-layout) · [解放順序](realization/retirement.md) · [受領証の検査](realization/causality.md)

[アーキテクチャの説明](architecture.md)では、システム全体の契約とその[証明義務](metatheory/properties.md)を扱います。ポーリング回数の上限はホストに許された再試行回数に依存します。実時間の期限や実行コストには、それぞれ別の根拠が必要です。ソースのルートで `koto-validate` を実行すると、一連の受け入れ検査を再現できます。[ポーリング回数の上限](realization/progress.md) · [手書きの Go とのコスト比較](examples/compiler/README.md#reproduce-cost-checks) · [検証手順](validation.md) · [リポジトリ索引](INDEX.md)

## ライセンス

[MIT ライセンス](LICENSE)。© 2026 Robin He, [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
