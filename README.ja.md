# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-5B5B8A.svg)](lean-toolchain)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | **日本語** | [Français](README.fr.md)

Koto は、ユーザーが作る仮想世界やマルチプレイヤーゲームのためのシステム言語です。コーディングエージェントは、参加者ごとに、やり取りするメッセージと管理するリソースを記述します。Koto は全員でラウンドを最後まで進められるかを検査し、各参加者のプログラムをそれぞれの実行環境向けにコンパイルします。

Koto は、サーバー側の実行基盤として `code.hybscloud.com` のランタイムスタックを使うように設計されています。サーバー向けには Go、ゲームクライアント向けには C# のソースコードまたは C++17 のヘッダー、ブラウザー向けには TypeScript または WebAssembly を生成します。

## 2 人で行う PK

審判は、キッカーが蹴る方向とキーパーが飛ぶ方向の両方が決まるのを待ちます。方向が異なればゴールと判定し、判定結果を両者に伝えます。[審判のプログラム](examples/penalty-kick/referee.koto)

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

セッション宣言は左から読みます。`?Bool` で選んだ方向を一つ受け取り、`!Bool` で判定を一人に送ります。ラウンドの定義で審判の通信相手を指定すると、Koto は両選手の通信相手を推論し、4 件のメッセージのやり取りを検査します。[ラウンドの定義](examples/penalty-kick/round.json)

```sh
koto link examples/penalty-kick/round.json
```

この例ではキッカーが左（`true`）に蹴り、キーパーが右（`false`）に飛ぶので、両者に `true` が届きます。キーパーも左に飛ぶように変えると、シュートを止められます。[両方の結果を試す](examples/penalty-kick/README.md)

## インストール

Go 1.27 以降と elan を用意します。Go の実行ファイルのインストール先（`GOBIN`、既定では `$(go env GOPATH)/bin`）に `PATH` を通してください。リポジトリのルートで、プロジェクトが指定する Lean ツールチェーンと Koto の 2 つのコマンドをインストールします。[elan のインストール](https://lean-lang.org/install/)

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto guide
koto doctor
```

公開モジュールからツールをインストールする場合は、Go に最新版を選ばせることもできます。サンプルと検証ツールは、対応するソースツリーのルートから実行してください。

```sh
go install code.hybscloud.com/koto/cmd/koto@latest code.hybscloud.com/koto/cmd/koto-validate@latest
```

`koto guide` に従い、Go サーバーのモジュールに `code.hybscloud.com/urex` を追加してください。TCP フレームの送信例では、ネットワーク I/O にこのランタイムを使います。次の例はメモリ内で動くので、ソケットを開かずにプロトコルを試せます。[TCP フレーム送信](examples/framed/README.md) · [ランタイムパッケージ一覧](https://code.hybscloud.com/) · [ツールガイド](tooling.md)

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

Go バックエンド向けの `koto compile` は、各操作をホストの具体的なメソッドに結び付けます。この例の[バインディングファイル](examples/compiler/host.json)は、4 つの操作を[メモリ内で動くホスト](examples/compiler/exchange/host.go)のメソッドに対応付けます。プログラムをコンパイルし、生成された Go ファイルを同じソースとホストに照らして検証してから、サンプルを実行します。

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

Go のサンプルが確認する結果は `true [1 2 3 4]` です。`true` は戻り値で、4 つの数字は送信、受信、セッションの終了、バッファの解放を実行順に記録したものです。`compile` は Lean の証明書と入力を記録した JSON ファイルも出力します。[実行可能な Go の例](examples/compiler/exchange/exchange_test.go) · [コンパイラとホストの契約](compiler.md)

ブラウザーでキッカーの役を動かすには、そのプログラムを WebAssembly にコンパイルします。クライアントはシュートの方向を送り、審判の判定を生成されたプログラムに渡します。[クライアント別のコンパイル例](examples/penalty-kick/README.md#compile-the-striker-for-a-client)

```sh
koto target -o /tmp/striker.wasm examples/penalty-kick/left.koto
```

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

`koto target` には、命令のアドレスを指定した検査済みのグラフも渡せます。また、実行が必ず終了する補助関数は、ホストの関数を直接呼び出すコードに変換できます。[出力先と実行方式](realization/endpoint-ir.md) · [補助関数の例](examples/pure.md#native-calls)

残りの操作、戻り値、リソースに関する責務が保たれることを確認できた位置では、改訂後のプログラムでエンドポイントの実行を再開できます。処理中の I/O は引き続きホストが管理します。各実行レーンのイベント列が決まっていれば、共有バッファの解放前に各レーンの処理がどこまで進む必要があるかも導出できます。[実行中のプログラムの置き換え](realization/endpoint-ir.md#resume-in-another-layout) · [解放順序](realization/retirement.md) · [受領証の検査](realization/causality.md)

[アーキテクチャの説明](architecture.md)では、システム全体の契約とその[証明義務](metatheory/properties.md)を扱います。ポーリング回数の上限はホストに許された再試行回数に依存します。実時間の期限や実行コストには、それぞれ別の根拠が必要です。ソースのルートで `koto-validate` を実行すると、一連の受け入れ検査を再現できます。[ポーリング回数の上限](realization/progress.md) · [手書きの Go とのコスト比較](examples/compiler/README.md#reproduce-cost-checks) · [検証手順](validation.md) · [リポジトリ索引](INDEX.md)

## ライセンス

[MIT ライセンス](LICENSE)。© 2026 Robin He, [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
