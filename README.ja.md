# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-5B5B8A.svg)](lean-toolchain)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | **日本語** | [Français](README.fr.md)

ユーザーがゲームを作れるプラットフォームで、あるクリエイターが「みんなで遊んでいるワールドに PK を加えたい」と AI コーディングエージェントに頼んだとします。キーパーがシュートと逆の方向に飛べばゴールです。このルールは 1 行で書けます。オンラインで遊ぶには、2 人の選手がそれぞれのクライアントから選んだ方向を審判に送り、どちらも同じ判定を受け取る必要があります。

Koto は、マルチプレイヤーのルールを参加者ごとに記述するためのシステムプログラミング言語です。各参加者のプログラムを「エンドポイント」と呼びます。そこには、どのメッセージをどの順でやり取りし、どのリソースを所有するかを記述します。エージェントは審判だけを変更し、単独で検査できます。3 者をつなげば、作り手は通信方式を選ぶ前にラウンド全体のやり取りを確認できます。各メッセージを誰が誰に送るかは Koto が推論し、通信相手が一意に決まらないときは候補を表示します。

各エンドポイントは検査済みの中間表現（IR）にコンパイルされます。Go サーバーでは、生成したエンドポイントを Koto のネイティブランタイムである `code.hybscloud.com` の I/O スタックにつなげます。ゲームクライアント向けには C# のソースコードや C++17 のヘッダー、ブラウザー向けには TypeScript や WebAssembly を生成できます。

## 2 人で行う PK

キッカーはどちらに蹴り、キーパーはどちらに飛んだでしょうか。審判は双方の選択を受け取って `goal` を一度だけ計算し、同じ判定を両選手に送ります。[審判のプログラム](examples/penalty-kick/referee.koto)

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

最初の 1 行が審判の契約です。`?Bool` は真偽値を一つ受信し、`!Bool` は一つ送信することを表します。ソースツリーのルートで審判を単独で検査してから、キッカーとキーパーのプログラムにつなぎます。[インストール](#インストール) · [ラウンドの定義](examples/penalty-kick/round.json)

```sh
koto check examples/penalty-kick/referee.koto
koto link examples/penalty-kick/round.json
```

キッカーが左に蹴り、キーパーが右に飛ぶラウンドでは、リンカーが次の 4 件のメッセージを示します。

| メッセージ | 値 | プレーの内容 |
| --- | --- | --- |
| striker → referee | `true` | 左にシュート |
| keeper → referee | `false` | 右に飛ぶ |
| referee → striker | `true` | ゴール |
| referee → keeper | `true` | ゴール |

審判の通信相手は `["striker", null, "striker", null]` と指定されています。審判が最初に選択を受け取る相手と、最初に判定を返す相手がキッカーです。先頭の項目も空けると、どちらの選手も最初の送信元になれるため、Koto は両方の候補を表示します。[セーブと通信相手が決まらない例を試す](examples/penalty-kick/README.md)

表が示すのは、このラウンドで可能な進行の一例です。空欄を埋めるため、Koto は各送信を別の参加者の同じ型の受信と対応付け、すべての送受信を 1 回ずつ使います。指定された 2 か所の接続先を守る限り、どの組み合わせでも両方の空欄にキーパーが入ることを Lean が検査します。[Koto が通信相手を推論する仕組み](realization/linking.md#which-peers-follow-from-the-declarations)

審判の判定を `let goal = true;` と書いてもセッションの検査は通り、表と同じ 4 件のメッセージが届きます。キーパーが左に飛ぶと、判定の誤りが分かります。シュートを止めたので、両選手への返事も 3 者の戻り値も `false` になるはずです。得点判定のテストで、蹴る方向と飛ぶ方向の全 4 通りを確かめられます。[得点判定のテスト](examples/penalty-kick/round_test.go)

```sh
GOWORK=off go test -count=1 -v ./examples/penalty-kick
```

## インストール

Go 1.27 以降と elan を用意します。`go install` で実行ファイルが入るディレクトリ（`GOBIN`、既定では `$(go env GOPATH)/bin`）に `PATH` を通してください。Koto のソースから使う場合は、リポジトリのルートで指定の Lean ツールチェーンと二つのコマンドをインストールします。[elan のインストール](https://lean-lang.org/install/)

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
```

公開モジュールからインストールする場合は次の二つのコマンドを実行します。表示されたガイドの手順で、お使いの Koto に合うバージョンの Lean をインストールできます。

```sh
go install code.hybscloud.com/koto/cmd/koto@latest code.hybscloud.com/koto/cmd/koto-validate@latest
koto guide
```

### ファイル一つから審判をビルドする

空のディレクトリを作り、先ほどの審判のプログラムを `referee.koto` として保存します。Koto のコマンドには証明のソースが含まれているため、そのディレクトリで審判を検証してビルドできます。

```sh
koto doctor
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -check -o referee.kir referee.koto
koto target -o referee.go referee.kir
go build referee.go
```

`ir -check` は移植可能な命令グラフ `referee.kir` とその証明 `referee.kir.proof.lean` を、指定したソースに照らして検証します。得点ルールを変更すると、元のグラフはこの検査を通りません。生成した Go パッケージは次の操作をホストに示し、ホストがその応答を返します。[移植可能な IR とホストからの呼び出し](realization/endpoint-ir.md)

このディレクトリでラウンドを試すには、`koto guide` の例をもとに 2 人の選手のプログラムと `round.json` を追加します。`koto link round.json` を実行すると、やり取りしたメッセージと各参加者の戻り値を確認できます。[ラウンドを組み立てる](AGENTS.md#link-a-round)

Go サーバーに TCP でプレイヤーを接続する段階になったら、同じガイドでサーバーのモジュールに `code.hybscloud.com/urex` を追加する手順を確認できます。以降のサンプルと `koto-validate` は、対応するバージョンの Koto のソースツリーで実行してください。[TCP フレーム送信](examples/framed/README.md) · [ランタイムパッケージ一覧](https://code.hybscloud.com/) · [ツールガイド](tooling.md)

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

## ラウンドの途中で選手のプログラムを更新する

別のワーカーが引き継いでも、動いているプログラムは同じです。コード自体も入れ替えたい場合はどうでしょうか。練習用に、呼び出し元には常に `true` を返すキッカーを用意します。どちらの版も同じ方向に蹴り、同じ判定を受け取ります。すでにプレー中のキッカーが元の約束どおりに結果を返せるのは、どこで切り替えた場合でしょうか。Koto でその位置を求めます。

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

```text
[null,null,2,3,null,null]
```

表は旧プログラムの命令アドレスを添字にして読みます。キッカーのプログラムだけを見ると、アドレス 1 にはどちらの判定も届く可能性があります。ゴールならアドレス 2 で切り替え、セッションを閉じて `true` を返せます。シュートを止められた場合は、呼び出し元に `false` を返す約束が残るため、アドレス 4 の項目は `null` です。[更新を試す](examples/penalty-kick/README.md#change-a-player-during-a-round) · [再開位置が保証すること](realization/endpoint-ir.md#resume-in-another-layout)

審判が最初に返信する相手はキッカーです。キーパーがすでにゴールの判定を受け取り、キッカーがまだ受信を待っているなら、その判定はキッカーのキューに入っています。Koto はアドレス 1 での切り替えを認め、更新後のプログラムがその判定を受け取ります。[判定がキューにある状態で更新を試す](examples/penalty-kick/README.md#switch-with-a-queued-verdict)

## 仕様を読む

コンパイラは有限個の操作からなる列と、受信値に応じた分岐を検査します。Lean は、同じ応答を与えたとき、形式化したソースと生成した状態機械で操作と戻り値が一致することを検査します。実際の I/O イベントを報告し、貸し出し中のリソースを特定するのはホストです。[言語の概要](KOTO.md) · [核となる計算体系](kernel.md) · [記法](notation.md) · [証明と前提](correspondence.md)

`koto target` には、命令のアドレスを指定した検査済みのグラフも渡せます。また、実行が必ず終了する補助関数は、ホストの関数を直接呼び出すコードに変換できます。[出力先と実行方式](realization/endpoint-ir.md) · [補助関数の例](examples/pure.md#native-calls)

残りの操作、戻り値、リソースに関する責務が保たれることを確認できた位置では、改訂後のプログラムでエンドポイントの実行を再開できます。処理中の I/O は引き続きホストが管理します。各実行レーンのイベント列が決まっていれば、共有バッファの解放前に各レーンの処理がどこまで進む必要があるかも導出できます。[実行中のプログラムの置き換え](realization/endpoint-ir.md#resume-in-another-layout) · [解放順序](realization/retirement.md) · [受領証の検査](realization/causality.md)

[アーキテクチャの説明](architecture.md)では、システム全体の契約とその[証明義務](metatheory/properties.md)を扱います。ポーリング回数の上限はホストに許された再試行回数に依存します。実時間の期限や実行コストには、それぞれ別の根拠が必要です。ソースのルートで `koto-validate` を実行すると、一連の受け入れ検査を再現できます。[ポーリング回数の上限](realization/progress.md) · [手書きの Go とのコスト比較](examples/compiler/README.md#reproduce-cost-checks) · [検証手順](validation.md) · [リポジトリ索引](INDEX.md)

## ライセンス

[MIT ライセンス](LICENSE)。© 2026 Robin He, [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
