# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![ベンチマーク](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go テストのカバレッジレポート](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![コマンドリファレンス](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | **日本語** | [Français](README.fr.md)

Koto は、マルチプレイヤーのやり取りを参加者ごとに記述するシステムプログラミング言語です。各参加者の小さなプログラムを「エンドポイント」と呼びます。そこに、送受信するメッセージと所有するリソースを記述します。

たとえば PK では、ゴールかどうかを審判が判定します。片方の選手がまだ返事を待っている間にゲームを更新しても、両方の画面に同じ判定が表示される必要があります。

まず審判のプログラムを単独で検査し、次にキッカーとキーパーのプログラムをリンクして、両選手に何が届くかを確かめます。Koto は検査済みのプログラムを、移植可能な命令グラフとして保存できます。これが Koto の中間表現（IR）です。同じグラフから、`code.hybscloud.com` のランタイムを使う Go サーバー向けの審判と、ブラウザー向けの選手のコードを生成できます。

[PK を試す](#2-人で行う-pk) · [コーディングエージェントと使う](#コーディングエージェントと使う) · [PK を続けて蹴る](#pk-を続けて蹴る)

## インストール

Go 1.27 以降と [elan](https://lean-lang.org/install/) を使います。Go が実行ファイルをインストールするディレクトリ（`GOBIN`、既定では `$(go env GOPATH)/bin`）に `PATH` を通してください。

**ソースからインストールする。** 手元のリポジトリの例を実行するには、リポジトリのルートで、ソースに対応する Lean ツールチェーン、コンパイラ、検証ツールをインストールします。

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

**公開版の CLI を使う。** リポジトリを取得せずに Koto を試すこともできます。空のディレクトリに CLI 専用の Go モジュールを作ります。

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

ガイドにある `elan` コマンドで、コンパイラに対応する Lean をインストールします。続いて `koto doctor` で環境を確認します。

何度も書き直すときは、シェルで `export LAKE_ARTIFACT_CACHE=true` を実行すると、Lake がコンパイル済みの証明ライブラリを再利用できます。各版の証明書は、その都度 Lean が検査します。

## 2 人で行う PK

リポジトリのルートで [PK のサンプル](examples/penalty-kick/round.json)を実行できます。キッカーが左に蹴り、キーパーが右に飛ぶので、両選手にゴールを示す `true` が届きます。

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

同じ PK を自分で組み立てるには、空のディレクトリに、次の[審判のプログラム](examples/penalty-kick/referee.koto)を `referee.koto` として保存します。キーパーがシュートと逆の方向に飛べばゴールです。審判は 2 人の方向を一度だけ比較し、同じ判定 `goal` を両選手に送ります。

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

最初の行を審判の立場で読みます。`?Bool` は真偽値を 1 つ受け取ること、`!Bool` は 1 つ送ること、`end` はセッションを閉じられることを表します。

### 1 人分のプログラムを検査する

選手のプログラムを書く前に、審判だけを検査できます。末尾の `-` は標準入力からプログラムを読む指定です。`-json` を付けると、[ほかのツールで扱える形式](tooling.md#machine-readable-results)で結果が得られます。

```sh
koto check -timeout 30m -json - < referee.koto
```

結果の `result_type` は `Bool`、`residual.HasSession` は `false` です。審判が判定を返す時点でセッションは閉じています。`required_bindings` にはサーバーが用意する 3 つの操作（`recv.bool`、`send.bool`、`close`）が並びます。

### ゴールとセーブを試す

どちらの選手も、自分が選んだ方向を送って判定を待ちます。次のプログラムを `left.koto` として保存してください。方向を表す値は、左なら `true`、右なら `false` です。

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

審判とキッカーのプログラムを `.kir` の命令グラフとして書き出します。各グラフは対応する `.proof.lean` ファイルと一緒に保管してください。キーパー用には選手のプログラムをコピーして方向を変えます。

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

次の組み合わせを `round.json` として保存します。審判とキッカーの命令グラフに、キーパーのソースを組み合わせています。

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

審判はキッカーの選択を先に受け取り、キッカーに先に返事を送ります。両選手がそれぞれ 1 回ずつ送受信するので、Koto は `null` の 2 か所がどちらもキーパーだと推論できます。[通信相手を推論する仕組み](realization/linking.md#which-peers-follow-from-the-declarations) · [相手が一意に決まらない例](examples/penalty-kick/README.md)

2 回試します。2 回目はキーパーが飛ぶ方向だけを変えます。

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

`messages` の末尾 2 件が両選手に届いた判定です。3 つのプログラムの戻り値は `participants` で確認できます。

| 組み合わせ | シュート | キーパー | 両選手への判定 | 3 者の戻り値 |
| --- | --- | --- | --- | --- |
| `round.json` | 左 | 右 | `true` | `true` |
| `save.json` | 左 | 左 | `false` | `false` |

セッションの宣言では、審判が真偽値を 2 つ送ることを定めています。この 2 回の試行では、その値がルールどおりかを確かめます。[得点判定のテスト](examples/penalty-kick/round_test.go)では、シュートとキーパーの方向の全 4 通りを調べます。

## コーディングエージェントと使う

> 左に蹴ります。キーパーが左に飛んだら 2 人ともセーブ、右に飛んだら 2 人ともゴールと表示してください。両方の結果を確かめてから、審判の Go コードとブラウザー向けの選手のコードを生成してください。

エージェントにルールと 2 通りの期待結果、`koto guide` の出力を渡します。[付属のガイド](AGENTS.md)には上の 3 ファイルの内容と検査コマンドが載っています。既存のプロジェクトでは、元の指示を残して両方を読ませます。新しい空のディレクトリなら、次のようにガイドを保存できます。

```sh
koto guide > AGENTS.md
```

たとえば、得点のルールが `let goal = true;` に変わったとします。審判は引き続き `koto check` に通りますが、グラフを書き出し直すと `save.json` でもゴールになります。エージェントは選手のプログラムには手を加えず、`referee.koto` だけを修正して再検査し、修正後のグラフで両方の組み合わせを試せます。

## サーバーとクライアントのコードを生成する

どちらの判定もルールどおりなら、保存したグラフとその証明を、それぞれのソースファイルと照合します。ラウンドの定義で使ったグラフから両者のコードを生成します。

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
```

生成した Go パッケージ `endpoint` では、`KotoOffer` が次の操作をサーバーに伝えます。ホストはその操作を試み、結果を `KotoNext` に渡します。I/O を待つ必要があれば、`committed = 0` で同じ操作を保留にできます。Go サーバーは操作をネイティブランタイムに直接結び付けることもできます。TCP フレームの送信例では `urex.Framed.TrySend` を呼び出します。[ホストからの呼び出し](realization/endpoint-ir.md#project-to-a-host-driven-target) · [Go のバインディング](examples/framed/host.go)

ブラウザーでは `striker.wasm` を読み込むか、`striker.ts` から生成した JavaScript をインポートします。審判から返事が届いたら選手のプログラムに渡し、その戻り値を画面に表示できます。ネイティブクライアント向けには、拡張子 `.cs` で C# のソースを、`.hpp` で C++17 のヘッダーを生成します。[クライアント向けの出力](examples/penalty-kick/README.md#compile-the-striker-for-a-client)

オンラインで動かす Go サーバーには、サーバーのモジュールに `code.hybscloud.com/urex` を追加します。`io_uring` を有効にした Linux 6.18 以降が必要です。標準の Go で動作し、Atomix Go も選べます。[ホスト用ランタイムの導入](AGENTS.md#install-the-host-runtime) · [Go の I/O パッケージ一覧](https://code.hybscloud.com/)

ここからは、手元のソースに対応する CLI を使い、Koto リポジトリのルートで実行します。[ツールガイド](tooling.md)

## PK を続けて蹴る

PK を続ける場合、[キーパー](examples/penalty-kick/series/keeper.koto)は最初に右へ飛び、ゴールを決められると次は逆に飛びます。[キッカー](examples/penalty-kick/series/striker.koto)はシュートを止められると次は逆に蹴ります。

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

`repeat` でターンごとに同じ順序でメッセージをやり取りし、`become` で次に飛ぶ方向を次のターンに渡します。書式とキーパーのプログラムを順に検査してから、3 者をリンクします。

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

キーパーの命令は 4 つです（`graph_nodes`）。左右それぞれについて、方向を送る直前と判定を待っている間の 2 通りがあります。リンク結果の `period` を見ると、ゴール、セーブ、ゴール、セーブの順です。3 者とも最初の命令に戻るので、[同じ流れを繰り返せます](realization/roles.md#carry-a-decision-into-the-next-turn)。

4 本目のあと、キーパーは再び右に飛ぼうとしていますが、すでに 2 点入っています。[得点数を 4 で割った余りを覚えるキーパー](realization/roles.md#move-to-the-state-reached-by-this-match)に交代するには、この時点と試合開始時を区別する必要があります。この 2 つのプログラムなら、ホストが最初から `koto relocate -history` の生成した表に従っていれば、命令アドレスに加えて 1 ビットだけで区別できます。

[Beacon](examples/beacon/README.md) では、参加中の選手のうち最初に報酬を請求した選手に、審判が `Award` を返します。審判はラウンドが終わるまで勝者を覚えています。勝者がもう一度請求すると `Receipt`、もう一人が請求すると `Refused` が返ります。

## ラウンドの途中で選手のプログラムを更新する

最初の 1 本だけの PK に戻って、キッカーに練習モードを追加します。同じシュートを送り、同じ判定を受け取りますが、戻り値は常に `true` です。すでに蹴ったシュートについて、元のキッカーが返すはずだった値を返せるのは、どの時点で切り替えた場合でしょうか。`koto relocate` は旧プログラムの命令ごとにこれを調べます。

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

審判はキッカー、キーパーの順に判定を送ります。キーパーが返事を受け取った時点でキッカーがまだ待っていれば、ホストにはキッカーのキューに判定が届いていることが分かります。アドレス 1 でプログラムを切り替えられるかどうかは、その判定の値にもよります。Node.js で 3 者の WebAssembly プログラムを動かしてみます。[判定がキューにある状態で更新を試す](examples/penalty-kick/README.md#switch-with-a-queued-verdict)

```sh
node examples/penalty-kick/queued-verdict.mjs
```

出力の末尾 3 行から、それぞれのキックで使われたキッカーの版と戻り値が分かります。

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

最初の 2 回は同じゴールを再現します。キューの値が `true` と報告されると、ホストはキッカーを切り替えられます。値の報告がなければ、キッカーはどちらの判定にも対応できる必要があります。`false` と報告された場合は元のキッカーを使います。練習用の版ではセーブでも `true` を返してしまうからです。

## マルチプレイヤーロビーをつなぐ

同じ方法で、8 人がゲームを始めるかどうか投票するロビーもつなげられます。6 つの集計役がそれぞれ二つの票をまとめ、審判が木をたどって結果を全員に返します。ロビーの定義には一部の通信相手だけを指定し、残りは Koto が推論します。ロビーを一つ実行し、実際のメッセージと戻り値をリンカーの予測と照合してみましょう。[ロビーの定義](examples/lobby/inferred.json) · [審判](examples/lobby/referee/role.koto)

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

プレイヤーの 1 人が `false` に投票したので、全員が `false` を返します。6 つの集計役はそれぞれ、実行中のエンドポイントを別の Go ワーカーに引き継ぎます。

同じルームを容量に上限のある `sess` キューでも実行できます。キューが満杯なら、アダプターは `takt.Step` が返した `kont` の継続を保持し、空きができたところで同じ送信を再試行します。ホストは `tempo` でセッションの進行と投票用バッファの解放状態を記録します。解放する前に、セッションが閉じていて、バッファをまだ所有していることを `cove` で確かめます。[有界キューでの通信](examples/lobby/README.md#bounded-session-transport) · [投票用バッファの寿命](examples/lobby/wire/port.go)

有限のプロトコルでは、`koto link -fifo` が全員の処理を完了できる最小の共通キュー容量を求めます。経路ごとに容量を変える場合は `-placements` を使います。[周回するリレー](realization/roles.md#when-everyone-sends-first)では、3 本のキューを同じ容量にすると各 2 スロット必要ですが、2・1・1 の配分でも走り続けられます。[キュー容量の配分](realization/linking.md#buffered-delivery)

### プレイヤーが出入りするとき

ロビーの例ではメンバーが固定されていました。[ギャラリー](realization/discovery.md)では、Aya と Bo が退場し、Cy が入場します。その間も Pip は同じガイドを希望しています。入れ替わりの前も後も Pip の担当は Grove です。ところが、Cy が先に入ると、一時的に Lantern が担当する可能性があります。

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto が選んだ計画では、Aya の退場が `handoff.wait_for` に、Cy の入場が `handoff.hold` に入ります。Aya が退場したら Cy を入れられます。Bo はいつでも退場できます。`-applied` で[変更を再生する](realization/discovery.md#did-the-host-follow-the-plan)と、ホストが次に適用できる変更が `applied.enabled` に表示されます。

## エンドポイントをホストに接続する

サーバーがメッセージを送信している間にプレイヤーが退出することもあります。相手がメッセージを読み終えても、ランタイムはまだ送信側のバッファーを使っているかもしれません。ホストはいつ解放できると判断すればよいでしょうか。

### プログラムを検査する

このエンドポイントは `true` を送信して確認応答を待ち、セッションを閉じてからバッファーを解放します。[やり取りのソース](examples/compiler/exchange.koto)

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

### コンパイルして実行する

プログラムの検査が済んだら、4 つの操作をそれぞれ Go のメソッドに対応付けます。メソッド名はバインディングファイルで指定し、実装はメモリ内で動くホストが用意します。エンドポイントをコンパイルし、生成された Go ファイルを同じソースとホストに照らして検証してから、サンプルを実行します。[バインディングファイル](examples/compiler/host.json) · [Go ホスト](examples/compiler/exchange/host.go)

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

Go のテストは出力が `true [1 2 3 4]` になることを確認します。真偽値は戻り値で、4 つの数字はホストが送信、受信、セッションの終了、バッファの解放を実行順に記録したものです。`koto compile` は Go ファイルと同じ場所に Lean の証明書と、検証に使った入力を記録した JSON ファイルも書き出します。[実行可能な Go の例](examples/compiler/exchange/exchange_test.go) · [コンパイラとホストの契約](compiler.md)

このメモリ内ホストでは、テストに使った Go ツールチェーンでコンパイルすると、生成した `Step` と手書きの `Step` の命令バイト列と再配置情報が一致します。生成した状態機械はヒープにメモリを確保することなく 4 つの操作を完了します。[Go での比較を再現する](examples/compiler/README.md#reproduce-cost-checks)

### 実行トレースを検査する

メモリ内で動くホストは各操作にすぐ応答します。ソケットの場合、メッセージを受け取るまでに何度かポーリングすることがあります。エコーの例には `.koto` のソース、移植可能な `.kir` の命令グラフ、ホストが返した応答の記録がそろっています。グラフを検査し、記録された応答を再生すると、エンドポイントがどの値を送り返したかを確かめられます。[エコーのソース](examples/branching/echo.koto) · [移植可能な IR](examples/branching/echo.kir) · [イベントの記録](examples/branching/trace.json)

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

最初の受信は `wouldBlock` で、仮の値として `true` が入っています。次の受信で `false` が確定するため、エンドポイントは `false` を送り返し、戻り値も `false` になります。対応する要求の最終完了通知が届くまで、バッファは貸し出されたままです。JSON レポートの `execution.source_done` はエンドポイントの終了を、`execution.requests_drained` はすべての I/O 要求の完了を表します。

トレースをコピーし、最後の完了通知にある `"more": false` を `"more": true` に変えてみてください。要求がまだバッファを使用中なので、Koto は `release payload` を拒否します。実際の TCP 接続では、`urex` がフレームを受け付けた時点で送信側に受領票を返します。相手が最後の 1 バイトを読み終えていても、`Receipt.Return` が `ErrWouldBlock` を返すことがあります。この呼び出しが成功するのは、送信が完了し、ランタイムがバッファの領域を解放した後です。[トレースの形式と貸し出しの検査](realization/execution.md) · [TCP フレームを送る例](examples/framed/README.md)

## 仕様を読む

有限のエンドポイントについては、同じ応答を与えたときにソースとコンパイル後の命令グラフが同じ操作を提示し、同じ値を返すことを Lean が検査します。[繰り返し動作するロール](realization/roles.md#checking-a-cycle)では、任意の有限回のポーリングについて両者の一致を検査します。I/O の実行、各参加者のスケジューリング、貸し出し中のリソースの管理はホストが担います。[言語の概要](KOTO.md) · [カーネル](kernel.md) · [記法](notation.md) · [証明と前提](correspondence.md)

ホストは、検査済みの位置から新版のエンドポイントで実行を再開できます。進行中の I/O は引き続き元の所有者が管理します。各実行レーンのイベント列が決まっていれば、共有バッファを解放する前に各レーンがどこまで進む必要があるかも Koto が導出できます。[引き継ぎと I/O の管理](realization/execution.md#worker-retries-at-a-surviving-custodian) · [解放順序](realization/retirement.md) · [受領証の検査](realization/causality.md)

終了する補助関数については、ホスト関数の直接呼び出しも生成できます。[出力先と実行方式](realization/endpoint-ir.md) · [補助関数の例](examples/pure.md#native-calls)

ソースツリーのルートで `koto-validate` を実行すると、プロジェクトの検査を再現できます。アーキテクチャとメタ理論の文書は、言語設計全体とその証明義務を扱います。ポーリング回数の上限はホストに許された再試行回数に依存します。実時間の期限を満たせるかは別途確かめる必要があります。[検証手順](validation.md) · [ポーリング回数の上限](realization/progress.md) · [アーキテクチャ](architecture.md) · [証明義務](metatheory/properties.md) · [リポジトリ索引](INDEX.md)

## ライセンス

[MIT ライセンス](LICENSE)。© 2026 Robin He および [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
