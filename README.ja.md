# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![ベンチマーク](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go テストのカバレッジレポート](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![コマンドリファレンス](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | **日本語** | [Français](README.fr.md)

Koto は、マルチプレイヤーのやり取りを参加者ごとに記述するシステムプログラミング言語です。各参加者のプログラムを「エンドポイント」と呼びます。そこに、やり取りするメッセージと所有するリソースを記述します。

みんなで作るワールドに PK を加えるとします。キッカーとキーパーがそれぞれ左右どちらかを選びます。あとから得点のルールを変えても、両方の画面に同じ判定が出てほしいところです。そこで、ルールは審判にだけ書き、その判定を両選手に送ります。

エンドポイントを個別に検査してから 3 者をリンクすると、両選手に何が届くかを確かめられます。検査したプログラムは、移植可能な命令グラフとして書き出せます。これが Koto の中間表現（IR）です。リンクに使ったグラフから、`code.hybscloud.com` のランタイムを使う Go サーバー向けの審判と、ブラウザー向けのキッカーを生成できます。[PK を試す](#2-人で行う-pk) · [コーディングエージェントと使う](#コーディングエージェントと使う)

## インストール

Go 1.27 以降を使います。Go が実行ファイルをインストールするディレクトリ（`GOBIN`、既定では `$(go env GOPATH)/bin`）に `PATH` を通してください。公開版を使う場合は、まず CLI をインストールし、付属のガイドを開きます。

```sh
go install code.hybscloud.com/koto/cmd/koto@latest
koto guide
```

ガイドには、elan でインストールする Lean のバージョンが記載されています。Koto のソースが手元にある場合は、リポジトリのルートで指定のツールチェーンと CLI、配布物を検証する `koto-validate` をインストールできます。[elan のインストール](https://lean-lang.org/install/)

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
```

何度も書き直すときは、シェルで `export LAKE_ARTIFACT_CACHE=true` を実行すると、Lake がコンパイル済みの証明ライブラリを再利用できます。各版の証明書は、その都度 Lean が検査します。

Go サーバーをネットワークに接続するには、サーバーの Go モジュールに `code.hybscloud.com/urex` を追加します。io_uring を有効にした Linux 6.18 以降が必要です。標準の Go で動作し、Atomix Go も選べます。[ホスト用ランタイムの導入](AGENTS.md#install-the-host-runtime) · [Go の I/O パッケージ一覧](https://code.hybscloud.com/)

## 2 人で行う PK

キーパーがシュートと逆の方向に飛べばゴールです。審判は 2 人の方向を一度だけ比較し、その結果 `goal` を両選手に送ります。[審判のプログラム](examples/penalty-kick/referee.koto)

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

最初の行を審判の立場で読みます。`?Bool` は真偽値を 1 つ受け取ること、`!Bool` は 1 つ送ること、`end` はセッションを閉じられることを表します。Koto のリポジトリのルートで、[サンプルのラウンド](examples/penalty-kick/round.json)に参加する 3 者をリンクします。

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

キッカーは左に蹴り、キーパーは右に飛びます。`messages` 配列には次の 4 件のやり取りが記録されます。

| メッセージ | 値 | プレーの内容 |
| --- | --- | --- |
| striker → referee | `true` | 左にシュート |
| keeper → referee | `false` | 右に飛ぶ |
| referee → striker | `true` | ゴール |
| referee → keeper | `true` | ゴール |

`Bool` はどちらの選手も送れます。ラウンドの `["striker", null, "striker", null]` は、審判が最初に受け取るのはキッカーの選択で、最初に返事を送る相手もキッカーであることを指定します。選手はそれぞれ一度ずつ送受信するので、残る 2 か所にはキーパーが入ります。最初の要素を `null` に変えると、Koto は最初の送信者の候補として両選手を挙げます。[相手が一意に決まらない例](examples/penalty-kick/README.md) · [通信相手を推論する仕組み](realization/linking.md#which-peers-follow-from-the-declarations)

セッションが定めるのは判定に使う値の型です。実際の判定が正しいかを確かめるため、テストではシュートと飛ぶ方向の全 4 通りを試します。一球ごとに 2 人への返事と 3 者の戻り値を検査します。[得点判定のテスト](examples/penalty-kick/round_test.go)

## コーディングエージェントと使う

> 左に蹴ります。キーパーが左に飛んだら 2 人ともセーブ、右に飛んだら 2 人ともゴールと表示してほしいです。両方の結果を見せてから、Go 用の審判とブラウザー用の選手プログラムを生成してください。

`koto doctor` は必要なツールを確認し、`koto guide` は審判と選手のプログラム、ラウンドの定義を含むプロジェクトガイドを出力します。新しい空のディレクトリで作業する場合は、エージェントが読めるようにガイドを保存します。[同梱のガイド](AGENTS.md)

```sh
koto doctor
koto guide > AGENTS.md
```

既存のプロジェクトでは、そのプロジェクトの指示と併せて `koto guide` の出力を読ませます。

### 1 人分のプログラムを検査する

まず、ガイドにある `referee.koto` だけを保存します。どちらの選手のプログラムもない段階で、エージェントは審判の草稿を標準入力から検査にかけられます。[検査結果の形式](tooling.md#machine-readable-results)

```sh
koto check -timeout 30m -json - < referee.koto
```

結果の `result_type` は `Bool`、`residual.HasSession` は `false` です。審判が判定を返す時点でセッションは閉じています。`required_bindings` にはサーバーが用意する 3 つの操作（`recv.bool`、`send.bool`、`close`）が並びます。

### ゴールとセーブを試す

ガイドの選手のプログラムを `left.koto` として保存します。審判とキッカーの命令グラフを書き出し、選手のプログラムをコピーして右に飛ぶキーパーを作ります。各 `.kir` は対応する `.proof.lean` と一緒に保管してください。

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

ガイドの `round.json` をそのまま保存します。先ほどの 2 つのグラフにキーパーの `right.koto` を組み合わせたものです。セーブも試すために、キーパーだけを変えた組み合わせをもう 1 つ作ります。

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

それぞれの `messages` 配列の最後の 2 件が、両選手に届いた判定です。

| ラウンド | キッカーが受け取る値 | キーパーが受け取る値 |
| --- | --- | --- |
| `round.json`（ゴール） | `true` | `true` |
| `save.json`（セーブ） | `false` | `false` |

審判の判定を `let goal = true;` に変えてみます。セッションの検査は通ります。審判のグラフを再度書き出して両方のラウンドを試すと、`save.json` でも 2 人にゴールの判定が届きます。審判の式を `shotLeft != diveLeft` に戻して書き出し、もう一度セーブを確かめます。

### サーバーとクライアントのコードを生成する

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

ここから先の例は Koto のリポジトリのルートで実行してください。まずは WebAssembly を使って、PK の途中でキッカーを交代させます。[ツールガイド](tooling.md)

## ラウンドの途中で選手のプログラムを更新する

キッカーに練習モードを追加するとします。同じシュートを送り、同じ判定を受け取りますが、戻り値は常に `true` です。すでに蹴ったシュートについて、元のキッカーが返すはずだった値を返せるのは、どの時点で切り替えた場合でしょうか。`koto relocate` は旧プログラムの命令ごとにこれを調べます。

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

## PK を続けて蹴る

両選手が前の 1 本を覚えていたら、試合はどう進むでしょうか。[キーパー](examples/penalty-kick/series/keeper.koto)はゴールを決められると次に飛ぶ方向を変え、[キッカー](examples/penalty-kick/series/striker.koto)はシュートを止められると次に蹴る方向を変えます。どちらも本数は数えません。

```sh
koto link -repeat examples/penalty-kick/series/series.json
```

結果の `period` に注目してください。ゴール、セーブ、ゴール、セーブと続くと、3 者とも最初の命令に戻り、[同じ 4 本](realization/roles.md)を繰り返せます。[Beacon](examples/beacon/README.md) では、審判が勝者を覚えています。勝者が報酬をもう一度請求すると、最初に発行した受領証が返ってきます。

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

有界キューを使う場合、`koto link -fifo` で有限のルームプロトコルを最後まで実行できる最小の共通容量が求まります。キューごとに容量を変えられる場合は、`-placements` で極小な容量の割り当てを列挙できます。[キュー容量の割り当て](realization/linking.md#buffered-delivery)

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

TCP フレームの送信例では、同じ仕組みで実際のネットワークを扱うホストに結び付けます。Go のメソッドが `urex` を使い、フレームの送信、出力のクローズ、送信時に受け取ったレシートの返却を行います。[TCP フレーム送信](examples/framed/README.md)

### 実行トレースを検査する

メモリ内で動くホストは各操作にすぐ応答します。ソケットの場合、メッセージを受け取るまでに何度かポーリングすることがあります。エコーの例には `.koto` のソース、移植可能な `.kir` の命令グラフ、ホストが返した応答の記録がそろっています。グラフを検査し、記録された応答を再生すると、エンドポイントがどの値を送り返したかを確かめられます。[エコーのソース](examples/branching/echo.koto) · [移植可能な IR](examples/branching/echo.kir) · [イベントの記録](examples/branching/trace.json)

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

最初の受信は `wouldBlock` で、仮の値として `true` が入っています。次の受信で `false` が確定するため、エンドポイントは `false` を送り返し、戻り値も `false` になります。対応する要求の最終完了通知が届くまで、バッファは貸し出されたままです。JSON レポートの `source_done` はエンドポイントの終了を、`requests_drained` はすべての I/O 要求の完了を表します。

トレースをコピーし、最後の完了通知にある `"more": false` を `"more": true` に変えてみてください。要求がまだバッファを使用中なので、Koto は `release payload` を拒否します。実際の TCP 接続では、`urex` がフレームを受け付けた時点で送信側に受領票を返します。相手が最後の 1 バイトを読み終えていても、`Receipt.Return` が `ErrWouldBlock` を返すことがあります。この呼び出しが成功するのは、送信が完了し、ランタイムがバッファの領域を解放した後です。[トレースの形式と貸し出しの検査](realization/execution.md) · [TCP フレームを送る例](examples/framed/README.md)

## 仕様を読む

有限のエンドポイントでは、同じ応答を与えたときにソースとコンパイル後の命令グラフが同じ操作を提示し、同じ値を返すことを Lean が検査します。実際の I/O イベントを報告し、貸し出し中のリソースを特定するのはホストです。[言語の概要](KOTO.md) · [核となる計算体系](kernel.md) · [記法](notation.md) · [証明と前提](correspondence.md)

ホストは、検査済みの位置から新版のエンドポイントで実行を再開できます。進行中の I/O は引き続き元の所有者が管理します。各実行レーンのイベント列が決まっていれば、共有バッファを解放する前に各レーンがどこまで進む必要があるかも Koto が導出できます。[引き継ぎと I/O の管理](realization/execution.md#worker-retries-at-a-surviving-custodian) · [解放順序](realization/retirement.md) · [受領証の検査](realization/causality.md)

終了する補助関数については、ホスト関数の直接呼び出しも生成できます。[出力先と実行方式](realization/endpoint-ir.md) · [補助関数の例](examples/pure.md#native-calls)

ソースツリーのルートで `koto-validate` を実行すると、プロジェクトの検査を再現できます。アーキテクチャとメタ理論の文書は、言語設計全体とその証明義務を扱います。ポーリング回数の上限はホストに許された再試行回数に依存します。実時間の期限を満たせるかは別途確かめる必要があります。[検証手順](validation.md) · [ポーリング回数の上限](realization/progress.md) · [アーキテクチャ](architecture.md) · [証明義務](metatheory/properties.md) · [リポジトリ索引](INDEX.md)

## ライセンス

[MIT ライセンス](LICENSE)。© 2026 Robin He および [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
