# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![ベンチマーク](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go テストのカバレッジレポート](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![コマンドリファレンス](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | **日本語** | [Français](README.fr.md)

Koto は、マルチプレイヤーゲームのプロトコルを記述するための中間表現言語です。参加者ごとに、どのメッセージを送受信し、どのリソースを所有するかを「エンドポイント」という一つのプログラムに記述します。

同じ PK で、キッカーの画面には「ゴール」、キーパーの画面には「セーブ」と表示されたとします。どちらもプロトコルの定めどおりに真偽値を一つ受け取っています。Koto では審判のプログラムを単独で検査し、次に 3 つのエンドポイントをリンクして、両選手がそれぞれどんな判定を受け取ったか確認できます。

Koto は同じエンドポイントから、Go サーバーと各クライアントのプロトコル処理を生成します。通信手段は自由に選べます。[フレームの送信例](#メッセージから-go-のメソッドへ)では、`send` が Go メソッドの直接呼び出しに変わり、[code.hybscloud.com](https://code.hybscloud.com/) の I/O ランタイムを通じてデータを送信します。

[インストール](#インストール) · [最初の PK](#2-人で行う-pk) · [コード生成](#サーバーとクライアントのコードを生成する) · [コーディングエージェント](#コーディングエージェントと使う) · [マルチプレイヤーの例](#マルチプレイヤーの例) · [Go の I/O](#エンドポイントをホストに接続する) · [言語仕様](#仕様を読む)

## インストール

Go 1.27 以降と、対応するバージョンの Lean をインストールするための [elan](https://lean-lang.org/install/) を用意します。Go の実行ファイルの配置先（`GOBIN`、既定では `$(go env GOPATH)/bin`）を `PATH` に追加し、次のどちらかの方法でインストールします。

### CLI のみ

[PK を 1 回試して](#2-人で行う-pk)、サーバーとクライアントのコードを生成するには CLI だけで十分です。空のディレクトリで次のコマンドを実行します。

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

`koto guide` に表示される `elan toolchain install` コマンドを実行し、`koto doctor` で環境を確認します。

### ソースからインストールする

[マルチプレイヤーの例](#マルチプレイヤーの例)と [Go の I/O の例](#エンドポイントをホストに接続する)では、リポジトリ内のファイルを使います。リポジトリのルートで、指定の Lean ツールチェーン、CLI、検証ツールをインストールします。

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

インストールを確認するには、付属の [PK のサンプル](examples/penalty-kick/round.json)を実行します。キッカーが左に蹴り、キーパーが右に飛ぶので、両選手にゴールを示す `true` が届きます。

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

## 2 人で行う PK

キッカーとキーパーはそれぞれ左右どちらかを選びます。方向を表すときは `true` が左、`false` が右です。審判は 2 人の選択を比べ、方向が違えばゴール（`true`）、同じならセーブ（`false`）と判定します。両選手に届く判定は同じでなければなりません。

### 1 人分のプログラムを検査する

新しいディレクトリに[審判のプログラム](examples/penalty-kick/referee.koto)を `referee.koto` として保存します。審判は `goal` を一度だけ計算し、その値を両選手に送ります。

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

1 行目は、審判から見た通信の順序を表します。`?Bool` は真偽値を一つ受信し、`!Bool` は一つ送信することを表します。2 回目の返信で `end` に到達すると、審判はセッションを閉じられます。

何度も書き直すときは、シェルで `export LAKE_ARTIFACT_CACHE=true` を実行すると、Lake がコンパイル済みの証明ライブラリを再利用できます。各版の証明書は、その都度 Lean が検査します。

選手のプログラムを書く前に、審判だけを検査します。末尾の `-` は標準入力からプログラムを読み込む指定です。`-json` を付けると[構造化されたレポート](tooling.md#machine-readable-results)を取得できます。

```sh
koto check -timeout 30m -json - < referee.koto
```

レポートを見ると、審判はセッションを閉じてから（`residual.HasSession` が `false`）真偽値を返します（`result_type` が `Bool`）。`required_bindings` にはホストが実装する 3 つの操作、`recv.bool`、`send.bool`、`close` が並びます。

### ゴールとセーブを試す

両選手のプロトコルは同じです。方向を送信し、受け取った判定をそのまま返します。左を選ぶ選手のプログラムを `left.koto` として保存します。

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

左を選ぶ選手をキッカーにします。`koto ir` で審判とキッカーのプログラムを書き出し、選手のプログラムをコピーして右に飛ぶキーパーを作ります。

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

この例で編集するのは `.koto` ソースファイルです。書き出した `.kir` ファイルには、そのソースと移植可能な命令グラフが入っています。グラフと対応する Lean 証明書（例：`referee.kir.proof.lean`）は一緒に保管します。

次の組み合わせを `round.json` として保存します。2 つのグラフにキーパーのソースを組み合わせています。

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

同じ 3 人で PK を 2 回試します。キッカーはどちらも左に蹴り、キーパーは 1 回目に右、2 回目に左へ飛びます。

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

### 両選手の判定を照合する

セーブになった 2 回目の PK を、1 か所だけ変えて再現します。審判のプログラムのコピーで、5 行目の最初の返信を `send true;` に書き換えます。キッカーには必ず「ゴール」と伝わります。

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]kir/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

各リンクレポートの `messages` の末尾 2 件が、両選手の受け取った返信です。それぞれの `value.Bool` を、`participants` にある審判の戻り値と照合します。

| 構成 | キーパーの方向 | キッカーへの返答 | キーパーへの返答 | 審判の戻り値 |
| --- | --- | --- | --- | --- |
| `round.json` | 右 | `true` | `true` | `true` |
| `save.json` | 左 | `false` | `false` | `false` |
| `split.json` | 左 | `true` | `false` | `false` |

最後の行で、冒頭の判定の食い違いが再現されます。メッセージの型と順序はどの回も正しいので、3 回ともプロトコルの検査に通ります。ゲームのルールではさらに、両方の返信が `shotLeft != diveLeft` と一致する必要があります。[得点判定のテスト](examples/penalty-kick/round_test.go)では、キックとダイブの方向の全 4 通りでこのルールを確かめます。

## サーバーとクライアントのコードを生成する

コード生成には元の審判のプログラムを使います。`round.json` と `save.json` はどちらも `referee.kir` を参照します。`referee.koto` を編集した場合は、命令グラフを生成し直し、両方のラウンドをもう一度リンクしてください。

```sh
koto check referee.koto
koto ir -o referee.kir referee.koto
koto link round.json
koto link save.json
```

リンクしたグラフをそのままコード生成に使います。まず `koto ir -check` で、保存したグラフと証明書をソースと照合します。次に `koto target` でコードを生成します。出力ファイルの拡張子で言語や形式を指定します。

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
```

| 出力先 | 生成コードの使い方 |
| --- | --- |
| Go サーバー | `referee.go` は `endpoint` パッケージを定義します。`go build` でコンパイルを確認します。I/O ループはサーバー側で用意します。 |
| ブラウザー | `striker.wasm` を直接読み込むか、`striker.ts` から生成した JavaScript をインポートします。シュートの方向を送り、審判の応答をキッカーのプログラムに渡し、戻り値に応じて判定を表示します。 |
| [ネイティブクライアント](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | 出力ファイルの拡張子に `.cs` を指定すると C# のソースを、`.hpp` を指定すると C++17 のヘッダーを生成します。 |

このグラフから生成したコードは、どの出力先でも[同じ 2 つの関数](realization/endpoint-ir.md#project-to-a-host-driven-target)を提供します。ホストはアドレス 0 から始め、`KotoOffer(pc)` で次の操作または戻り値を読みます。I/O を試みるたびに `KotoNext(pc, committed, received)` で次のアドレスを求めます。

キッカーはアドレス 1 で判定を待ちます。まだ返信が届いていない場合も、セーブの判定を受け取った場合も、`received` に渡す値は 0 です。両者を区別するのが `committed` です。

| 受信結果 | 呼び出し | 次のアドレス | 次の操作 |
| --- | --- | ---: | --- |
| 受信待ち | `KotoNext(1, 0, 0)` | 1 | 判定を待つ |
| ゴール | `KotoNext(1, 1, 1)` | 2 | セッションを閉じて `true` を返す |
| セーブ | `KotoNext(1, 1, 0)` | 4 | セッションを閉じて `false` を返す |

転送済みのバイト数はホストが記録します。サーバーでは `koto compile` で各操作を Go のメソッドに直接結び付けることもできます。[フレームの送信例](#メッセージから-go-のメソッドへ)では、生成した `Step` メソッドと `code.hybscloud.com/urex` を組み合わせます。[ホストのランタイムを導入する](AGENTS.md#install-the-host-runtime) · [Go の I/O パッケージ](https://code.hybscloud.com/)

## コーディングエージェントと使う

2 人で解くパズルの門にも、審判と同じプロトコルを使えます。各プレイヤーは自分の選択を送り、返答を待ちます。

コーディングエージェントに、プロジェクトの指示を読んでから `koto guide` を実行するよう伝えます。空のディレクトリから始める場合は、[Koto のガイド](AGENTS.md)をそのままプロジェクトの指示として保存できます。

```sh
koto guide > AGENTS.md
```

ゲームのルールと、結果をどう確かめるかをエージェントに伝えます。

> 2 人で解くパズルを作ってください。プレイヤーはそれぞれ太陽か月のマークを選びます。マークが同じなら門が開き、違えば閉じたままです。2 人の画面に同じ結果が表示されるようにしてください。
>
> まず門とプレイヤーのプログラムを Koto で書いてください。各エンドポイントを個別に検査し、マークの組み合わせ 4 通りについてそれぞれリンクしてください。期待する結果と各プレイヤーが受け取った返答を表にまとめ、食い違いがあれば Koto のソースを修正してください。
>
> 4 通りすべてで期待どおりの結果が得られたら、各エンドポイントを `.kir` にコンパイルし、命令グラフを検証してください。門のコードは Go で、一方のクライアントは TypeScript で、もう一方は WebAssembly で生成してください。小さなテストプログラムを書き、生成したコードで同じ 4 通りを試してください。

次に、ルールを一つ変えてみましょう。

> マークが違うときだけ門が開くようにしてください。同じクライアントでもう一度テストしてください。

今度は一人が太陽、もう一人が月を選ぶと門が開きます。2 人の選択を比べるのは門だけです。エージェントは門の Koto プログラムの式を一つ変更して 4 通りを再び検査し、門の Go コードだけを生成し直します。

## マルチプレイヤーの例

[リポジトリのルート](#ソースからインストールする)に戻り、同じソースからビルドした CLI を使います。PK を続けて蹴る例のほか、[途中で選手のプログラムを更新する例](#ラウンドの途中で選手のプログラムを更新する)や、[15 の参加者をロビーでつなぐ例](#マルチプレイヤーロビーをつなぐ)も試せます。[ツールガイド](tooling.md) · [サンプル一覧](examples/INDEX.md)

### PK を続けて蹴る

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

`repeat` は各ターンのメッセージの順序を定め、`become` はキーパーが選んだ方向を次のターンに引き継ぎます。次のコマンドで書式とキーパーのプログラムを検査してから、3 者をリンクします。

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

キーパーの命令グラフには 4 つの命令があります（`graph_nodes`）。左右それぞれに、方向を送る命令と判定を受け取る命令があります。リンク結果の `period` には、ゴール、セーブ、ゴール、セーブの順に判定が並びます。3 者とも最初の命令に戻るため、[同じ流れを繰り返せます](realization/roles.md#carry-a-decision-into-the-next-turn)。

4 本目のあと、キーパーは再び右に飛ぼうとしていますが、すでに 2 点入っています。[得点数を 4 で割った余りを覚えるキーパー](realization/roles.md#move-to-the-state-reached-by-this-match)に交代するには、この時点と試合開始時を区別する必要があります。この 2 つのプログラムなら、ホストが最初から `koto relocate -history` の生成した表に従っていれば、命令アドレスに加えて 1 ビットだけで区別できます。

[Beacon](examples/beacon/README.md) では、参加中の選手のうち最初に報酬を請求した選手に、審判が `Award` を返します。審判はラウンドが終わるまで勝者を覚えています。勝者がもう一度請求すると `Receipt`、もう一人が請求すると `Refused` が返ります。

### ラウンドの途中で選手のプログラムを更新する

[練習用のキッカー](examples/penalty-kick/practice.koto)は元のプログラムと同じ方向を送り、同じ判定を受け取ります。セーブの場合も常に `true` を返します。`koto relocate` は元のプログラムの命令ごとに、切り替え後も残りの操作と戻り値が変わらないかを調べます。

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

```text
[null,null,2,3,null,null]
```

元のプログラムの命令アドレスを、0 から始まる添字として表を読みます。アドレス 1 ではキッカーが返事を待っています。どちらの判定もあり得るので、表の値は `null` です。ゴールなら添字 2 の値に従って練習用プログラムのアドレス 2 から再開し、セッションを閉じて `true` を返せます。セーブなら `false` を返す必要があるため、添字 4 の値は `null` です。[更新を試す](examples/penalty-kick/README.md#change-a-player-during-a-round) · [再開位置が保証すること](realization/endpoint-ir.md#resume-in-another-layout)

審判は先にキッカーに返答します。キーパーが判定を受け取った時点でキッカーがまだ待っていれば、キッカー宛ての返答はすでにキューに入っています。`koto link -replace` はこの事実を利用できます。Node.js で [3 者の WebAssembly プログラム](examples/penalty-kick/README.md#switch-with-a-queued-verdict)を実行してみます。

```sh
node examples/penalty-kick/queued-verdict.mjs
```

出力の末尾 3 行から、それぞれのキックで使われたキッカーの版と戻り値が分かります。

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

最初の 2 本はどちらもゴールです。違いは、アドレス 1 でホストが何を確認できるかにあります。キーパーが返答を受け取り、審判の報告からキッカーが次に `true` を読むと分かれば、ホストはプログラムを切り替えられます。報告がない場合やセーブの判定がキューにある場合は、元のプログラムを使い続けます。

### マルチプレイヤーロビーをつなぐ

ロビーにいる 8 人がゲームを始めるかどうか投票します。6 つの集計役がそれぞれ二つの票をまとめ、審判が木をたどって結果を全員に返します。ロビーの定義には一部の通信相手だけを指定し、残りは Koto が推論します。`koto link` でメッセージと戻り値を予測し、Go のホストを実行して予測と照合します。[ロビーの定義](examples/lobby/inferred.json) · [審判](examples/lobby/referee/role.koto)

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

`player7` が `false` を投じたため、全 15 エンドポイントが `false` を返します。6 つの集計役はそれぞれ、同じプロセス内の別の Go ワーカーにエンドポイントを引き継ぎます。両方のコマンドで `inferred.json` を [unanimous.json](examples/lobby/unanimous.json) に置き換えると、結果は `all_ready=true` になります。どちらの場合もメッセージは 28 件、引き継ぎは 6 回です。

同じ役のまま、容量に上限のあるキューで票を受け渡すこともできます。キューが満杯なら、ワーカーは送信を保留し、空きができたらその操作を再開します。投票用バッファを解放する前に、ホストはセッションが閉じていて、そのバッファをまだ所有していることを確認します。[有界キューでの通信](examples/lobby/README.md#bounded-session-transport) · [投票用バッファの寿命](examples/lobby/wire/port.go)

有限のプロトコルでは、`koto link -fifo` が全員の処理を完了できる最小の共通キュー容量を求めます。経路ごとに容量を変える場合は `-placements` を使います。[周回するリレー](realization/roles.md#when-everyone-sends-first)では、3 本のキューを同じ容量にすると各 2 スロット必要ですが、2・1・1 の配分でも走り続けられます。[キュー容量の配分](realization/linking.md#buffered-delivery)

### 引き継ぎに必要な情報

[得点を再確認する例](examples/lobby/README.md#choosing-a-referee-at-handoff)では、確認担当は毎回 `inspect` を呼び出します。そのまま最後まで担当するなら、返事を何回受け取ったかは忘れても構いません。ところが、2 人の審判のどちらにも引き継げるようにするには、この回数が重要です。一方の審判は `camera, score` を、もう一方は `camera, camera, score` を繰り返します。

2 つの周期は返事を 6 回受け取るごとにそろいます。Koto は[許可された引き継ぎ経路](examples/lobby/referee/routes.json)から、確認担当には現在値に加えて、返事の回数を 6 で割った余りが必要だと導き出します。[結果の読み方](examples/pure.md#keeping-a-review-ready-for-another-move)

### プレイヤーが出入りするとき

ロビーの例ではメンバーが固定されていました。[ギャラリー](realization/discovery.md)では、Aya と Bo が退場し、Cy が入場します。その間も Pip は同じガイドを希望しています。入れ替わりの前も後も Pip の担当は Grove です。ところが、Cy が先に入ると、一時的に Lantern が担当する可能性があります。

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto が選んだ計画では、Aya の退場が `handoff.wait_for` に、Cy の入場が `handoff.hold` に入ります。Aya が退場したら Cy を入れられます。Bo はいつでも退場できます。`-applied` で[変更を再生する](realization/discovery.md#did-the-host-follow-the-plan)と、ホストが次に適用できる変更が `applied.enabled` に表示されます。

### 1 ターンを双方の記録から再現する

[プレイヤー](examples/ports/player.koto)は `Play(Turn(Scout, true))` を送った後、[コート](examples/ports/court.koto)にバッファを引き渡します。コートの返答は `Scout` です。選んだ手が双方の記録で一致しても、プレイヤーの準備が整っていたかどうかは食い違うことがあります。[呼び出しの記録](realization/ports.md#check-a-running-game)から、メッセージ全体の一致とバッファの受け渡しを検査します。

```sh
koto link -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

各操作は 2 回まで再試行できます。`execution.roles` を見ると、プレイヤーは 7 回、コートは 6 回ポーリングしています。[プレイヤー側の最初の 6 件とコート側の最初の 2 件だけを再生](realization/ports.md#which-call-can-commit-next)してみましょう。コートにはすでにプレイヤーの手が伝わっていますが、プレイヤーはリクエスト 7 が完了するまでバッファを引き渡せません。

リクエストの処理中に別のワーカーが引き継ぐこともあります。[スコアボードの例](realization/ports.md#derive-a-handoff-table)では、`koto trace -updates` が送信側の表を生成し、新しいワーカーに必要な更新を特定します。[通信手段](realization/network.md)はホストが選びます。パイプ、容量に上限のあるセッションキュー、TCP のいずれでも同じ表を使えます。

引き継ぎ前に送った返答が、引き継ぎ後に届くこともあります。[2 人のプレイヤーの例](examples/ports/handoff.md#follow-replies-after-the-cut)では、配信報告の種類ごとに、該当する可能性のあるメッセージを `live.json` に列挙します。`koto handoff -monitor monitor.go live.json` を実行すると、引き継ぎ前の返答のうち、まだ届く可能性のあるものを追跡する Go のモニターが生成されます。

## エンドポイントをホストに接続する

エンドポイントは次に行う操作を指定します。ホストは I/O を実行し、結果を返します。たとえば、エンドポイントがバッファの解放を求めると、ホストはそのバッファを使う可能性のあるリクエストが残っているかを確認します。

以下の例は[リポジトリのルート](#ソースからインストールする)で実行します。[メモリ上で動くホスト](#プログラムを検査する)、[記録した通信の再生](#実行トレースを検査する)、[`urex` を使う TCP 送信プログラム](#urex-で送信側を動かす)のいずれからでも試せます。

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

ここで `?Unit` はデータを伴わない確認応答の受信を表します。`close` の後もエンドポイントは `payload` を所有しているため、結果を返す前にバッファを解放する必要があります。

ホストを選ぶ前に、先ほどのプログラムを検査できます。Koto は検査した操作の数と、値を返す時点でエンドポイントが何を所有しているかを表示します。

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions; 0 residual resources; session present: false
```

セッション宣言の働きは、ファイルをコピーして `send true;` を `send ();` に変えると確かめられます。コピーに対して `koto check` を実行すると、変更した行に `expected send Bool` と表示されます。`()` は `Unit` 型の値です。

### コンパイルして実行する

[バインディングファイル](examples/compiler/host.json)で、各操作を[メモリ上で動く Go ホスト](examples/compiler/exchange/host.go)のメソッドに対応付けます。次のコマンドで、サンプルの Go ファイル、Lean の証明書、検証に使う入力を記録した JSON ファイルを再生成します。続いて元のソースとホストに照らして生成コードを検証し、サンプルを実行します。

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

[Go のテスト](examples/compiler/exchange/exchange_test.go)で期待する出力は `true [1 2 3 4]` です。エンドポイントの戻り値は `true` です。ホストは送信を `1`、受信を `2`、セッションの終了を `3`、バッファの解放を `4` と記録します。[コンパイラとホストの契約](compiler.md)

このメモリ内ホストでは、テストに使った Go ツールチェーンでコンパイルすると、`Step` の生成版と手書き版で、命令バイト列と再配置情報が一致します。生成した状態機械はヒープにメモリを確保することなく 4 つの操作を完了します。[Go での比較を再現する](examples/compiler/README.md#reproduce-cost-checks)

### 実行トレースを検査する

メモリ内で動くホストは各操作にすぐ応答します。ソケットの場合、メッセージを受け取るまでに何度かポーリングすることがあります。エコーの例には `.koto` のソース、移植可能な `.kir` の命令グラフ、ホストが返した応答の記録がそろっています。グラフを検査し、記録された応答を再生すると、エンドポイントがどの値を送り返したかを確かめられます。[エコーのソース](examples/branching/echo.koto) · [移植可能な IR](examples/branching/echo.kir) · [イベントの記録](examples/branching/trace.json)

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

最初の受信は `wouldBlock` で、仮の値として `true` が入っています。次の受信で `false` が確定するため、エンドポイントはその値を送り返し、戻り値も `false` になります。対応する要求の最終完了通知が届くまで、バッファは貸し出されたままです。JSON レポートの `execution.source_done` はエンドポイントの終了を、`execution.requests_drained` はすべての I/O 要求の完了を表します。

トレースをコピーし、最後の完了通知にある `"more": false` を `"more": true` に変更します。要求がまだバッファを使用中なので、Koto は `release payload` を拒否します。[トレースの形式と貸し出しの検査](realization/execution.md)

### メッセージから Go のメソッドへ

PK の判定は 1 ビットで表せます。選手が判定を受け取った時点でも、I/O ランタイムがサーバーの送信バッファを使用している場合があります。そのため、[送信側](examples/framed/send.koto)では出力を閉じる操作とバッファを解放する操作を分けて記述します。

```text
resource buffer payload;
session !Bool.end;
send true;
close;
release payload;
return true;
```

`koto ir` は 4 つの命令を生成します。`koto compile` は[バインディング](examples/framed/host.json)に従って `Step` メソッドを生成します。このメソッドは [Go ホスト](examples/framed/host.go)のメソッドを直接呼び出し、`(progress, result, done, err)` を返します。ホストは 3 つの I/O 操作を `urex` で実装します。

| アドレス | `send.kir` の命令 | Go の呼び出しと戻り値 | `urex` のメソッド |
| ---: | --- | --- | --- |
| 0 | `["send",true,1]` | `host.SendBool(true)` | `Framed.TrySend` |
| 1 | `["close",2]` | `host.CloseOutput()` | `Framed.End` |
| 2 | `["release",0,3]` | `host.ReleasePayload()` | `Receipt.Return` |
| 3 | `["return",true]` | `return 0, true, true, nil` | — |

`Framed.TrySend` はフレームを受け付けると受領票を返します。出力を閉じると新たな送信はできなくなります。ホストは受領票を使ってバッファを解放できるかどうかを確認します。

`["release",0,3]` では、`0` は最初のリソース `payload` を、`3` は解放に成功したときの移動先を指します。`Receipt.Return` が `ErrWouldBlock` を返すと、`Step` はアドレス 2 にとどまります。次の呼び出しでは、判定を再送せずに解放だけを再試行します。解放に成功すると、その呼び出しで `done` が真になり、結果として `true` が返ります。

### urex で送信側を動かす

この時間差を観察するため、[テスト用ホスト](examples/framed/send_test.go)は 1 ビットで表せる判定 `true` をあえて 8,193 バイトに符号化します。最初の 8,192 バイトで一つ目のブロックが埋まり、最後の 1 バイトだけが二つ目に入ります。これでランタイムが最後の完了通知を処理する直前にテストを一時停止できます。

`io_uring` を有効にした Linux 6.18 以降で、リポジトリのルートから次のコマンドを実行します。標準の Go で動作し、データ競合の検出には C コンパイラが必要です。Atomix Go も選べます。

[サンプルモジュール](examples/framed/go.mod)の一時コピーで `send.kir` をコンパイルし、生成された Go コードをグラフとホストに照らして検証します。続いて TCP ループバック接続を使い、生成した送信側と手書きの実装を比較します。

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

受信側が 8,193 バイトをすべて読み終えても、`Receipt.Return` はまだ `ErrWouldBlock` を返します。元の I/O 所有者に引き続きアクセスできれば、別のワーカーがアドレス 2 から処理を引き継げます。ランタイムがバッファを解放すると、次の `Step` で受領票を `urex` に返却し、`true` を返して終了します。受信側に届くフレームは一つだけです。[TCP フレームの送信例](examples/framed/README.md) · [引き継ぎのテスト](examples/framed/send_test.go)

## 仕様を読む

逐次処理と分岐からなる有限のエンドポイントでは、同じ応答に対してソースと命令グラフが同じ操作を提示し、同じ値を返すことを Lean が検査します。[繰り返し動作するロール](realization/roles.md#checking-a-cycle)では、任意の有限回のポーリングについて両者の一致を検査します。

ホストは各参加者の実行をスケジュールし、I/O を実行して、貸し出し中のリソースを管理します。ポーリング回数の上限はホストが許す再試行回数によって決まります。実時間での期限を保証するには、各ポーリングにかかる時間と、各参加者が実行を待つ時間にも上限が必要です。

エンドポイントの新しいバージョンは検査済みの命令から実行を再開でき、未完了の I/O は引き続き元の所有者が処理します。各実行レーンのイベント列が決まっていれば、ホストが共有バッファを解放するために各レーンがどこまで進む必要があるかを Koto が導出できます。

リポジトリのルートで `koto-validate -timeout 2h` を実行すると、配布用のソース一式を検査できます。以下の文書では、言語設計の全体像と、証明済みの性質およびその前提を説明しています。

| 項目 | 関連資料 |
| --- | --- |
| 言語 | [言語の概要](KOTO.md) · [カーネル](kernel.md) · [記法](notation.md) · [証明と前提](correspondence.md) |
| 実行 | [引き継ぎと I/O の管理](realization/execution.md#worker-retries-at-a-surviving-custodian) · [解放順序](realization/retirement.md) · [受領証の検査](realization/causality.md) |
| コード生成 | [出力先と実行方式](realization/endpoint-ir.md) · [補助関数からホストを直接呼び出す例](examples/pure.md#native-calls) |
| 検査と制約 | [検証手順](validation.md) · [ポーリング回数の上限](realization/progress.md) · [アーキテクチャ](architecture.md) · [証明義務](metatheory/properties.md) · [リポジトリ索引](INDEX.md) |

## ライセンス

[MIT ライセンス](LICENSE)。© 2026 Robin He および [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
