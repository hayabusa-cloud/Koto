# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![ベンチマーク](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go テストのカバレッジレポート](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![コマンドリファレンス](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | **日本語** | [Français](README.fr.md)

マルチプレイヤーゲームの通信プロトコルを Go、C#、C++17、TypeScript、WebAssembly 向けにコンパイルします。

## 概要

Koto は、マルチプレイヤーゲームの参加者同士がどのように通信するかを記述し、検査するための言語とコンパイラです。

サッカーの [PK の例](#2-人で行う-pk)では、審判がゴールの成否を真偽値で両選手に伝えます。キッカーが左に蹴り、キーパーも左に飛んだとします。結果はセーブです。キッカーに「ゴール」、キーパーに「セーブ」と表示された場合、返信の型はどちらも正しいのに、一方の判定は間違っています。

Koto では、参加者ごとに「エンドポイント」と呼ばれる小さなプログラムを書きます。そこに、その参加者が送受信するメッセージと所有するリソースを記述します。ゴールの判定ルールを書くのは審判のエンドポイントだけです。

`koto check` は一つのエンドポイントが送受信するメッセージの型と順序を検査します。両選手に異なる判定を伝える審判のプログラムも、この検査には通ります。`koto link` で三つのエンドポイントを一緒に実行すれば、ネットワーク処理を書く前に[両選手への返信](#両選手の判定を照合する)を期待した結果と照合できます。[コーディングエージェント](#コーディングエージェントと使う)は審判のプログラムだけを修正し、選手のプログラムを変えずに同じ PK を再現できます。

これらのエンドポイントが型付き中間表現（IR）となり、Koto はそこから[サーバーとクライアントのコードを生成](#サーバーとクライアントのコードを生成する)します。[Go のサービスの例](#go-のサービスと二つのクライアントを生成する)では、TypeScript と WebAssembly のクライアントが、[code.hybscloud.com](https://code.hybscloud.com/) の I/O ランタイム `urex` 上で動く Go のサーバーに接続します。

[インストール](#インストール) · [最初の PK](#2-人で行う-pk) · [コード生成](#サーバーとクライアントのコードを生成する) · [コーディングエージェント](#コーディングエージェントと使う) · [Go のサービス](#go-のサービスと二つのクライアントを生成する) · [Go の I/O](#エンドポイントをホストに接続する) · [マルチプレイヤーの例](#マルチプレイヤーの例) · [対応環境](#対応環境) · [言語仕様](#仕様を読む)

## インストール

Go 1.27 以降と [elan](https://lean-lang.org/install/) をインストールしてください。Koto がプログラムごとに生成する証明書の検査には Lean を使います。以下の二つのインストール方法では、それぞれ対応する Lean のバージョンを選ぶ手順も示します。Go の実行ファイルの出力先（`GOBIN`、既定では `$(go env GOPATH)/bin`）を `PATH` に追加してください。

### CLI のみ

リポジトリをクローンせずに PK を試すには、空のディレクトリで公開版の CLI をインストールします。すべての例を試す場合は、サンプルと同じ版の [ソースからインストール](#ソースからインストールする)してください。

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
GOWORK=off go install code.hybscloud.com/koto/cmd/koto
koto guide
```

`koto guide` が表示する `elan toolchain install` コマンドを実行してから、`koto doctor` で必要なツールが使えることを確認します。ソースからのビルドは省略して、[最初の PK](#2-人で行う-pk) に進めます。

### ソースからインストールする

[コーディングエージェントを使う演習](#コーディングエージェントと使う)、[Go のサービス](#go-のサービスと二つのクライアントを生成する)、[マルチプレイヤーの例](#マルチプレイヤーの例)を試すには、リポジトリのルートで次のコマンドを実行します。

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

キッカーは蹴る方向を、キーパーは飛ぶ方向を選び、左なら `true`、右なら `false` を審判に送ります。方向が違えば審判は両選手に `true`（ゴール）を、同じなら `false`（セーブ）を返します。

### 1 人分のプログラムを検査する

まずは[審判](examples/penalty-kick/referee.koto)から始めます。新しいディレクトリに次のプログラムを `referee.koto` として保存してください。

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

1 行目のセッション宣言を左から読みます。`?Bool` は真偽値を一つ受け取り、`!Bool` は真偽値を一つ送ることを表します。`end` に達するとセッションを閉じられます。両選手への返信と審判の戻り値は、どれも `shotLeft != diveLeft` という一つの式で決まります。

選手のプログラムを書く前に、審判だけを検査します。末尾の `-` は標準入力からプログラムを読み込む指定です。`-json` を付けると[構造化されたレポート](tooling.md#machine-readable-results)を取得できます。

```sh
koto check -timeout 30m -json - < referee.koto
```

レポートの `result_type` は `Bool`、`residual.HasSession` は `false` です。審判はセッションを閉じて判定を返します。`required_bindings` にはホストが実装する三つの操作（`recv.bool`、`send.bool`、`close`）が並びます。

何度も書き直すときは、シェルで `export LAKE_ARTIFACT_CACHE=true` を実行すると、Lake がコンパイル済みの証明ライブラリを再利用できます。各版の証明書は、その都度 Lean が検査します。

### ゴールとセーブを試す

どちらの選手も方向を送り、審判から受け取った判定をそのまま返します。まず、左を選ぶプログラムを `left.koto` として保存します。

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

キッカーは左に蹴ります。キーパー用にプログラムをコピーし、右に飛ぶように送信する値を変えます。

```sh
sed 's/send true;/send false;/' left.koto > right.koto
```

3 人の役割と通信相手を `round.json` に保存します。

```json
{
  "format": "koto/link/1",
  "roles": [
    {"name": "referee", "source": "referee.koto", "peers": ["striker", null, "striker", null]},
    {"name": "striker", "source": "left.koto"},
    {"name": "keeper", "source": "right.koto"}
  ]
}
```

`peers` には、審判がメッセージをやり取りする順に相手を指定します。審判はキッカーの選択を先に受け取り、判定もキッカーに先に伝えます。両選手とも送信と受信は 1 回ずつなので、Koto は [二つの `null` がどちらもキーパーを指すと推論](realization/linking.md#which-peers-follow-from-the-declarations)できます。[PK のガイド](examples/penalty-kick/README.md)では、相手の割り当てが 2 通りある場合の動作も確認できます。

`koto link` を実行するとゴールになります。次にキーパーにもキッカーと同じプログラムを使わせると、両者とも左を選ぶのでセーブになります。

```sh
koto link round.json
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link save.json
```

### 両選手の判定を照合する

冒頭の食い違いを再現してみましょう。審判のプログラムをコピーし、5 行目の `send goal;` を `send true;` に書き換えて、先ほどセーブになった PK を再現します。変わるのはキッカーへの返信だけです。

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]koto/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

各リンク結果の `messages` の末尾 2 件が審判からの返信です。それぞれの `value.Bool` と、`participants` にある審判の `value.Bool` を比べてください。

| 構成 | キーパーの方向 | キッカーへの返答 | キーパーへの返答 | 審判の戻り値 |
| --- | --- | --- | --- | --- |
| `round.json` | 右 | `true` | `true` | `true` |
| `save.json` | 左 | `false` | `false` | `false` |
| `split.json` | 左 | `true` | `false` | `false` |

3 回ともプロトコルの検査に通りますが、`split.json` で「ゴール」と表示されるのはキッカーの画面だけです。[判定のテスト](examples/penalty-kick/round_test.go)では、両選手が選ぶ方向の組み合わせ全 4 通りについて、二つの返信と 3 人の戻り値がすべて `shotLeft != diveLeft` に一致するかを調べます。

## サーバーとクライアントのコードを生成する

| 入力 | コマンド | 生成されるコード |
| --- | --- | --- |
| 単独のエンドポイント | `koto target` | ホストが操作を一つずつ進めるエンドポイント |
| リンク済みの `protocol` の役割 | `koto link -protocol -role` | [ホストが報告した通信相手を照合するエンドポイント](#go-のサービスと二つのクライアントを生成する) |
| `urex` で動かすリンク済みの役割 | `-transport framed` または `-transport stream` を追加 | 通常は Go のコマンド、`-package` を指定するとインポート可能な Go パッケージ |
| I/O メソッドを持つ Go のホスト | `koto compile` | 各メソッドを直接呼び出す [`Step` メソッド](#メッセージから-go-のメソッドへ) |

### 移植可能なエンドポイントを書き出す

`koto target -o striker.ts left.koto` を実行すると、ソースから直接クライアントを生成できます。複数のターゲットで同じ命令グラフを使う場合は、`koto ir` で保存しておきます。各 `.kir` ファイルは対応する Lean の証明書と一緒に保管してください。審判の場合は `referee.kir` と `referee.kir.proof.lean` です。

元の審判とキッカーのプログラムに戻ります。次のコマンドで両方のグラフを書き出し、`-check` で保存したファイルと再生成した結果を照合します。`koto target` は出力ファイルの拡張子から、生成する言語やバイナリ形式を決めます。

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto

koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
koto target -check -o striker.wasm striker.kir
```

`koto target -check` には生成時と同じ入力を渡します。ここでは `striker.kir` から `striker.wasm` を生成したので、証明書はこのグラフを検査します。`left.koto` から直接生成すると、[コードが同じでも証明書は異なります](realization/endpoint-ir.md#project-to-a-host-driven-target)。

| 出力先 | 生成コードの使い方 |
| --- | --- |
| Go サーバー | `referee.go` は `endpoint` パッケージを定義します。`go build` でコンパイルを確認します。I/O ループはサーバー側で用意します。 |
| ブラウザー | `striker.wasm` を直接読み込むか、`striker.ts` から生成した JavaScript をインポートします。シュートの方向を送り、審判の応答をキッカーのプログラムに渡し、戻り値に応じて判定を表示します。 |
| [ネイティブクライアント](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | 出力ファイルの拡張子に `.cs` を指定すると C# のソースを、`.hpp` を指定すると C++17 のヘッダーを生成します。 |

このグラフから生成したコードは、どの出力先でも[同じ 2 つの関数](realization/endpoint-ir.md#project-to-a-host-driven-target)を提供します。ホストはアドレス 0 から始め、`KotoOffer(pc)` で次の操作または戻り値を読みます。I/O を試みるたびに `KotoNext(pc, committed, received)` で次のアドレスを求めます。

アドレス 1 でキッカーは判定を待っています。`received` が 0 の場合、判定がまだ届いていないのか、セーブと判定されたのかは、`committed` の 1 ビットで区別できます。

| 受信結果 | 呼び出し | 次のアドレス | 次の操作 |
| --- | --- | ---: | --- |
| 受信待ち | `KotoNext(1, 0, 0)` | 1 | 判定を待つ |
| ゴール | `KotoNext(1, 1, 1)` | 2 | セッションを閉じて `true` を返す |
| セーブ | `KotoNext(1, 1, 0)` | 4 | セッションを閉じて `false` を返す |

表の 3 通りの呼び出しを Node.js 24 で試すと、`1 2 4` と表示されます。

```sh
node --input-type=module <<'JS'
import { readFile } from 'node:fs/promises'
const { instance } = await WebAssembly.instantiate(await readFile('striker.wasm'))
const { KotoNext } = instance.exports
console.log(KotoNext(1, 0, 0), KotoNext(1, 1, 1), KotoNext(1, 1, 0))
JS
```

キッカーに必要なのは受信が完了したかどうかと、受け取った値だけです。接続の選択と転送済みのバイト数の管理はホストが担います。

## コーディングエージェントと使う

2 人で解くパズルを作るとします。それぞれが太陽か月を選び、門が開くかどうかを見届けます。プレイヤーは真偽値を一つ送って一つ受け取るだけなので、PK の選手のプログラムをそのまま使えます。

プレイヤーのプログラム [`left.koto`](examples/penalty-kick/left.koto) と [`right.koto`](examples/penalty-kick/right.koto) をエージェントに渡します。プロジェクトの指示を読んでから `koto guide` を実行し、[エンドポイントの検査、リンク、コンパイルの手順](AGENTS.md)を確認するように伝えます。

新しいプロジェクトにまだ `AGENTS.md` がなければ、次のコマンドでガイドを保存できます。

```sh
koto guide > AGENTS.md
```

まず、プレイヤーにどのような結果を見せたいかを伝えます。

> 2 人のプレイヤーがそれぞれ太陽（`left.koto`）か月（`right.koto`）を選びます。マークが一致したときだけ門を開けてください。同じ判定結果を 2 人に送り、門のプログラムの戻り値にもしてください。門が開く場合は `true`、閉じたままなら `false` を使います。
>
> まず `gate.koto` を書き、`koto check -json gate.koto` で検査してください。マークの組み合わせ全 4 通りについて、門と 2 人のプレイヤーをリンクしてください。両者への返信と三つの戻り値がルールどおりかを確かめ、食い違いがあれば Koto のソースを修正してください。
>
> `.kir` グラフを書き出して検査してください。門のコードは Go で、クライアントは一方を TypeScript、もう一方を WebAssembly で生成してください。各クライアントで太陽と月の両方をコンパイルし、生成したコードで全 4 通りを再現してください。

次に、二つ目の部屋を作ります。

> マークが違うときだけ門を開けてください。両方のクライアントはそのままで、4 通りのテストをやり直してください。

判定を変えるのは 1 行だけです。

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

プレイヤーは引き続き、選択を送って返事を表示するだけです。エージェントは生成済みのクライアントのコードを読み込まずに[門のルール](examples/penalty-kick/gate.koto)を変更できます。新しい門を保存済みのプレイヤーのグラフとリンクし、4 通りの結果を確かめてから、Go のエンドポイントだけを生成し直します。

Node.js 24 をインストールし、`koto` にパスを通してから、リポジトリのルートで [二つの部屋のパズル](examples/penalty-kick/gate.md)を実行します。

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

同じ TypeScript と WebAssembly のクライアントが、各部屋の Go プログラムとやり取りします。2 人とも太陽を選んだときの出力は、最初の部屋では `first sun sun open`、次の部屋では `second sun sun closed` です。メッセージの型は同じでも、4 通りすべてで結果が逆になります。

## Go のサービスと二つのクライアントを生成する

門のパズルでは、2 人の位置を入れ替えても結果は変わりません。次のゲームでは、座席によって勝者が変わります。Ada と Bo が最後のアイテムを取り合い、[テーブル](examples/framed/testdata/award/table.koto)は北の席を優先します。この[座席の割り当て](examples/framed/testdata/award/round.json)では北が Ada、南が Bo なので、Bo の要求が先に届いてもアイテムは Ada のものです。

この設定から、[インポートして使える Go のサービス](realization/ports.md#run-a-role-inside-a-go-service)と[二つのクライアント用エンドポイント](realization/ports.md#portable-linked-endpoints)を生成します。サービスは `urex.Framed` を使い、クライアントの通信は各ホストが受け持ちます。Linux 上で、[リポジトリのルート](#ソースからインストールする)から次のコマンドを実行します。

```sh
export LAKE_ARTIFACT_CACHE=true
out=$(mktemp -d)
cp examples/framed/go.mod examples/framed/go.sum "$out/"
round=examples/framed/testdata/award/round.json
mkdir "$out/award"
koto link -timeout 30m -protocol -role table -transport framed -package award -o "$out/award/table.go" "$round"
koto link -protocol -role north -o "$out/north.ts" "$round"
koto link -protocol -role south -o "$out/south.wasm" "$round"
koto link -protocol -role south -check -o "$out/south.wasm" "$round"
GOWORK=off go -C "$out" build ./award
```

### 返信の送信元を確かめる

Ada のクライアントがテーブルからの返信を待っている間、`KotoPeer()` はテーブルの役割番号 `1` を返します。ホストは要求に対応する命令位置を記録し、接続から実際の送信者を特定します。同じシェルで Node.js 24 を使い、同じ勝者を伝える返信が 3 回届く状況を試します。

```sh
(cd "$out" && node --input-type=module <<'JS'
import { Endpoint } from './north.ts'

const north = new Endpoint()
const table = 1, south = 3
const wonByAda = 1

const send = north.KotoPosition()
north.KotoCommit(table, 0)
const receive = north.KotoPosition()

console.log(north.KotoCommitAt(send, table, wonByAda))
console.log(north.KotoCommitAt(receive, south, wonByAda))
console.log(north.KotoCommitAt(receive, table, wonByAda))
JS
)
```

最初の返信は前の命令に対するもので、2 回目の送信元は南の席（役割番号 `3`）です。どちらも `KotoCommitAt` は `0` を返し、クライアントは待機を続けます。3 回目は送信元がテーブルで、待っていた要求にも一致するので、戻り値は `1` となり、クライアントは次の命令に進みます。

### 失われた返信を届ける

テーブルが勝者を決めた後、最初の返信が失われたとします。I/O ランタイムはまだ送信バッファを使用中です。後任のワーカーは、アイテムを二重に配ることなく元の判定を届ける必要があります。

`koto link` は、それまでの呼び出しと配信の記録から[残りの処理の実行順序と必要なバッファスロットの最小数](realization/ports.md#plan-a-route-change)を求めます。このラウンドでは 2 つ必要です。一方は元のフレームを保持します。もう一方で Bo に返信し、その後、同じスロットを使って Ada に再送します。

[実行例](examples/framed/README.md#retry-an-award-on-a-new-route)では、Go サーバーと TypeScript、WebAssembly のクライアントがこの順序で処理を進めます。Node.js 24 と [Linux の I/O 環境](examples/framed/README.md#run)が必要です。

```sh
sh examples/framed/award.sh
```

両方のクライアントが Ada の勝利を報告します。席を入れ替えると、どちらも Bo の勝利を報告します。いずれの場合も、元の I/O 所有者は最後の完了通知を処理してから最初のバッファを返却します。

すべてを Go で動かすには `sh examples/framed/native.sh` を実行し、[テーブルと 2 人のプレイヤーのプログラムを生成](examples/framed/README.md#generate-the-table-and-both-players)します。フレーム単位の通信とバイトストリームで同じラウンドを 1 回ずつプレーします。

## エンドポイントをホストに接続する

ここまでの例では、ホストが I/O を担当してきました。移植可能なエンドポイントを使うときは、ホストが `KotoOffer` で次の操作を読み取ります。Go ではコンパイル時に各操作をホストのメソッドに対応付けることもできます。生成された `Step` はそれらのメソッドを直接呼び出します。

以下の例は[リポジトリのルート](#ソースからインストールする)で実行します。[メモリ上で動くホスト](#プログラムを検査する)、[記録した通信の再生](#実行トレースを検査する)、[`urex` を使う TCP 送信プログラム](#urex-で送信側を動かす)のいずれからでも試せます。

[ホストのランタイムをインストールする](AGENTS.md#install-the-host-runtime) · [Go の I/O パッケージ](https://code.hybscloud.com/)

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
GOWORK=off koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

[Go のテスト](examples/compiler/exchange/exchange_test.go)で期待する出力は `true [1 2 3 4]` です。エンドポイントの戻り値は `true` です。ホストは送信を `1`、受信を `2`、セッションの終了を `3`、バッファの解放を `4` と記録します。[コンパイラとホストの契約](compiler.md)

このメモリ内ホストでは、テストに使った Go ツールチェーンでコンパイルすると、`Step` の生成版と手書き版で、命令バイト列と再配置情報が一致します。生成した状態機械はヒープにメモリを確保することなく 4 つの操作を完了します。[Go での比較を再現する](examples/compiler/README.md#reproduce-cost-checks)

### 実行トレースを検査する

メモリ上のホストはすぐに応答します。ソケットでは、一つのメッセージを受信するのに何度かポーリングが必要な場合があります。[エコープログラム](examples/branching/echo.koto)の[移植可能な命令グラフ](examples/branching/echo.kir)を検査し、[記録した応答](examples/branching/trace.json)を再生して、どの値が送り返されるかを確かめます。

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

最初のポーリングは `wouldBlock` を返すため、エンドポイントは仮の値 `true` を無視します。次のポーリングで `false` を受信し、その値を相手に送り返して戻り値にも使います。

[レポート](realization/execution.md#acceptance-and-output)では、エンドポイントが値を返したかどうかを `execution.source_done` に、受け付けた I/O 要求がすべて完了したかどうかを `execution.requests_drained` に記録します。この例ではどちらも `true` です。

トレースをコピーし、最後の完了通知の `"more": false` を `"more": true` に変えて再生します。リクエスト 7 にバッファを貸し出したままなので、Koto は `release payload` を拒否します。[トレースの形式と貸し出しの検査](realization/execution.md)

### メッセージから Go のメソッドへ

実際の接続でも、選手が判定を読み終えた時点でランタイムがまだ送信バッファを使っていることがあります。[送信側](examples/framed/send.koto)はホストがフレームを受け付けたら出力を閉じ、バッファは後で解放できます。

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

この待ち時間を観察できるように、[テスト用ホスト](examples/framed/host.go)は値が `1` のバイトを 8,193 個並べて `true` を表します。最後の 1 バイトだけが次のブロックに入るため、[テスト](examples/framed/send_test.go)では受信側が判定を読み終えてからランタイムが最後の完了通知を処理するまでの間に、実行を一時停止できます。

`io_uring` を有効にした Linux 6.18 以降で、生成版と手書き版の送信処理を TCP ループバックで比較します。競合検出には C コンパイラが必要です。[命令グラフから送信側をビルドして検証する](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramedSend$' -v .
```

受信側が 8,193 バイトをすべて読み終えても、`Receipt.Return` はまだ `ErrWouldBlock` を返します。元の I/O 所有者に引き続きアクセスできれば、別のワーカーがアドレス 2 から処理を引き継げます。ランタイムがバッファを解放すると、次の `Step` で受領票を `urex` に返却し、`true` を返して終了します。受信側に届くフレームは一つだけです。[TCP フレームの送信例](examples/framed/README.md) · [引き継ぎのテスト](examples/framed/send_test.go)

## マルチプレイヤーの例

試合が次のラウンドに進むとき、新しいプレイヤーが参加するとき、ワーカーが交代するときに何を検査できるかを見ていきます。以下の例は、同じソースからビルドした CLI を使い、[リポジトリのルート](#ソースからインストールする)から実行してください。[ツールガイド](tooling.md) · [サンプル一覧](examples/INDEX.md)

| 目的 | 例 |
| --- | --- |
| ゲームを続ける | [PK を続けて蹴る](#pk-を続けて蹴る) · [キッカーのプログラムを切り替える](#ラウンドの途中で選手のプログラムを更新する) |
| ロビーを管理する | [15 の参加者をつなぐ](#マルチプレイヤーロビーをつなぐ) · [入退室の順序を決める](#プレイヤーが出入りするとき) |
| 限られた情報で判断する | [得点の確認を引き継ぐ](#引き継ぎに必要な情報) · [安全な出口を選ぶ](#1-ビットの情報で出口を選ぶ) |
| メッセージを追う | [1 ターンを再現する](#1-ターンを双方の記録から再現する) · [失われた返信を届ける](#失われた返信を届ける) · [TCP で送信する](#urex-で送信側を動かす) |

### PK を続けて蹴る

最初の PK の例に戻り、今度は [PK 戦](realization/roles.md#carry-a-decision-into-the-next-turn)を試します。[キーパー](examples/penalty-kick/series/keeper.koto)はゴールの後に、[キッカー](examples/penalty-kick/series/striker.koto)はセーブの後に方向を変えます。キーパーの `repeat` セッションでは、`become` が次に飛ぶ方向を次のターンに引き継ぎます。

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

キーパーのプログラムを検査してから 3 人をリンクし、PK 戦がどのように繰り返されるかを確認します。

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

リンク結果の `period` にはゴールとセーブが交互に 4 本並びます。3 人とも最初の命令に戻ります。

4 本目のあと、キーパーは再び右に飛ぼうとしていますが、すでに 2 点入っています。[得点数を 4 で割った余りを覚えるキーパー](realization/roles.md#move-to-the-state-reached-by-this-match)に交代するには、この時点と試合開始時を区別する必要があります。この 2 つのプログラムなら、ホストが最初から `koto relocate -history` の生成した表に従っていれば、命令アドレスに加えて 1 ビットだけで区別できます。

[Beacon](examples/beacon/README.md) では、参加中の選手のうち最初に報酬を請求した選手に、審判が `Award` を返します。審判はラウンドが終わるまで勝者を覚えています。勝者がもう一度請求すると `Receipt`、もう一人が請求すると `Refused` が返ります。

### ラウンドの途中で選手のプログラムを更新する

1 本の PK の途中でプログラムを切り替える場合も考えてみましょう。[元のキッカー](#サーバーとクライアントのコードを生成する)も[練習用のキッカー](examples/penalty-kick/practice.koto)も同じ方向に蹴りますが、練習用はセーブされても必ず `true` を返します。どの時点なら結果を変えずに交代できるでしょうか。

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

[再開位置の表](realization/endpoint-ir.md#resume-in-another-layout)は `[null,null,2,3,null,null]` です。アドレス 2 と 3 ではすでにゴールが確定しているので、練習用のプログラムが[同じアドレスから再開](examples/penalty-kick/README.md#change-a-player-during-a-round)できます。`null` は、手元のプログラムだけでは交代してよいと判断できないことを示します。

アドレス 1 ではキッカーはまだ返信を待っています。ゴールの判定がすでにキューにあると審判が報告すれば、`koto link -replace` はこの時点で交代できると判断できます。Node.js で [WebAssembly の例](examples/penalty-kick/README.md#switch-with-a-queued-verdict)を実行します。

```sh
node examples/penalty-kick/queued-verdict.mjs
```

出力の末尾 3 行から、それぞれのキックで使われたキッカーの版と戻り値が分かります。

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

最初の 2 本はいずれもゴールです。交代に必要な報告があるのは 1 本目だけです。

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

### プレイヤーが出入りするとき

ロビーの例ではメンバーが固定されていました。[ギャラリー](realization/discovery.md)では、Aya と Bo が退場し、Cy が入場します。その間も Pip は同じガイドを希望しています。入れ替わりの前も後も Pip の担当は Grove です。ところが、Cy が先に入ると、一時的に Lantern が担当する可能性があります。

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto が選んだ計画では、Aya の退場が `handoff.wait_for` に、Cy の入場が `handoff.hold` に入ります。Aya が退場したら Cy を入れられます。Bo はいつでも退場できます。`-applied` で[変更を再生する](realization/discovery.md#did-the-host-follow-the-plan)と、ホストが次に適用できる変更が `applied.enabled` に表示されます。

### 引き継ぎに必要な情報

どの情報を残す必要があるかは、次に誰が引き継ぐかによって変わります。[得点を再確認する例](examples/lobby/README.md#choosing-a-referee-at-handoff)では、確認担当は毎回 `inspect` を呼び出します。そのまま担当を続けるなら、応答の回数を覚えておく必要はありません。ところが、2 人の審判のどちらにも引き継げるようにするには、この回数が重要です。一方の審判は `camera, score` を、もう一方は `camera, camera, score` を繰り返します。

二つの周期は応答を 6 回受け取るごとにそろいます。Koto は[許可された引き継ぎ経路](examples/lobby/referee/routes.json)から、確認担当が現在値に加えて応答回数を 6 で割った余りを保持する必要があると判断します。[結果の読み方](examples/pure.md#keeping-a-review-ready-for-another-move)

### 1 ビットの情報で出口を選ぶ

3 つの出口のうち 1 つが閉まっています。プレイヤーにわかるのは、東の出口が閉まっているかどうかだけです。東が開いていれば、北と西のどちらが閉まっていても確実に通れるのは東だけです。東が閉まっていれば、北と西はどちらも通れます。[プレイヤー](examples/ports/exit.koto)は `choose` を使い、確実に通れる出口のうち、`East | North | West` の宣言順で最も早いものを選びます。

```sh
koto check examples/ports/exit.koto
koto trace -events examples/ports/exit-closed.json examples/ports/exit.koto
```

[記録したターン](examples/ports/exit-closed.json)では東が閉まっています。最初の送信は `wouldBlock` を返します。ワーカー 1 が処理を引き継ぎ、`North` を送ります。出口の番号は 0 から始まるので、レポートには `"returned": 1` と表示されます。[送信する値を `West` に変えてみましょう](realization/ports.md#choose-from-one-observation)。

### 1 ターンを双方の記録から再現する

[プレイヤー](examples/ports/player.koto)は `Play(Turn(Scout, true))` を送り、[コート](examples/ports/court.koto)にバッファを引き渡します。コートの返答 `Scout` からは、手は確認できてもプレイヤーの準備ができていたかはわかりません。[記録した呼び出し](realization/ports.md#check-a-running-game)を再生して、両方のフィールドとバッファの所有権の移動を確認します。

```sh
koto link -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

各操作は 2 回まで再試行できます。`execution.roles` を見ると、プレイヤーは 7 回、コートは 6 回ポーリングしています。[プレイヤー側の最初の 6 件とコート側の最初の 2 件だけを再生](realization/ports.md#which-call-can-commit-next)してみましょう。コートにはすでにプレイヤーの手が伝わっていますが、プレイヤーはリクエスト 7 が完了するまでバッファを引き渡せません。

リクエストの処理中に別のワーカーが引き継ぐこともあります。[スコアボードの例](realization/ports.md#derive-a-handoff-table)では、`koto trace -updates` が送信側の表を生成し、新しいワーカーに必要な更新を特定します。[通信手段](realization/network.md)はホストが選びます。パイプ、容量に上限のあるセッションキュー、TCP のいずれでも同じ表を使えます。

引き継ぎ前に送った返答が、引き継ぎ後に届くこともあります。[2 人のプレイヤーの例](examples/ports/handoff.md#follow-replies-after-the-cut)では、配信報告の種類ごとに、該当する可能性のあるメッセージを `live.json` に列挙します。`koto handoff -monitor monitor.go live.json` を実行すると、引き継ぎ前の返答のうち、まだ届く可能性のあるものを追跡する Go のモニターが生成されます。

## 対応環境

最初の PK は Go と Lean があればローカルで再現でき、サーバーを起動する必要はありません。ブラウザー向けのクライアントの例では、Node.js 24 を使ってブラウザーの外で TypeScript と WebAssembly を実行します。[`urex` で実際に通信する Go の例](examples/framed/README.md#run)には、`io_uring` を有効にした Linux 6.18 以降が必要です。

## 仕様を読む

仕様では、Koto が検査する性質とホストが担う責務を区別しています。逐次処理と分岐からなる有限のエンドポイントでは、同じ応答に対してソースと命令グラフが同じ操作を提示し、同じ値を返すことを Lean が検査します。[繰り返し動作するロール](realization/roles.md#checking-a-cycle)では、任意の有限回のポーリングについて両者の一致を検査します。

ホストは各参加者の実行をスケジュールし、I/O を実行して、貸し出し中のリソースを管理します。ポーリング回数の上限はホストが許す再試行回数によって決まります。実時間での期限を保証するには、各ポーリングにかかる時間と、各参加者が実行を待つ時間にも上限が必要です。

エンドポイントの新しいバージョンは検査済みの命令から実行を再開でき、未完了の I/O は引き続き元の所有者が処理します。各実行レーンのイベント列が決まっていれば、ホストが共有バッファを解放するために各レーンがどこまで進む必要があるかを Koto が導出できます。

[検証ガイド](validation.md#full-acceptance)では配布物の検査方法を説明します。各保証がどの言語機能に適用され、どのような前提が必要かは、以下の文書を参照してください。

| 項目 | 関連資料 |
| --- | --- |
| 言語 | [言語の概要](KOTO.md) · [カーネル](kernel.md) · [記法](notation.md) · [証明と前提](correspondence.md) |
| 実行 | [引き継ぎと I/O の管理](realization/execution.md#worker-retries-at-a-surviving-custodian) · [解放順序](realization/retirement.md) · [受領証の検査](realization/causality.md) |
| コード生成 | [出力先と実行方式](realization/endpoint-ir.md) · [補助関数からホストを直接呼び出す例](examples/pure.md#native-calls) |
| 検査と制約 | [検証手順](validation.md) · [ポーリング回数の上限](realization/progress.md) · [アーキテクチャ](architecture.md) · [証明義務](metatheory/properties.md) · [リポジトリ索引](INDEX.md) |

## ライセンス

[MIT ライセンス](LICENSE)。© 2026 Robin He および [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
