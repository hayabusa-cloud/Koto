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

Koto は、マルチプレイヤーゲームのプロトコルを組み合わせ、完了通知型 I/O 上で実行するための型付き中間表現（IR）とコンパイラです。

[PK](#2-人で行う-pk) 1 本で 4 件のメッセージをやり取りします。キッカーは蹴る方向を、キーパーは飛ぶ方向を審判に伝え、審判は両選手に判定を返します。返信が 1 件足りなければ、片方の選手は待ったままです。返信が食い違えば、同じシュートが一方にはゴール、もう一方にはセーブと表示されてしまいます。

Koto では参加者ごとにプログラムを書きます。このプログラムを*エンドポイント*と呼び、送受信するメッセージとその順序、所有するリソースを記述します。`koto check` は審判のプログラムだけで返信の不足を検出できます。

判定の食い違いは見つけにくいものです。どちらの返信も `Bool` 型なので、型の検査は通ります。`koto link` で 3 者のプログラムをつなぐと、4 件のメッセージがすべてわかります。サーバーを立ち上げる前に、[両者の判定をシュートとダイブの方向に照らして確認](#両選手の判定を照合する)できます。

同じエンドポイントから[サーバーとクライアントのコードを生成](#サーバーとクライアントのコードを生成する)できます。生成したコードが次の操作を決め、アプリケーションが I/O を実行して完了を通知します。[ネットワークの例](#go-のサービスと二つのクライアントを生成する)では、Go のサービスが [code.hybscloud.com](https://code.hybscloud.com/) の I/O ランタイム `urex` を使い、TypeScript と WebAssembly のクライアントと通信します。

[インストール](#インストール) · [PK を試す](#2-人で行う-pk) · [エージェントと使う](#コーディングエージェントと使う) · [ホストに接続する](#エンドポイントをホストに接続する) · [ほかの例](#マルチプレイヤーの例) · [仕様を読む](#仕様を読む)

## インストール

Go 1.27 以降と、Lean のバージョンを管理する [elan](https://lean-lang.org/install/) をインストールしてください。Go の実行ファイルの出力先（`GOBIN`、既定では `$(go env GOPATH)/bin`）を `PATH` に追加します。

Koto は Lean でプログラムの証明書を検証します。初回は Lean が Koto の証明ライブラリをビルドするため、検証に数分かかることがあります。キャッシュを有効にすると、次回以降の検証でコンパイル済みのモジュールを再利用できます。

```sh
export LAKE_ARTIFACT_CACHE=true
```

### ソースからインストールする

このページの手順では、コンパイラとサンプルのバージョンをそろえます。[Koto リポジトリ](https://github.com/hayabusa-cloud/Koto)のルートで次のコマンドを実行してください。

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

まずは[付属の PK の例](examples/penalty-kick/round.json)をそのまま実行してみましょう。キッカーは左に蹴り、キーパーは右に飛びます。`messages` の最後の 2 件はどちらもゴールを表す `true` です。

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

### CLI のみ

リポジトリをクローンせずに Koto を試すには、空のディレクトリで公開版の CLI をインストールします。

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
GOWORK=off go install code.hybscloud.com/koto/cmd/koto
koto guide
```

`koto guide` に表示される `elan toolchain install` コマンドを実行し、続いて `koto doctor` を実行します。`koto guide` の PK とコンパイルの例には、インストールしたバージョンで使えるコマンドが載っています。

## 2 人で行う PK

キッカーとキーパーはそれぞれ左（`true`）か右（`false`）を選びます。方向が違えばゴールです。両選手には同じ判定を返します。ゴールなら `true`、セーブなら `false` です。

### 1 人分のプログラムを検査する

新しいディレクトリに[審判のプログラム](examples/penalty-kick/referee.koto)を `referee.koto` として保存します。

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

1 行目は審判の*セッション型*です。`?Bool` は真偽値の受信、`!Bool` は送信を表します。2 回受信し、2 回送信すると `end` に達し、セッションを閉じられます。ゴールの条件を定めるのは `let goal = shotLeft != diveLeft;` の行です。

```sh
koto check -timeout 30m -json referee.koto
```

[レポート](tooling.md#machine-readable-results)を見ると、戻り値は真偽値（`result_type` が `Bool`）で、セッションは閉じています（`residual.HasSession` が `false`）。最初の返信を削除してみましょう。次のコマンドは元のファイルを残したまま、変更したプログラムを標準入力から Koto に渡します。

```sh
sed '5d' referee.koto | koto check -
```

`close requires the end session` と表示されます。審判がまだ一つ返信していないためです。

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

役割の割り当てを `round.json` に保存します。`peers` には審判が送受信する順に相手を並べます。最初に方向を伝え、最初に返信を受けるのはキッカーです。各選手が 1 回ずつ送受信するので、Koto は [2 つの `null` がどちらもキーパーを指すと推論](realization/linking.md#which-peers-follow-from-the-declarations)できます。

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

`koto link` を実行するとゴールになります。次にキーパーにもキッカーと同じプログラムを使わせると、両者とも左を選ぶのでセーブになります。

```sh
koto link round.json
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link save.json
```

### 両選手の判定を照合する

審判が両選手に返信しても、片方の判定が誤っていたらどうなるでしょうか。審判のプログラムをコピーし、キッカーには必ず「ゴール」と伝えるようにして、先ほどのセーブを再現します。

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]koto/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

どちらの検査も通ります。審判は真偽値を 2 つ送信し、各選手は 1 つずつ受信しています。誤りを見つけるには、`koto link` のレポートで `messages` を見ます。最初の 2 件がシュートとダイブの方向です。そこから求めた正しい判定と、最後の 2 件で各 `recipient` が受け取った `value.Bool` を照合します。

| 構成 | 蹴った方向 / 飛んだ方向 | 正しい判定 | キッカーへの返信 | キーパーへの返信 | 審判の戻り値 |
| --- | --- | --- | --- | --- | --- |
| `round.json` | 左 / 右 | ゴール（`true`） | `true` | `true` | `true` |
| `save.json` | 左 / 左 | セーブ（`false`） | `false` | `false` | `false` |
| `split.json` | 左 / 左 | セーブ（`false`） | `true` | `false` | `false` |

`split.json` では、`participants` に記録された審判の戻り値は正しくても、キッカーへの返信は間違っています。両者の返信だけを比較すると、セーブしたのに 2 人ともゴールと告げられる誤りを見逃します。

[得点のテスト](examples/penalty-kick/round_test.go)は `examples/penalty-kick/` 内のプログラムを使います。リポジトリのルートで実行すると、4 通りの組み合わせについて返信 2 件と戻り値 3 つを確認できます。

```sh
GOWORK=off go test -run '^TestPenaltyKick$' -v ./examples/penalty-kick
```

## サーバーとクライアントのコードを生成する

以下のコマンドでは[ソースからインストール](#ソースからインストールする)したコンパイラを使います。`koto check -h` に `-target` が表示されない場合は、お使いの CLI の `koto guide` にあるコンパイル例に従ってください。

PK のプログラムを保存したディレクトリに戻り、元の審判を Go、キッカーを TypeScript、キーパーを WebAssembly にコンパイルします。出力ファイルの拡張子でコンパイル先を指定します。

```sh
koto compile -o referee.go referee.koto
koto compile -o striker.ts left.koto
koto compile -o keeper.wasm right.koto

koto check -target referee.go referee.koto
koto check -target striker.ts left.koto
koto check -target keeper.wasm right.koto
go build referee.go
```

`koto check -target` は生成ファイルと証明書をソースに照らして検証します。[ネイティブクライアント](examples/penalty-kick/README.md#compile-the-striker-for-a-client)には、C# なら `.cs`、C++17 のヘッダーなら `.hpp` を指定します。

`go build` は審判をパッケージとしてコンパイルします。I/O ループはサーバー側で用意します。両選手のコードも Go で生成する場合は、3 者のプログラムを別々のパッケージに配置してください。どのプログラムも `KotoOffer` と `KotoNext` を定義します。

### 移植可能なエンドポイントを書き出す

コードの生成には `.koto` ファイルだけで十分です。二つのクライアントで命令のアドレスをそろえるには、`koto ir` でエンドポイントを一度だけ書き出します。生成される `.kir` ファイルにはソースと命令グラフが入っています。`striker.kir` と証明書 `striker.kir.proof.lean` は一緒に保管してください。

```sh
koto ir -o striker.kir left.koto
koto ir -check -o striker.kir left.koto
```

`koto ir -check` は、グラフと証明書を元のソーステキストと照合します。同じソースでも[複数の命令配置](realization/endpoint-ir.md#check-an-installed-layout)が有効な場合があります。ここでは `striker.kir` からキッカーの TypeScript 版と WebAssembly 版を生成し、両方で同じ配置を使います。

```sh
koto compile -o replay.ts striker.kir
koto compile -o striker.wasm striker.kir
koto check -target replay.ts striker.kir
koto check -target striker.wasm striker.kir
cmp striker.ts replay.ts
```

ここでは `cmp` は何も出力しません。二つの TypeScript ファイルはバイト単位で一致します。[証明書](realization/endpoint-ir.md#project-to-a-host-driven-target)にはそれぞれの入力が記録されます。`striker.ts` の入力は `left.koto`、`replay.ts` の入力は `striker.kir` です。

### 審判の判定を待つ

キッカーのエンドポイントを実行するアプリケーションがホストです。アドレス 0 から始め、`KotoOffer(pc)` で次の操作を読み取り、`KotoNext(pc, committed, received)` で結果を伝えます。[この命令配置](realization/endpoint-ir.md#project-to-a-host-driven-target)では、キッカーはアドレス 1 で判定を待ちます。

`received` が 0 でも、セーブなのか、まだ返信が届いていないのかはわかりません。両者を区別するのが `committed` の 1 ビットです。

| 受信結果 | 呼び出し | 次のアドレス | 次の操作 |
| --- | --- | ---: | --- |
| 受信待ち | `KotoNext(1, 0, 0)` | 1 | 判定を待つ |
| ゴール | `KotoNext(1, 1, 1)` | 2 | セッションを閉じて `true` を返す |
| セーブ | `KotoNext(1, 1, 0)` | 4 | セッションを閉じて `false` を返す |

<details>
<summary>Node.js 24 で両方のクライアントを試す</summary>

`replay.ts` と `striker.wasm` を生成したディレクトリに戻り、Node.js 24 で 3 通りの呼び出しを試します。どちらの版でも `1 2 4` と表示されます。

```sh
node --input-type=module <<'JS'
import { readFile } from 'node:fs/promises'
import * as striker from './replay.ts'

const { instance } = await WebAssembly.instantiate(await readFile('striker.wasm'))
for (const { KotoNext } of [striker, instance.exports]) {
  console.log(KotoNext(1, 0, 0), KotoNext(1, 1, 1), KotoNext(1, 1, 0))
}
JS
```

</details>

## コーディングエージェントと使う

2 人の選手のプログラムを、2 部屋を巡るパズルに再利用します。各プレイヤーはこれまでと同じように選択を 1 つ送り、判定を待ちます。どの組み合わせで扉が開くかを知る必要があるのは、扉のプログラムだけです。

エージェントには[ルールを 1 つ](intake.md#give-a-coding-agent-one-decision)と、`left.koto`、`right.koto` を渡します。プロジェクトの指示を読み、`koto guide` で [Koto の作業手順](AGENTS.md)を確認するように伝えます。新規プロジェクトにまだ `AGENTS.md` がなければ、そこにガイドを保存できます。

```sh
koto guide > AGENTS.md
```

> 各プレイヤーは太陽（`left.koto`、`true`）か月（`right.koto`、`false`）を選びます。1 つ目の扉は、2 人が同じ記号を選んだときだけ開きます。判定を両者に送り、扉の戻り値にもしてください。開く場合は `true` です。
>
> まず `gate.koto` を書き、`koto check -json gate.koto` を実行してください。`koto link` で 4 通りの組み合わせを試し、返信 2 件と戻り値 3 つがルールに合うか確認してください。誤りは Koto のソースで直してください。
>
> `koto ir` と `koto ir -check` で命令グラフを書き出して検証してください。扉を Go に、各選択肢をそれぞれ TypeScript と WebAssembly にコンパイルし、生成したコードで 4 通りを再現してください。

2 つ目の扉は記号が違うときに開きます。エージェントに最初の扉のプログラムをコピーさせ、そのコピーを 1 行変更してもらいます。4 通りを再検査し、Go コードだけを生成し直します。

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

[2 部屋のパズル](examples/penalty-kick/gate.md)では、スクリプトが [1 つ目の扉のプログラム](examples/penalty-kick/gate.koto)を読み、一時ディレクトリに 2 つ目の扉のプログラムを作成します。サンプルファイルはそのままにしてください。Node.js 24 と `koto` に `PATH` が通った状態で、リポジトリのルートから実行します。

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

`first sun sun open` と `second sun sun closed` を見比べてください。4 通りすべてで結果が逆になります。変わるのは Go で動く門だけです。どちらの部屋も同じ TypeScript 版と WebAssembly 版のクライアントを使います。

## エンドポイントをホストに接続する

ホストは通信方式を選び、相手を識別し、処理中の I/O を追跡します。Koto は次の操作をホストに示すほか、既存の Go メソッドを直接呼び出したり、リンクしたプロトコルから Go サービスを生成したりできます。

| 入力 | コマンド | 生成されるコード |
| --- | --- | --- |
| 単独のエンドポイント | `koto compile` | ホストが操作を一つずつ進めるエンドポイント |
| I/O メソッドを持つ Go のホスト | `koto compile -binding host.json -host .` | 各メソッドを直接呼び出す [`Step` メソッド](#メッセージから-go-のメソッドへ) |
| リンク済みの `protocol` の役割 | `koto link -protocol -role` | [送信元とやり取りの番号を照合できるエンドポイント](#go-のサービスと二つのクライアントを生成する) |
| `urex` で動かすリンク済みの役割 | `-transport framed` または `-transport stream` を追加 | 通常は Go のコマンド、`-package` を指定するとインポート可能な Go パッケージ |

以降の例は[リポジトリのルート](#ソースからインストールする)で実行します。Go の実行時に必要なパッケージは[ホストのガイド](AGENTS.md#install-the-host-runtime)で確認できます。

### メッセージから Go のメソッドへ

審判が判定の送信に使ったバッファは、いつ再利用できるでしょうか。選手がすべてのバイトを読み終えても、ランタイムはまだバッファを使っていることがあります。この[送信プログラム](examples/framed/send.koto)では、出力を閉じる操作とバッファを解放する操作を分けています。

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

`Framed.TrySend` がフレームを受け付けると、ホストは受領票を受け取ります。`urex` がバッファを解放した後、ホストは受領票を返却して記録用スロットを空けます。`Step` が `iox.ErrWouldBlock` を返した場合、ワーカーは[保存したアドレス](examples/framed/README.md#what-to-retry)から未完了の操作を特定できます。

| アドレス | 待機の理由 | 再試行する操作 |
| ---: | --- | --- |
| 0 | 一つしかない記録用スロットを前のフレームがまだ使用している。 | ホストが前の受領票を返却したら、判定を送る。 |
| 2 | 判定のフレームは受け付けられ、バッファはまだ使用中。 | このフレームの受領票を返却する。 |

[ループバックテスト](examples/framed/send_test.go)では、最後の 1 バイトだけが別のブロックに入るように、あえて `true` を 8,193 バイトで表現します。相手がフレームを読み終え、ランタイムが最後の完了通知を処理する前にテストを一時停止します。新しいワーカーは元の I/O 所有者にアクセスできる状態でアドレス 2 から再開し、判定を再送せずに受領票を返します。

<details>
<summary>Linux で送信側を実行し、手書きの Go コードと比較する</summary>

`io_uring` を有効にした Linux 6.18 以降で、生成版と手書き版の送信処理を TCP ループバックで比較します。競合検出には C コンパイラが必要です。[命令グラフから送信側をビルドして検証する](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramed(ReceiptReuse|Send)$' -v .
```

`TestFramedReceiptReuse` では、ホストが前の受領票を返却すると、送信側がアドレス 0 で送信を再試行します。新しいフレームは同じスロットを使いますが、以前の受領票のコピーでそのスロットを解放することはできません。

</details>

### 次の訪問まで鍵を持ち越す

ダンジョンの入り口がパーティーメンバーに開かれるのは数秒間だけです。その間に鍵を持って到着すれば、返信が遅れても入れます。早く着きすぎた場合は、次回まで鍵を持ち越せます。

```text
role Gate {
  type Visit = (foundKey: Bool, mayEnter: Bool);
  type Turn = (open: Bool, keep: Bool);
  fn decide(ready: Bool, allowed: Bool): Turn = Turn(ready && allowed, ready && !allowed);
  fn enter(held: Bool, v: Visit): Turn = decide(held || v.foundKey, v.mayEnter);
  reduce enter(false, Visit(true, false));
  reduce fn holding(v: Visit): Turn = enter(true, v);
  serve(false, enter) {
    law access(held, v, t) = t.open == ((held || v.foundKey) && v.mayEnter);
    law inventory(held, v, t) = t.keep == ((held || v.foundKey) && !t.open);
  }
}
```

`serve` は `Visit` を 1 件受け取り、`open` の値を返信して、`keep` の値を次のターンに引き継ぎます。鍵の所持状態と訪問時の情報を組み合わせた全 8 通りについて、2 つの[法則](realization/roles.md#check-a-service)で実際の判定結果を検査します。最初の `reduce` の結果は `Turn(false, true)` です。入場を断られても、プレイヤーは見つけた鍵を持ち続けます。

[部屋](examples/framed/gate/room.go)は `tempo` でパーティーの参加状況と入場時間を管理します。到着時に [`NewVisit`](examples/framed/gate/gate.koto) が入場資格を `mayEnter` に記録し、部屋は `sess` を通じて訪問データを送ります。[Go ホスト](examples/framed/gate/host.go)は `takt` を使って、`kont` で中断していた操作を `urex` に渡します。送信枠が埋まっている間も、最初の判定を保持します。

最初のコマンドは 2 つの法則と、[連続した内部簡約が最大 2 回に収まること](realization/roles.md#bound-internal-work)を検査します。次のコマンドは [Linux 上で実際に通信するテスト](examples/framed/README.md#run)を実行します。

```sh
koto check -max-silent 2 examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestGate$' -v .
```

[テスト](examples/framed/gate_test.go)では、2 回目の訪問中に入場時間が終わるまで、最初の返信の受領票を保持します。プレイヤーに届く結果は **閉、開、閉** の順です。2 回目に鍵を使い切ったので、次の入場時間には新しい鍵が必要です。[門のプログラムをコンパイルしてルールを検査する](examples/framed/README.md#carry-a-key-between-visits)

## Go のサービスと二つのクライアントを生成する

Ada と Bo が最後のアイテムを取り合います。[サービス](examples/framed/testdata/award/table.koto)は要求の到着順にかかわらず、北の席を優先します。[北に Ada、南に Bo が座ると](examples/framed/testdata/award/round.json)、両方のクライアントに `Won(Ada)` が届くはずです。

Linux 上で 1 つの役割設定から 3 者のコードを生成します。[Go パッケージ](realization/ports.md#run-a-role-inside-a-go-service)は `urex.Framed` を使用します。TypeScript と WebAssembly のクライアントでは、それぞれのホストが[通信方式を選びます](realization/ports.md#bind-a-custom-transport)。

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

返信の値はどちらも同じです。正しい返信を渡すために、ホストは接続から送信元を識別し、メッセージの交換番号を渡します。Ada のクライアントが待っているのはテーブルからの交換番号 2 の返信です。番号 3 は Bo 宛てです。

<details>
<summary>交換番号の違う返信、送信元の違う返信、正しい返信を順に試す</summary>

同じシェルで Node.js 24 を使い、3 通りの配信を試します。スケジュール上の二つの返信はどちらも `rank` が `1` で、`Won(Ada)` を表します。変えるのは送信元か、やり取りの番号だけです。

```sh
koto link -protocol "$round" > "$out/schedule.json"
(cd "$out" && node --input-type=module <<'JS'
import { readFileSync } from 'node:fs'
import { Endpoint } from './north.ts'

const { schedule } = JSON.parse(readFileSync('schedule.json', 'utf8'))
const sent = (from, to) => schedule.find(s =>
  s.role === from && s.peer === to && s.action.startsWith('send.'))

const bid = sent('north', 'table')
const toAda = sent('table', 'north')
const toBo = sent('table', 'south')
const table = bid.peer_code
const south = toBo.peer_code

const north = new Endpoint()
north.KotoCommitExchange(bid.exchange, table, 0)

const deliver = (reply, sender) =>
  north.KotoCommitExchange(reply.exchange, sender, reply.rank)

const wrongExchange = deliver(toBo, table)
const wrongSender = deliver(toAda, south)
const accepted = deliver(toAda, table)
console.log(wrongExchange, wrongSender, accepted)
JS
)
```

出力は `0 0 1` です。最初に届くのはテーブルからの Bo 宛ての返信です。次は Ada 宛ての番号が付いていますが、送信元は南の席です。どちらの場合も Ada のクライアントは待機を続けます。テーブルから届いた返信の番号が自分の待っている番号と一致したときにだけ、次の命令に進みます。

</details>

### 失われた返信を届ける

テーブルが勝者を決めた後、最初の返信が失われたとします。I/O ランタイムはまだ送信バッファを使用中です。後任のワーカーは、アイテムを二重に配ることなく元の判定を届ける必要があります。

ホストがそれまでの呼び出しと配信の記録を報告すると、`koto link` が[残りの処理を計画](realization/ports.md#plan-a-route-change)します。両者に返信が届くまでランタイムが元のフレームを保持する場合、ホストには[少なくとも 2 つのバッファスロット](examples/framed/README.md#check-the-cost-of-the-retry)が必要です。一方に元のフレームを保持し、もう一方で Bo に返信してから Ada に再送します。

[実行例](examples/framed/README.md#retry-an-award-on-a-new-route)では、Go サーバーと TypeScript、WebAssembly のクライアントがこの順序で処理を進めます。Node.js 24 と [Linux の I/O 環境](examples/framed/README.md#run)が必要です。

```sh
sh examples/framed/award.sh
```

両方のクライアントが Ada の勝利を報告します。席を入れ替えると、どちらも Bo の勝利を報告します。いずれの場合も、元の I/O 所有者は最後の完了通知を処理してから最初のバッファを返却します。

すべてを Go で動かすには `sh examples/framed/native.sh` を実行し、[テーブルと 2 人のプレイヤーのプログラムを生成](examples/framed/README.md#generate-the-table-and-both-players)します。フレーム単位の通信とバイトストリームで同じラウンドを 1 回ずつプレーします。

## マルチプレイヤーの例

[ロビー](examples/lobby/README.md#checking-a-recorded-room)では、8 人のプレイヤーが対戦を始めるかどうか投票します。6 つのテーブルが票を 2 つずつ集計し、審判が結果を伝えます。記録を再生すると、参加者 15 人分のメッセージ 28 件とワーカーの引き継ぎ 6 回を検査できます。

同じ役のまま、[容量に上限のあるキュー](examples/lobby/README.md#bounded-session-transport)で票を受け渡すこともできます。キューが満杯なら、ワーカーは送信を保留し、空きができたら再開します。[Go のホスト](examples/lobby/wire/port.go)は `tempo` でセッションの進行状況と投票用バッファの所有状態を同時に追跡します。`cove` で定義した条件により、セッションが閉じていて、かつホストがまだ所有している場合に限り、バッファを解放できます。

| 確かめたいこと | 例 |
| --- | --- |
| 次にキーパーが飛ぶ方向は審判に届いたか | [キューを調べる](examples/penalty-kick/README.md#which-messages-are-still-in-flight) · [経路別に容量を決める](realization/linking.md#buffered-delivery) |
| 返信を受け取る前にキッカーを交代できるか | [キューにある判定を使って切り替えを検査する](examples/penalty-kick/README.md#switch-with-a-queued-verdict) |
| 次のワーカーに何を引き継ぐか | [PK の得点数を追う](realization/roles.md#move-to-the-state-reached-by-this-match) · [スコアの再確認を引き継ぐ](examples/pure.md#keeping-a-review-ready-for-another-move) |
| 勝者が決まった後でルールを変更できるか | 返信の途中で[同点時のルールを変える](examples/framed/README.md#change-a-tie-breaker-during-play) · [64 人の対戦で経路を変える](examples/framed/README.md#change-routes-with-an-award-in-flight) |
| 次に誰が参加できるか | [参加者が入れ替わっても同じ案内役を維持する](realization/discovery.md) |
| プレイヤーが単独で判断できることは何か | [1 ビットの情報で安全な出口を選ぶ](realization/ports.md#choose-from-one-observation) |
| どの操作が残っているか | [双方のターンを再生する](realization/ports.md#check-a-running-game) · [貸し出し中のバッファを調べる](examples/branching/README.md#inspect-the-remaining-source) · [遅れて届く返信を追う](examples/ports/handoff.md#follow-replies-after-the-cut) |

[すべての例](examples/INDEX.md) · [CLI リファレンス](tooling.md#workflow) · [Go ランタイムで 1 票の流れを追う](rules/runtime/packages.md#follow-one-ballot)

## 仕様を読む

仕様では、Koto が検査する性質とホストが担う責務を区別しています。逐次処理と分岐からなる有限のエンドポイントでは、同じ応答に対してソースと命令グラフが同じ操作を提示し、同じ値を返すことを Lean が検査します。[繰り返し動作するロール](realization/roles.md#checking-a-cycle)では、任意の有限回のポーリングについて両者の一致を検査します。

[投票を受け取る 2 つのエンドポイント](realization/branching.md#when-the-release-order-matters)は、どちらもプレイヤーの票をそのまま返します。`false` を受け取ると、一方は右のバッファから、もう一方は左のバッファから解放します。I/O がまだ左のバッファを使っている間に次の操作を完了できるのは、右から解放する方だけです。[プレイヤーとホストにはそれぞれ何が見えるのでしょうか。](realization/finite-contract.md)

ホストは各参加者の実行をスケジュールし、I/O を実行して、貸し出し中のリソースを管理します。ポーリング回数の上限はホストが許す再試行回数によって決まります。実時間での期限を保証するには、各ポーリングにかかる時間と、各参加者が実行を待つ時間にも上限が必要です。

[メモリ上での通信例](examples/compiler/README.md#follow-one-exchange)では、生成した Go の `Step` メソッドと手書きの実装を比較しています。テストに使用した Go ツールチェーンでは、両者の命令バイト列と再配置情報が一致します。生成したエンドポイントはヒープ割り当てなしで 4 つの操作を完了します。同じホストとポーリング順序で[比較を再現できます](examples/compiler/README.md#reproduce-cost-checks)。

| 項目 | 関連資料 |
| --- | --- |
| 言語 | [言語の概要](KOTO.md) · [カーネル](kernel.md) · [記法](notation.md) · [証明と前提](correspondence.md) |
| 実行 | [引き継ぎと I/O の管理](realization/execution.md#worker-retries-at-a-surviving-custodian) · [解放順序](realization/retirement.md) · [受領証の検査](realization/causality.md) |
| コード生成 | [出力先と実行方式](realization/endpoint-ir.md) · [補助関数からホストを直接呼び出す例](examples/pure.md#native-calls) |
| 検査と制約 | [検証手順](validation.md) · [ポーリング回数の上限](realization/progress.md) · [アーキテクチャ](architecture.md) · [証明義務](metatheory/properties.md) · [リポジトリ索引](INDEX.md) |

## 対応環境

最初の PK は Go と Lean があればローカルで再現でき、サーバーを起動する必要はありません。ブラウザー向けのクライアントの例では、Node.js 24 を使ってブラウザーの外で TypeScript と WebAssembly を実行します。[`urex` で実際に通信する Go の例](examples/framed/README.md#run)には、`io_uring` を有効にした Linux 6.18 以降が必要です。

## ライセンス

[MIT ライセンス](LICENSE)。© 2026 Robin He および [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
