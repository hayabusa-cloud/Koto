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

まずは参加者 1 人分の処理を書きます。このプログラムを「エンドポイント」と呼びます。どのメッセージをどの順序で送受信し、どのリソースを所有するかを記述します。エンドポイントを一つずつ検査してから組み合わせれば、サーバーを用意せずに手元で 1 ラウンド試せます。

例えば [PK](#2-人で行う-pk) では、選手のプログラムを書く前に、審判の返信が一つ足りないことを `koto check` で検出できます。審判がキッカーに「ゴール」、キーパーに「セーブ」と伝えた場合も、型の上ではどちらの返信も真偽値です。`koto link` で両選手が選んだ方向と二つの返信をたどり、[それぞれの判定を得点ルールと照らし合わせます](#両選手の判定を照合する)。

意図したとおりに試合が進むことを確認したら、同じエンドポイントから[サーバーとクライアントのコードを生成](#サーバーとクライアントのコードを生成する)できます。何を送るか、いつ待つかは生成されたコードが決め、I/O はアプリケーションが実行します。[ネットワークを使う例](#go-のサービスと二つのクライアントを生成する)では、TypeScript と WebAssembly のクライアントが Go のサービスを介して最後のアイテムを取り合います。サービスは [code.hybscloud.com](https://code.hybscloud.com/) の I/O ランタイム `urex` 上で動作します。

[インストール](#インストール) · [PK を試す](#2-人で行う-pk) · [エージェントと作業する](#コーディングエージェントと使う) · [ホストと接続する](#エンドポイントをホストに接続する) · [その他の例](#マルチプレイヤーの例) · [仕様](#仕様を読む) · [対応環境](#対応環境)

## インストール

Go 1.27 以降と、Lean のバージョンを管理する [elan](https://lean-lang.org/install/) をインストールしてください。Go の実行ファイルの出力先（`GOBIN`、既定では `$(go env GOPATH)/bin`）を `PATH` に追加します。

以下のいずれかの方法で Koto をインストールします。Koto は Lean で各プログラムの証明書を検査します。初回のビルドには数分かかることがあります。次回以降も証明ライブラリを再利用できるように、シェルで次の環境変数を設定してください。

```sh
export LAKE_ARTIFACT_CACHE=true
```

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

まずは[付属の PK の例](examples/penalty-kick/round.json)をそのまま実行してみましょう。キッカーは左に蹴り、キーパーは右に飛びます。`messages` の最後の 2 件はどちらもゴールを表す `true` です。

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

## 2 人で行う PK

キッカーが左に蹴り、キーパーも左に飛んだとします。両選手の画面に「セーブ」と表示されるはずです。キーパーが右に飛べば、どちらの画面にも「ゴール」と表示されるはずです。

### 1 人分のプログラムを検査する

選手は方向を送ります。`true` は左、`false` は右です。審判が返す判定では、`true` がゴール、`false` がセーブです。新しいディレクトリに[審判のプログラム](examples/penalty-kick/referee.koto)を `referee.koto` として保存してください。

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

先頭の行は審判の「セッション型」です。左から順に、`?Bool` は真偽値を一つ受け取る操作、`!Bool` は一つ送る操作を表します。`end` に達すると、審判はセッションを閉じられます。

両選手が選んだ方向が違えばゴールです。審判は `shotLeft != diveLeft` で `goal` を一度だけ計算し、その結果を両選手に送ってから、自分の戻り値にも使います。

両選手のプログラムを書く前に、審判だけを検査できます。`-json` を付けると[構造化されたレポート](tooling.md#machine-readable-results)が得られます。

```sh
koto check -timeout 30m -json referee.koto
```

レポートの `result_type` は `Bool`、`residual.HasSession` は `false` です。審判はセッションを閉じて真偽値を返します。

次に、ファイルを変更せずに最初の返信を取り除いてみます。末尾の `-` は、変更したプログラムを標準入力から読み込む指定です。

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

審判のセッション型では、最初に真偽値を二つ受け取ります。どちらがシュートの方向でしょうか。次の設定で各役割にプログラムを割り当て、誰のメッセージを先に受け取るかを Koto に伝えます。三つのプログラムと同じディレクトリに `round.json` として保存してください。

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

審判が両選手に返信しても、片方の判定が誤っていたらどうなるでしょうか。審判のプログラムをコピーし、キッカーには必ず「ゴール」と伝えるようにして、先ほどのセーブを再現します。

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]koto/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

どちらのコマンドも成功します。`koto check` で、審判が決められた順序で二つの真偽値を送ることを確認できます。`koto link` のレポートを見ると、選手はそれぞれ一つずつ受け取っています。得点ルールどおりの判定かどうかは、レポートに記録された値を照合して確かめます。

`messages` の最初の 2 件から、キッカーが蹴った方向とキーパーが飛んだ方向を読み取ります。方向が同じなら返信はどちらも `false`、違えばどちらも `true` になるはずです。残りの 2 件で、各選手（`recipient`）が受け取った `value.Bool` を確認します。審判自身の戻り値は `participants` にあります。

| 構成 | 蹴った方向 / 飛んだ方向 | 正しい判定 | キッカーへの返信 | キーパーへの返信 | 審判の戻り値 |
| --- | --- | --- | --- | --- | --- |
| `round.json` | 左 / 右 | ゴール（`true`） | `true` | `true` | `true` |
| `save.json` | 左 / 左 | セーブ（`false`） | `false` | `false` | `false` |
| `split.json` | 左 / 左 | セーブ（`false`） | `true` | `false` | `false` |

`split.json` では、審判の戻り値は正しいのに、キッカーへの返信は誤っています。二つの返信を比べれば、判定の食い違いがわかります。さらに、それぞれの返信を両選手が選んだ方向と照合すれば、セーブなのに**両選手**に「ゴール」と伝えた場合も誤りに気づけます。

[判定のテスト](examples/penalty-kick/round_test.go)では、両選手が選ぶ方向の組み合わせ全 4 通りについて、二つの返信と 3 人の戻り値がすべて `shotLeft != diveLeft` に一致するかを調べます。付属のプログラムで試すには、リポジトリのルートで `GOWORK=off go test -v ./examples/penalty-kick` を実行してください。

## サーバーとクライアントのコードを生成する

今度は `round.json` の三つのプログラムを、それぞれ異なる環境向けにコンパイルします。サーバーで動く審判には Go、キッカーには TypeScript、キーパーには WebAssembly を使います。出力ファイルの拡張子でコンパイル先が決まります。

```sh
koto compile -o referee.go referee.koto
koto compile -o striker.ts left.koto
koto compile -o keeper.wasm right.koto

koto check -target referee.go referee.koto
koto check -target striker.ts left.koto
koto check -target keeper.wasm right.koto
go build referee.go
```

`koto check -target` で、生成したファイルとその証明をエンドポイントごとに Koto のソースと照合します。エンドポイントを動かすアプリケーションを「ホスト」と呼びます。ホストは接続を選んで I/O を実行し、次に進めるタイミングをエンドポイントに伝えます。

| 出力先 | 生成コードの使い方 |
| --- | --- |
| Go サーバー | `referee.go` は `endpoint` パッケージを定義します。`go build` でコンパイルを確認します。I/O ループはサーバー側で用意します。 |
| ブラウザー | `striker.ts` からコンパイルした JavaScript をインポートするか、`keeper.wasm` を直接読み込みます。各選手のプログラムに審判の返信を渡し、戻り値を判定として表示します。 |
| [ネイティブクライアント](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | 出力ファイルの拡張子に `.cs` を指定すると C# のソースを、`.hpp` を指定すると C++17 のヘッダーを生成します。 |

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

## コーディングエージェントと使う

両選手のプログラムは別のゲームでも使えます。どちらも真偽値を一つ送り、真偽値が一つ返ってくるのを待ちます。今度はそれぞれが太陽か月を選び、マークがそろうと門が開くパズルにしましょう。

エージェントに任せるのは、[門を開けるかどうかの判定](intake.md#give-a-coding-agent-one-decision)です。プレイヤーのプログラム [`left.koto`](examples/penalty-kick/left.koto) と [`right.koto`](examples/penalty-kick/right.koto) を渡し、プロジェクトの指示を読んだうえで `koto guide` を実行して [Koto の使い方](AGENTS.md)を確認するよう伝えます。

新しいプロジェクトにまだ `AGENTS.md` がなければ、次のコマンドでガイドを保存できます。

```sh
koto guide > AGENTS.md
```

ルールと確かめ方を一緒に伝えます。

> 2 人のプレイヤーがそれぞれ太陽（`left.koto`、`true`）か月（`right.koto`、`false`）を選びます。マークが一致したら門を開け、違っていたら閉じたままにしてください。同じ判定を 2 人に送り、門のプログラムの戻り値にもしてください。開く場合は `true` とします。
>
> まず `gate.koto` を書き、`koto check -json gate.koto` で検査してください。次に `koto link` でマークの組み合わせを全 4 通り試してください。両者への返信と三つの戻り値がルールどおりかを確かめ、食い違いがあれば Koto のソースを修正してください。
>
> `koto ir` で `.kir` 形式のグラフを書き出し、`koto ir -check` で検査してください。`koto compile` で門のコードを Go で、一方のクライアントを TypeScript で、もう一方を WebAssembly で生成してください。各クライアントで太陽と月の両方をコンパイルし、生成したコードで全 4 通りを再現してください。

次に、二つ目の部屋を作ります。

> 二つ目の部屋ではマークが違えば門を開け、一致したら閉じたままにしてください。両方のクライアントをそのまま使い、4 通りのテストをやり直してください。

両者の選択がわかるのは[門のプログラム](examples/penalty-kick/gate.koto)だけです。ルールの変更はこの 1 行で済みます。

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

プレイヤーはこれまでどおり、選択を一つ送り、判定を一つ受け取ります。エージェントは変更後の門を保存済みのプレイヤーのグラフとリンクし、全 4 通りを確認して、門の Go コードだけを生成し直せます。テストに失敗したら、2 人の選択、期待した結果、そのときのメッセージを渡します。生成したクライアントコードをプロンプトに含める必要はありません。

Node.js 24 をインストールし、`koto` のあるディレクトリを `PATH` に追加してから、リポジトリのルートで [二つの部屋のパズル](examples/penalty-kick/gate.md)を実行します。

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

`first sun sun open` と `second sun sun closed` を見比べてください。4 通りすべてで結果が逆になります。変わるのは Go で動く門だけです。どちらの部屋も同じ TypeScript 版と WebAssembly 版のクライアントを使います。

## エンドポイントをホストに接続する

参加者をつなぐのはホストです。PK の例では、送受信のたびにホストが通信相手を選びます。プロトコルをリンクしておけば、送信元とやり取りの番号を確認するエンドポイントを生成できます。Go では、ホストの I/O メソッドを直接呼び出すコードも生成できます。

| 入力 | コマンド | 生成されるコード |
| --- | --- | --- |
| 単独のエンドポイント | `koto compile` | ホストが操作を一つずつ進めるエンドポイント |
| I/O メソッドを持つ Go のホスト | `koto compile -binding host.json -host .` | 各メソッドを直接呼び出す [`Step` メソッド](#メッセージから-go-のメソッドへ) |
| リンク済みの `protocol` の役割 | `koto link -protocol -role` | [送信元とやり取りの番号を照合できるエンドポイント](#go-のサービスと二つのクライアントを生成する) |
| `urex` で動かすリンク済みの役割 | `-transport framed` または `-transport stream` を追加 | 通常は Go のコマンド、`-package` を指定するとインポート可能な Go パッケージ |

### 審判の判定を待つ

`striker.kir` から生成したキッカーの二つの版に戻ります。このグラフでは、五つの出力先すべてで[同じ二つの関数](realization/endpoint-ir.md#project-to-a-host-driven-target)を使えます。ホストはアドレス 0 から始め、`KotoOffer(pc)` で次の操作または戻り値を読み取ります。I/O を試みるたびに `KotoNext(pc, committed, received)` で次のアドレスを取得します。

`striker.kir` のアドレス 1 にある命令 `["branch",2,4]` で、キッカーは判定を待ちます。`received` が `0` というだけでは、セーブなのか、まだ返信が届いていないのかはわかりません。まず `committed` を確認します。

| 受信結果 | 呼び出し | 次のアドレス | 次の操作 |
| --- | --- | ---: | --- |
| 受信待ち | `KotoNext(1, 0, 0)` | 1 | 判定を待つ |
| ゴール | `KotoNext(1, 1, 1)` | 2 | セッションを閉じて `true` を返す |
| セーブ | `KotoNext(1, 1, 0)` | 4 | セッションを閉じて `false` を返す |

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

キッカーに必要なのは受信が完了したかどうかと、受け取った値だけです。接続の選択と転送済みのバイト数の管理はホストが担います。

### 操作を Go のメソッドに対応付ける

Go のホストでは、操作ごとに呼び出すメソッドを指定します。Koto が生成する `Step` は、エンドポイントで定めた順序でそれらのメソッドを呼び出します。

審判の `koto check -json` レポートで `required_bindings` を見ると、ホストが用意する三つの操作 `recv.bool`、`send.bool`、`close` がわかります。Go で実装する場合は、対応するメソッドのシグネチャを `go_signatures` で確認できます。

たとえば、[マルチプレイヤーロビー](examples/lobby/README.md#bounded-session-transport)では TCP から容量に上限のあるキューに切り替えられます。ホストが票の到着を待つ方法は変わりますが、試合を開始できるかどうかは、生成済みの同じプログラムが判定します。

以下の例は[リポジトリのルート](#ソースからインストールする)で実行します。[メモリ上で動くホスト](#プログラムを検査する)、[記録した通信の再生](#実行トレースを検査する)、[`urex` を使う TCP 送信プログラム](#urex-で送信側を動かす)のいずれからでも試せます。

ゲームのルールがソケットに送る値をどう決めるかは、[ダンジョンの門](#次の訪問まで鍵を持ち越す)の例で追えます。返信を送る前に門が閉じても、プレイヤーが到着時に入場できたかどうかを覚えています。

[ホストのランタイムをインストールする](AGENTS.md#install-the-host-runtime) · [Go ランタイムで 1 票の流れを追う](rules/runtime/packages.md#follow-one-ballot) · [Go の I/O パッケージ](https://code.hybscloud.com/)

#### プログラムを検査する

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

ここで `?Unit` はデータを伴わない確認応答の受信を表します。`close` の後も、エンドポイントは `payload` を所有しています。次の操作でこのバッファを解放します。

ホストを選ぶ前に、エンドポイントが値を返す時点で呼び出し元に何が残るかを確認してみましょう。

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions
at return: no resources, session none
```

ファイルをコピーして `close;` と `release payload;` を削除すると、検査結果は `at return: buffer payload, session end` になります。呼び出し元はバッファとセッションを引き続き所有しています。`end` はすべてのメッセージをやり取りした状態で、セッションはまだ開いています。`close` を実行すると `session none` と表示されます。

セッション宣言の働きは、ファイルをコピーして `send true;` を `send ();` に変えると確かめられます。コピーに対して `koto check` を実行すると、変更した行に `expected send Bool` と表示されます。`()` は `Unit` 型の値です。

#### コンパイルして実行する

[バインディングファイル](examples/compiler/host.json)で、各操作を[メモリ上で動く Go ホスト](examples/compiler/exchange/host.go)のメソッドに対応付けます。次のコマンドで、サンプルの Go ファイル、Lean の証明書、検証に使う入力を記録した JSON ファイルを再生成します。続いて元のソースとホストに照らして生成コードを検証し、サンプルを実行します。

```sh
GOWORK=off koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off koto check -binding examples/compiler/host.json -host examples/compiler/exchange \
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

[レポート](realization/execution.md#acceptance-and-output)では、エンドポイントが値を返したかどうかを `execution.source_done` に、受け付けた I/O 要求がすべて完了したかどうかを `execution.requests_drained` に記録します。ここではどちらも `true` です。[キャンセルの例](examples/execution/README.md#replay-the-cancellation)では、キャンセル要求の完了を待たずにエンドポイントが値を返せます。

トレースをコピーし、最後の完了通知の `"more": false` を `"more": true` に変えて再生します。リクエスト 7 にバッファを貸し出したままなので、Koto は `release payload` を拒否します。[トレースの形式と貸し出しの検査](realization/execution.md)

バッファを貸し出したまま、残りの処理をどこまで書き換えられるでしょうか。[`close` の直後で再生を止めて](examples/branching/README.md#inspect-the-remaining-source)、`koto trace -edit` で 3 通りの書き換えを比べます。バッファを解放し、受信した値を返すのは 1 通りだけです。

### メッセージから Go のメソッドへ

選手が判定を読み終えても、I/O ランタイムはまだ送信バッファを使っていることがあります。そこで[送信側](examples/framed/send.koto)は、出力を閉じる操作とバッファを解放する操作を別々に行います。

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

`Framed.TrySend` はフレームを受け付けると受領票を返します。出力を閉じると新たな送信はできなくなります。ホストはランタイムがバッファを使い終えるまで受領票を保持します。

`iox.ErrWouldBlock` が返ると、ワーカーは[保存されたアドレスから再試行する操作を判断](examples/framed/README.md#what-to-retry)します。アドレス 2 から再開すれば、判定を再送せずにバッファの返却だけをやり直せます。

| アドレス | 待機の理由 | 再試行する操作 |
| ---: | --- | --- |
| 0 | 一つしかない記録用スロットを前のフレームがまだ使用している。 | ホストが前の受領票を返却したら、判定を送る。 |
| 2 | 判定のフレームは受け付けられ、バッファはまだ使用中。 | このフレームの受領票を返却する。 |

`["release",0,3]` の `0` はリソース `payload` を、`3` は解放に成功したときの移動先を指します。バッファを解放した `Step` の呼び出しで `done` が真になり、結果として `true` が返ります。

#### urex で送信側を動かす

この待ち時間を観察できるように、[テスト用ホスト](examples/framed/host.go)は値が `1` のバイトを 8,193 個並べて `true` を表します。最後の 1 バイトだけが次のブロックに入るため、[テスト](examples/framed/send_test.go)では受信側が判定を読み終えてからランタイムが最後の完了通知を処理するまでの間に、実行を一時停止できます。

`io_uring` を有効にした Linux 6.18 以降で、生成版と手書き版の送信処理を TCP ループバックで比較します。競合検出には C コンパイラが必要です。[命令グラフから送信側をビルドして検証する](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramed(ReceiptReuse|Send)$' -v .
```

`TestFramedReceiptReuse` では、ホストが前の受領票を返却すると、送信側がアドレス 0 で送信を再試行します。新しいフレームは同じスロットを使いますが、以前の受領票のコピーでそのスロットを解放することはできません。

`TestFramedSend` では、受信側が 8,193 バイトをすべて読み終えても、`Receipt.Return` はまだ `ErrWouldBlock` を返します。別のワーカーが元の I/O 所有者へのアクセスを保ったまま、アドレス 2 から処理を引き継ぎます。最後の完了通知が処理されると、`Step` が受領票を返却します。判定は 1 回だけ届き、テストの出力には `records=0, receipts=0` と表示されます。

[TCP フレームの送信例](examples/framed/README.md) · [引き継ぎのテスト](examples/framed/send_test.go)

### 次の訪問まで鍵を持ち越す

返信用のフレームに空きができるのを待つ間に、ゲームの状況が変わったらどうなるでしょうか。ダンジョンでプレイヤーが持てる鍵は 1 本だけです。パーティーのメンバーは入場時間内に鍵を使って中に入れます。早く着いた場合は鍵を次回まで持ち越せます。

入場資格はプレイヤーが着いた時点でルームが判定します。[門のプログラム](examples/framed/gate/gate.koto)は、そのプレイヤーが鍵を持っているかどうかを覚えています。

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

2 つ目の `reduce` で得られる関数は `fn holding(v: Visit): Turn = Turn(v.mayEnter, !v.mayEnter);` です。すでに鍵を持っていれば、判定に必要なのは入場資格だけです。エンドポイントは引き続き `Visit` の両方のフィールドを受信します。

[ルーム](examples/framed/gate/room.go)は `tempo` でパーティーへの参加状況と入場時間の開始・終了を追跡します。プレイヤーが到着すると、[Go ブロック](compiler.md#embedding-go)の `NewVisit` が両方の条件を一度に読み取り、判定結果を `mayEnter` に記録します。ルームは `sess` で 1 件の `Visit` を送ります。`ReceiveBool` は最初に `foundKey` を返し、次の呼び出しまで `mayEnter` を保持します。

`koto compile` は Go の宣言と[生成したメソッド](examples/framed/gate/gate_koto.go)を一つのファイルにまとめます。返信時にメソッドが [`SendBool`](examples/framed/gate/host.go) を呼ぶと、ホストは `takt` を使って `kont` で中断した操作を `urex` に渡します。空きがなければ `iox.ErrWouldBlock` が返り、返信は保留になります。その間に入場時間が終わっても、再試行時に送る判定は変わりません。

門のロールは `foundKey` を受け取ると、その値を変数に束縛し、真偽を判定してから `mayEnter` を要求します。最初のコマンドでは、どの訪問でも[内部簡約が連続するのは最大 2 回](realization/roles.md#bound-internal-work)であることを確認します。I/O の待ち時間はこの上限に含まれません。

2 つ目のコマンドで[ループバックテスト](examples/framed/README.md#run)を実行するには、`io_uring` を有効にした Linux 6.18 以降と、データ競合の検出に使う C コンパイラが必要です。

```sh
koto check -max-silent 2 examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestGate$' -v .
```

[テスト](examples/framed/gate_test.go)では、2 回目の訪問中に入場時間が終わるまで、最初の返信の受領票を保持します。プレイヤーに届く結果は **閉、開、閉** の順です。2 回目に鍵を使い切ったので、次の入場時間には新しい鍵が必要です。[門のプログラムをコンパイルしてルールを検査する](examples/framed/README.md#carry-a-key-between-visits)

## Go のサービスと二つのクライアントを生成する

次は Go のサービスを介して 2 人で遊んでみましょう。Ada と Bo はどちらも最後のアイテムを希望しています。[テーブル](examples/framed/testdata/award/table.koto)は北の席を優先します。[Ada が北、Bo が南](examples/framed/testdata/award/round.json)なら、Bo の要求が先に届いても Ada が獲得します。

この設定から、[インポートして使える Go のサービス](realization/ports.md#run-a-role-inside-a-go-service)と[二つのクライアント用エンドポイント](realization/ports.md#portable-linked-endpoints)を生成します。サービスは `urex.Framed` を使い、クライアントの通信は各ホストが受け持ちます。

Linux 上で、[リポジトリのルート](#ソースからインストールする)から次のコマンドを実行します。一時的な Go モジュールでは、[フレーム送信の例と同じバージョンのランタイム](validation.md#check-the-go-modules)を使います。`GOWORK=off` を指定すると、上位ディレクトリのワークスペースがバージョンの選択に影響しません。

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

テーブルは 2 人に同じ結果を送ります。どちらも「Ada の勝ち」です。Ada のクライアントは、どの返信が自分宛てなのかをどう見分けるのでしょうか。

[リンク結果](realization/ports.md#bind-a-custom-transport)には、メッセージごとにやり取りの番号が記載されます。Ada 宛ての返信をテーブルが送るのは命令 `3`、クライアントが受け取るのは命令 `1` です。どちらも同じやり取りを指すので、番号は共通の `2` です。Bo 宛ての返信には `3` が割り当てられます。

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

実際のゲームでは、ホストがメッセージから結果を読み取り、接続から送信元を特定します。やり取りの番号はメッセージか元の要求から取得します。[2 人用の例](examples/framed/testdata/award/seats.mjs)では、プレイヤーごとに専用の接続で要求と返信を 1 回ずつやり取りします。`node examples/ports/channels.mjs` を実行すると、結果と一緒に番号を送る方法を確認できます。

### 失われた返信を届ける

テーブルが勝者を決めた後、最初の返信が失われたとします。I/O ランタイムはまだ送信バッファを使用中です。後任のワーカーは、アイテムを二重に配ることなく元の判定を届ける必要があります。

ホストがそれまでの呼び出しと配信の記録を報告すると、`koto link` が[残りの処理を計画](realization/ports.md#plan-a-route-change)します。両者に返信が届くまでランタイムが元のフレームを保持する場合、ホストには[少なくとも 2 つのバッファスロット](examples/framed/README.md#check-the-cost-of-the-retry)が必要です。一方に元のフレームを保持し、もう一方で Bo に返信してから Ada に再送します。

[実行例](examples/framed/README.md#retry-an-award-on-a-new-route)では、Go サーバーと TypeScript、WebAssembly のクライアントがこの順序で処理を進めます。Node.js 24 と [Linux の I/O 環境](examples/framed/README.md#run)が必要です。

```sh
sh examples/framed/award.sh
```

両方のクライアントが Ada の勝利を報告します。席を入れ替えると、どちらも Bo の勝利を報告します。いずれの場合も、元の I/O 所有者は最後の完了通知を処理してから最初のバッファを返却します。

すべてを Go で動かすには `sh examples/framed/native.sh` を実行し、[テーブルと 2 人のプレイヤーのプログラムを生成](examples/framed/README.md#generate-the-table-and-both-players)します。フレーム単位の通信とバイトストリームで同じラウンドを 1 回ずつプレーします。

[64 人で遊ぶ例](examples/framed/README.md#change-routes-with-an-award-in-flight)では、ホストが通信経路を変更する時点で、すでに 8 人が Ada の勝利を知っています。変更案は 2 つあり、どちらを選んでも勝者は同じです。ただし、これまでのやり取りと矛盾しないのは一方だけです。Koto は各中継役の進み具合を確認し、どの経路を使えるか、どのメッセージがまだ送られていないかを判断します。

## マルチプレイヤーの例

試合が次のラウンドに進むとき、新しいプレイヤーが参加するとき、ワーカーが交代するときに何を検査できるかを見ていきます。以下の例は、同じソースからビルドした CLI を使い、[リポジトリのルート](#ソースからインストールする)から実行してください。[ツールガイド](tooling.md) · [サンプル一覧](examples/INDEX.md)

| 目的 | 例 |
| --- | --- |
| ゲームを続ける | [PK を続けて蹴る](#pk-を続けて蹴る) · [キッカーのプログラムを切り替える](#ラウンドの途中で選手のプログラムを更新する) |
| プレイ中にルールを変える | [同点時の勝者の決め方を変える](realization/roles.md#change-a-rule-during-a-request) · [両者への送信中も確定した結果を保つ](examples/framed/README.md#change-a-tie-breaker-during-play) |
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

最初のゴールの直後に試合を止めてみましょう。キーパーは次に飛ぶ方向をもう送信しています。審判はそれを受け取ったでしょうか。通信相手ごとに送受信のキューを分けて、[3 人の記録](examples/penalty-kick/README.md#which-messages-are-still-in-flight)を再生します。

```sh
koto link -repeat -fifo -calls "$series/cut.json" "$series/series.json"
```

`in_flight` にはキーパーが飛ぶ方向（`true` は左）が残っています。この記録の再生には各キューに 1 ビットあれば十分です。`-fifo` を外すと、送信とそれに対応する受信が同時に成立する必要があります。もう一度実行すると、`role "keeper" action 3 (send to "referee")` と表示され、キーパーの 3 番目の操作に対応する受信がないことが分かります。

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

ロビーにいる 8 人全員の準備が整うとゲームを開始できます。6 つの集計役が票を二つずつまとめ、審判が木をたどって結果を全員に返します。[ロビーの定義](examples/lobby/inferred.json) では、各集計役と [審判](examples/lobby/referee/role.koto) が誰から票を受け取るかを指定します。残りの通信相手は Koto が推論します。

`koto link` で投票の結果を予測します。Go のホストは各メッセージと戻り値を予測と照合し（`-expect`）、実際の呼び出しを記録します（`-record-calls`）。

```sh
room=$(mktemp -d)
koto link examples/lobby/inferred.json > "$room/expected.json"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json \
  -expect "$room/expected.json" -record-calls "$room/calls.json" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

`player7` が `false` を投じたため、全 15 エンドポイントが `false` を返します。各集計役は同じプロセス内の別の Go ワーカーにエンドポイントを引き継ぎます。引き継ぎを含む一連の処理を確認するには、記録した呼び出しを同じロビーの定義と照合します。

```sh
koto link -calls "$room/calls.json" examples/lobby/inferred.json
```

Lean は、各票の送信者と受信者、送信と対応する受信の時間帯が重なっていたか、各参加者がセッションを閉じて投票用バッファを解放したかどうかを検査します。`koto/checked-calls/1` レポートの `calls_sha256` は、検査した記録を識別するダイジェストです。[同じ証明書で別の記録を検査する](examples/lobby/README.md#checking-a-recorded-room)

三つのコマンドすべてで `inferred.json` を [unanimous.json](examples/lobby/unanimous.json) に置き換えると、結果は `all_ready=true` になります。メッセージは 28 件、引き継ぎは 6 回のままです。

同じ役のまま、[容量に上限のあるキュー](examples/lobby/README.md#bounded-session-transport)で票を受け渡すこともできます。キューが満杯なら、ワーカーは送信を保留し、空きができたら再開します。[Go のホスト](examples/lobby/wire/port.go)は `tempo` でセッションの進行状況と投票用バッファの所有状態を同時に追跡します。`cove` で定義した条件により、セッションが閉じていて、かつホストがまだ所有している場合に限り、バッファを解放できます。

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
koto link -timeout 30m -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

`execution.roles` によると、ポーリング回数はプレイヤーが 7 回、コートが 6 回です。各操作は 2 回まで再試行できます。[呼び出しの記録](examples/ports/calls.json)を見ると、プレイヤーがバッファを引き渡せずに待っている間にワーカーが交代しています。交代後の再試行でも `"exchange":1` のままです。ホストがやり取りの番号を記録していれば、Koto は[その番号を計画と照合](realization/ports.md#record-and-replay-calls)します。

[プレイヤー側の最初の 6 件とコート側の最初の 2 件だけを再生](realization/ports.md#which-call-can-commit-next)してみましょう。コートにはすでにプレイヤーの手が伝わっていますが、プレイヤーはリクエスト 7 が完了するまでバッファを引き渡せません。

リクエストの処理中に別のワーカーが引き継ぐこともあります。[スコアボードの例](realization/ports.md#derive-a-handoff-table)では、`koto trace -updates` が送信側の表を生成し、新しいワーカーに必要な更新を特定します。[通信手段](realization/network.md)はホストが選びます。パイプ、容量に上限のあるセッションキュー、TCP のいずれでも同じ表を使えます。

引き継ぎ前に送った返答が、引き継ぎ後に届くこともあります。[2 人のプレイヤーの例](examples/ports/handoff.md#follow-replies-after-the-cut)では、配信報告の種類ごとに、該当する可能性のあるメッセージを `live.json` に列挙します。`koto handoff -monitor monitor.go live.json` を実行すると、引き継ぎ前の返答のうち、まだ届く可能性のあるものを追跡する Go のモニターが生成されます。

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

## 対応環境

最初の PK は Go と Lean があればローカルで再現でき、サーバーを起動する必要はありません。ブラウザー向けのクライアントの例では、Node.js 24 を使ってブラウザーの外で TypeScript と WebAssembly を実行します。[`urex` で実際に通信する Go の例](examples/framed/README.md#run)には、`io_uring` を有効にした Linux 6.18 以降が必要です。

## ライセンス

[MIT ライセンス](LICENSE)。© 2026 Robin He および [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/)。
