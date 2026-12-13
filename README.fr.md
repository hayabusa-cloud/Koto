# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Mesures de performance](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Rapports de couverture Go](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![Référence des commandes](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | **Français**

Koto est un langage de programmation système pour les interactions multijoueurs. Chaque participant dispose d’un petit programme, appelé *endpoint*, qui décrit les messages qu’il échange et les ressources qu’il possède.

Prenons un penalty. L’arbitre décide s’il y a but. Les deux joueurs doivent recevoir le même verdict, même si vous mettez le jeu à jour alors que l’un d’eux attend encore la réponse.

Vérifiez d’abord le programme de l’arbitre seul, puis reliez-le à ceux du tireur et du gardien pour voir ce que reçoit chaque joueur. Koto enregistre les programmes vérifiés sous forme de graphes d’instructions portables. C’est sa représentation intermédiaire (IR). À partir de ces graphes, vous pouvez générer le code de l’arbitre pour un serveur Go qui utilise les bibliothèques `code.hybscloud.com` et celui du tireur pour le navigateur.

[Jouer un penalty](#un-penalty-à-deux-joueurs) · [Travailler avec un agent de programmation](#travailler-avec-un-agent-de-programmation) · [Jouer une série de tirs au but](#jouer-une-série-de-tirs-au-but)

## Installation

Utilisez Go 1.27 ou une version ultérieure et [elan](https://lean-lang.org/install/). Ajoutez à votre `PATH` le répertoire où Go installe les exécutables (`GOBIN` ou, par défaut, `$(go env GOPATH)/bin`).

**À partir des sources.** Pour exécuter les exemples du dépôt, installez la version de Lean indiquée, le compilateur et le validateur depuis la racine du dépôt.

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

**Outil en ligne de commande publié.** Vous pouvez aussi essayer Koto sans cloner le dépôt. Partez d’un répertoire vide pour installer l’outil dans son propre module Go.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Le guide indique la commande `elan` qui correspond au compilateur installé. Exécutez-la, puis vérifiez votre installation avec `koto doctor`.

Si vous vérifiez plusieurs versions d’un programme, exécutez `export LAKE_ARTIFACT_CACHE=true` dans votre terminal. Lake pourra réutiliser la bibliothèque de preuves déjà compilée. Lean vérifiera le certificat de chaque version.

## Un penalty à deux joueurs

À la racine du dépôt, exécutez l’[exemple de penalty](examples/penalty-kick/round.json). Le tireur vise à gauche, le gardien plonge à droite et les deux joueurs reçoivent `true` car il y a but.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

Pour reproduire ce penalty vous-même, partez d’un répertoire vide. Enregistrez le programme de l’[arbitre](examples/penalty-kick/referee.koto) sous le nom `referee.koto`. Il y a but si le gardien plonge du mauvais côté. L’arbitre compare les deux directions une seule fois et envoie la même valeur de `goal` aux deux joueurs.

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

Lisez la première ligne du point de vue de l’arbitre. Chaque `?Bool` indique la réception d’un booléen, chaque `!Bool` l’envoi d’un booléen et `end` autorise la fermeture de la session.

### Vérifier un seul participant

Vous pouvez vérifier le programme de l’arbitre avant d’écrire ceux des joueurs. Le dernier `-` indique à Koto de lire le programme sur l’entrée standard. L’option `-json` produit un [rapport exploitable par un programme](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json - < referee.koto
```

Le rapport indique `Bool` pour `result_type` et `false` pour `residual.HasSession`. Quand l’arbitre renvoie son verdict, la session est fermée. Le serveur devra fournir les trois opérations indiquées dans `required_bindings` (`recv.bool`, `send.bool` et `close`).

### Essayer un but et un arrêt

Chaque joueur envoie une direction et attend le verdict. Enregistrez ce programme sous le nom `left.koto`. La valeur `true` signifie gauche et `false` signifie droite.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

Exportez les programmes de l’arbitre et du tireur sous forme de graphes `.kir`. Conservez chaque graphe avec son fichier `.proof.lean`. Pour le gardien, copiez le programme du tireur et changez la direction.

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

Enregistrez cette composition sous le nom `round.json`. Elle associe les graphes de l’arbitre et du tireur au fichier source du gardien.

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

L’arbitre reçoit d’abord le tir et répond d’abord au tireur. Comme chaque joueur envoie et reçoit un seul message, Koto déduit que les deux champs `null` désignent le gardien. [Comment Koto identifie les correspondants](realization/linking.md#which-peers-follow-from-the-declarations) · [Essayer une composition ambiguë](examples/penalty-kick/README.md)

Jouez deux fois. Au second tir, changez uniquement le côté où plonge le gardien.

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

Les deux dernières entrées de `messages` donnent les verdicts envoyés. Consultez `participants` pour connaître les valeurs de retour des trois programmes.

| Fichier | Tir | Plongeon | Les deux réponses | Les trois valeurs de retour |
| --- | --- | --- | --- | --- |
| `round.json` | Gauche | Droite | `true` | `true` |
| `save.json` | Gauche | Gauche | `false` | `false` |

La session précise que l’arbitre envoie deux booléens. Les deux tirs permettent de vérifier le sens de ces booléens. Le [test de la règle de jeu](examples/penalty-kick/round_test.go) couvre les quatre combinaisons possibles entre le tir et le plongeon.

## Travailler avec un agent de programmation

> Je tire à gauche. Si le gardien plonge à gauche, nous devons tous les deux voir un arrêt. S’il plonge à droite, nous devons tous les deux voir un but. Vérifie les deux cas avant de générer le code de l’arbitre en Go et celui du tireur pour le navigateur.

Donnez à l’agent la règle, les deux résultats attendus et la sortie de `koto guide`. Le [guide fourni avec Koto](AGENTS.md) contient les trois fichiers ci-dessus et les commandes pour les vérifier. Si votre projet contient déjà des consignes, conservez-les et demandez à l’agent de lire aussi le guide. Dans un nouveau répertoire vide, vous pouvez enregistrer le guide directement.

```sh
koto guide > AGENTS.md
```

Supposons qu’une modification remplace la règle par `let goal = true;`. Le programme de l’arbitre passe toujours la vérification de `koto check`, mais dès que l’agent exporte le graphe modifié, `save.json` donne un but. L’agent peut corriger uniquement `referee.koto`, le vérifier à nouveau et rejouer les deux tirs avec le graphe corrigé. Les programmes des joueurs restent inchangés.

## Générer le code du serveur et du client

Quand les deux tirs donnent les résultats attendus, vérifiez les graphes enregistrés et leurs preuves avec les deux fichiers sources. Générez ensuite chaque programme à partir du graphe désigné dans la manche.

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
```

Dans le paquet Go `endpoint` que vous venez de générer, `KotoOffer` indique au serveur la prochaine opération. L’hôte la tente et en transmet le résultat à `KotoNext`. Si l’entrée-sortie doit attendre, `committed = 0` laisse l’opération en suspens. Un serveur Go peut aussi relier ses opérations directement à la pile native, comme le fait l’émetteur de trames TCP avec `urex.Framed.TrySend`. [Appels de l’hôte](realization/endpoint-ir.md#project-to-a-host-driven-target) · [Liaison en Go](examples/framed/host.go)

Dans le navigateur, chargez `striker.wasm` ou importez le JavaScript issu de `striker.ts`. À son arrivée, transmettez la réponse de l’arbitre au joueur et affichez le verdict qu’il renvoie. Pour un client natif, `.cs` produit du code C# et `.hpp` un en-tête C++17. [Cibles pour le client](examples/penalty-kick/README.md#compile-the-striker-for-a-client)

Pour un serveur Go en réseau, ajoutez `code.hybscloud.com/urex` au module du serveur. Cette bibliothèque nécessite Linux 6.18 ou une version ultérieure avec `io_uring` activé. La chaîne de compilation Go standard suffit. Atomix Go est facultatif. [Installer les bibliothèques de l’hôte](AGENTS.md#install-the-host-runtime) · [Bibliothèques d’E/S pour Go](https://code.hybscloud.com/)

Exécutez les exemples suivants depuis la racine du dépôt Koto avec l’outil en ligne de commande compilé à partir des mêmes sources. [Guide des outils](tooling.md)

## Jouer une série de tirs au but

Au début de la série, le [gardien](examples/penalty-kick/series/keeper.koto) plonge à droite. Il change de côté après chaque but. Le [tireur](examples/penalty-kick/series/striker.koto) change de côté après chaque arrêt.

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

Avec `repeat`, chaque tour suit la même séquence de messages. L’instruction `become` transmet au tour suivant la direction choisie. Vérifiez la mise en forme, puis le programme du gardien, avant de relier les trois rôles.

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

Quatre instructions suffisent au gardien (`graph_nodes`). Pour chaque côté, il s’apprête à envoyer sa direction ou attend le verdict. Dans le rapport, `period` indique un but, un arrêt, un autre but et un autre arrêt. Les trois rôles retrouvent leur instruction de départ et [le cycle peut recommencer](realization/roles.md#carry-a-decision-into-the-next-turn).

Après quatre tirs, le gardien va de nouveau plonger à droite, mais il a encaissé deux buts. Une [nouvelle version qui compte les buts modulo quatre](realization/roles.md#move-to-the-state-reached-by-this-match) doit distinguer cet instant du début de la série. Pour ces deux programmes, `koto relocate -history` calcule une table que l’hôte peut suivre dès le premier tir en conservant un seul bit en plus de l’adresse de l’instruction.

Dans [Beacon](examples/beacon/README.md), l’arbitre envoie `Award` au premier joueur présent qui réclame la récompense. Il garde en mémoire le gagnant jusqu’à la fin de la manche. Si le gagnant renouvelle sa demande, il reçoit `Receipt`. Si l’autre joueur réclame la récompense, il reçoit `Refused`.

## Changer le programme d’un joueur en cours de manche

Revenons au penalty initial. Supposons que vous ajoutiez un mode d’entraînement au tireur. Il envoie le même tir, reçoit le même verdict, puis renvoie toujours `true`. Si le tir est déjà parti, à quel moment cette version peut-elle prendre la relève tout en renvoyant le résultat que devait donner le tireur initial ? `koto relocate` le vérifie pour chaque instruction de l’ancien programme.

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

```text
[null,null,2,3,null,null]
```

L’adresse de l’instruction dans l’ancien programme sert d’indice dans le tableau. Si l’on considère le seul programme du tireur, les deux issues restent possibles à l’adresse 1. Après un but, il peut changer de version à l’adresse 2, fermer la session et renvoyer `true`. Après un arrêt, l’entrée 4 vaut `null` car le tireur doit encore renvoyer `false` à son appelant. [Essayer la mise à jour](examples/penalty-kick/README.md#change-a-player-during-a-round) · [Ce que garantit une adresse de reprise](realization/endpoint-ir.md#resume-in-another-layout)

L’arbitre répond d’abord au tireur, puis au gardien. Si le tireur attend encore lorsque le gardien reçoit sa réponse, l’hôte sait que le verdict du tireur se trouve dans sa file. Pour remplacer son programme à l’adresse 1, la valeur de ce verdict compte aussi. Exécutez les trois participants en WebAssembly avec Node.js. [Essayer le changement avec un verdict en attente](examples/penalty-kick/README.md#switch-with-a-queued-verdict)

```sh
node examples/penalty-kick/queued-verdict.mjs
```

Les trois dernières lignes indiquent quelle version du tireur a terminé chaque tir et quelle valeur elle a renvoyée.

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

Les deux premières exécutions reproduisent le même but. Quand le rapport indique que la file contient `true`, l’hôte peut remplacer le tireur. Si la valeur reste inconnue, le programme doit encore pouvoir traiter les deux verdicts. Un `false` impose de garder le programme d’origine, car la version d’entraînement renverrait `true` pour un arrêt.

## Relier les participants d’un salon multijoueur

La même commande permet de relier un salon où huit joueurs votent pour décider s’ils sont prêts à commencer. Six tables regroupent les votes deux par deux, puis l’arbitre fait redescendre la décision jusqu’aux joueurs. La description du salon nomme certains correspondants et laisse Koto déduire les autres. Exécutez un salon et comparez les messages échangés et les valeurs de retour à la prédiction de Koto. [Description du salon](examples/lobby/inferred.json) · [Arbitre](examples/lobby/referee/role.koto)

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

Un joueur a voté `false`, donc tous les participants renvoient `false`. Chacune des six tables confie son programme en cours d’exécution à une autre goroutine.

Ce salon peut aussi utiliser des files `sess` de capacité bornée. Si une file est pleine, l’adaptateur conserve la suspension `kont` produite par `takt.Step` et retente le même envoi dès qu’une place se libère. L’hôte suit les échanges de la session et la libération du bulletin avec `tempo`. Avant de libérer le bulletin, il vérifie avec `cove` que la session est close et qu’il détient toujours le bulletin. [Transport sur des files bornées](examples/lobby/README.md#bounded-session-transport) · [Durée de vie du bulletin](examples/lobby/wire/port.go)

Dans un salon où les échanges sont en nombre fini, `koto link -fifo` détermine la capacité commune minimale des files d’attente qui permet à tous les participants de terminer. Utilisez `-placements` pour attribuer des capacités différentes selon les trajets. Dans le [relais cyclique](realization/roles.md#when-everyone-sends-first), trois files de même taille nécessitent chacune deux places. Une répartition 2–1–1 fonctionne aussi. [Dimensionner les files d’attente](realization/linking.md#buffered-delivery)

### Quand les joueurs arrivent et repartent

La composition du salon est fixe. Dans la [galerie](realization/discovery.md), Pip souhaite garder le même guide pendant qu’Aya et Bo s’en vont et que Cy arrive. Au début comme à la fin, Pip a la garantie d’avoir un guide de Grove. Si Cy arrive en premier, Pip pourrait entre-temps se retrouver avec un guide de Lantern.

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto place le départ d’Aya dans `handoff.wait_for` et l’arrivée de Cy dans `handoff.hold`. Selon ce plan, Cy peut entrer dès le départ d’Aya. Bo peut partir à tout moment. [Rejouez les changements](realization/discovery.md#did-the-host-follow-the-plan) avec `-applied` et consultez `applied.enabled` pour voir lesquels l’hôte peut appliquer ensuite.

## Relier un participant à son hôte

Un joueur peut partir alors que le serveur est en train d’envoyer un message. Même une fois le message lu, le moteur d’exécution peut encore utiliser le tampon de l’expéditeur. Comment l’hôte sait-il quand le libérer ?

### Vérifier un programme

Ce programme envoie `true`, attend un accusé de réception, ferme sa session et libère son tampon. [Source de l’échange](examples/compiler/exchange.koto)

```text
resource buffer payload;
session !Bool.?Unit.end;
send true;
recv Unit;
close;
release payload;
return true;
```

La déclaration `!Bool.?Unit.end` se lit de gauche à droite. `!Bool` indique l’envoi d’un booléen, `?Unit` la réception d’un accusé sans données, et `end` le moment où la session peut être fermée. Après `close`, le participant détient toujours `payload`. Il libère donc le tampon avant de renvoyer son résultat.

Vous pouvez vérifier l’échange avant de choisir un hôte. Koto indique le nombre d’opérations vérifiées et les ressources que le participant détient encore au moment de rendre son résultat.

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions; 0 residual resources; session present: false
```

Pour voir ce que vérifie la déclaration de session, copiez le fichier et remplacez `send true;` par `send ();`. Lancez `koto check` sur la copie. Le diagnostic `expected send Bool` désigne la ligne modifiée. La valeur `()` est de type `Unit`.

### Compiler et exécuter le programme

Une fois l’échange vérifié, associez chacune de ses quatre opérations à une méthode Go. Le fichier de liaison nomme les méthodes, et l’hôte en mémoire les implémente. Compilez le programme, vérifiez le fichier Go produit avec les mêmes sources et le même hôte, puis exécutez l’exemple. [Fichier de liaison](examples/compiler/host.json) · [Hôte Go](examples/compiler/exchange/host.go)

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

Le test Go vérifie la sortie `true [1 2 3 4]`. Le booléen est la valeur de retour. Les quatre nombres enregistrent, dans l’ordre, l’envoi, la réception, la fermeture et la libération du tampon. À côté du fichier Go, `koto compile` écrit un certificat Lean et consigne dans un fichier JSON les entrées qui ont servi à le vérifier. [Exemple Go exécutable](examples/compiler/exchange/exchange_test.go) · [Contrat entre le compilateur et l’hôte](compiler.md)

Avec cet hôte en mémoire et la chaîne de compilation Go utilisée pour le test, la méthode `Step` générée et sa version écrite à la main produisent les mêmes octets d’instructions et les mêmes entrées de relocalisation. La machine générée exécute les quatre opérations sans allouer de mémoire sur le tas. [Reproduire la comparaison en Go](examples/compiler/README.md#reproduce-cost-checks)

### Vérifier une trace d’exécution

L’hôte en mémoire répond immédiatement à chaque opération. Sur une socket, plusieurs tentatives peuvent être nécessaires pour recevoir un message. L’exemple d’écho fournit le code source `.koto`, un graphe d’instructions portable `.kir` et les réponses enregistrées de l’hôte. Vérifiez le graphe et rejouez ces réponses pour voir quelle valeur le programme renvoie à son correspondant. [Code de l’écho](examples/branching/echo.koto) · [IR portable](examples/branching/echo.kir) · [Événements enregistrés](examples/branching/trace.json)

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

La première tentative de réception signale `wouldBlock` et contient la valeur provisoire `true`. La suivante reçoit bien `false`, si bien que le programme renvoie `false` à son pair et rend cette même valeur comme résultat. La requête garde le tampon jusqu’à sa notification de fin. Dans le rapport JSON, `execution.source_done` indique si le programme est terminé et `execution.requests_drained` si toutes les requêtes d’E/S sont achevées.

Dans une copie de la trace, remplacez `"more": false` par `"more": true` dans la dernière notification. Koto refuse `release payload` parce que la requête utilise encore le tampon. Sur une connexion réelle, `urex` remet un reçu à l’émetteur dès qu’il accepte la trame. Même si le destinataire a déjà lu le dernier octet, `Receipt.Return` peut encore renvoyer `ErrWouldBlock`. L’appel ne réussit qu’une fois l’envoi terminé et la mémoire libérée par le moteur d’exécution. [Format des traces et vérification des prêts](realization/execution.md) · [Envoi de trames TCP](examples/framed/README.md)

## Lire la spécification

Pour un programme fini, Lean vérifie que le source et le graphe compilé proposent les mêmes actions et renvoient les mêmes valeurs s’ils reçoivent les mêmes réponses. Pour les [rôles récurrents](realization/roles.md#checking-a-cycle), la vérification porte sur toute suite finie d’interrogations. L’hôte pilote les E/S, ordonne l’exécution des participants et suit les prêts de ressources en cours. [Présentation du langage](KOTO.md) · [Noyau](kernel.md) · [Notation](notation.md) · [Preuves et hypothèses](correspondence.md)

L’hôte peut reprendre l’exécution dans une version révisée à une position vérifiée. Les E/S en cours restent à la charge de leur propriétaire initial. Si la suite des événements de chaque voie d’exécution est fixée, Koto peut déterminer jusqu’où chacune doit avancer avant de libérer un tampon partagé. [Passage de relais et responsabilité des E/S](realization/execution.md#worker-retries-at-a-surviving-custodian) · [Ordre de libération](realization/retirement.md) · [Vérification des reçus](realization/causality.md)

Pour une fonction auxiliaire qui termine, Koto peut aussi produire des appels directs aux fonctions de l’hôte. [Cibles disponibles](realization/endpoint-ir.md) · [Exemple de fonction auxiliaire](examples/pure.md#native-calls)

À la racine du dépôt, lancez `koto-validate` pour rejouer les vérifications du projet. L’architecture et la métathéorie décrivent le langage dans son ensemble et ses obligations de preuve. La borne sur le nombre de tentatives dépend du budget de relance de l’hôte. Le respect des échéances en temps réel demande une justification distincte. [Validation](validation.md) · [Bornes sur les tentatives](realization/progress.md) · [Architecture](architecture.md) · [Obligations de preuve](metatheory/properties.md) · [Index du dépôt](INDEX.md)

## Licence

[Licence MIT](LICENSE). © 2026 Robin He et [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
