# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Mesures de performance](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Rapports de couverture Go](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![Référence des commandes](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | **Français**

Koto est un langage de représentation intermédiaire pour les protocoles de jeux multijoueurs. Chaque participant a son propre programme, appelé *endpoint*, qui décrit les messages qu’il échange et les ressources qu’il possède.

Imaginez que vous souhaitiez ajouter des tirs au but à un jeu. Le tireur choisit de quel côté tirer, le gardien de quel côté plonger, et l’arbitre communique le résultat aux deux joueurs. Vous pouvez d’abord vérifier l’ordre des messages de l’arbitre indépendamment des joueurs. Reliez ensuite les trois programmes pour voir si les deux joueurs reçoivent le bon verdict, avant même de choisir un mode de transport.

Ces mêmes programmes servent à générer le code du serveur en Go et celui des clients. L’[exemple d’envoi d’une trame](#du-message-à-la-méthode-go) suit une instruction `send` jusqu’à l’appel direct à une méthode de l’hôte Go, qui transmet les données via le moteur d’exécution d’E/S de [code.hybscloud.com](https://code.hybscloud.com/).

[Installation](#installation) · [Premier penalty](#un-penalty-à-deux-joueurs) · [Agent de programmation](#travailler-avec-un-agent-de-programmation) · [Génération de code](#générer-le-code-du-serveur-et-du-client) · [Exemples multijoueurs](#exemples-multijoueurs) · [E/S en Go](#relier-un-participant-à-son-hôte) · [Spécification](#lire-la-spécification)

## Installation

Utilisez Go 1.27 ou une version ultérieure pour compiler les outils et [elan](https://lean-lang.org/install/) pour installer Lean. Ajoutez à votre `PATH` le répertoire où Go installe les exécutables (`GOBIN` ou, par défaut, `$(go env GOPATH)/bin`). Choisissez ensuite l’une des deux méthodes ci-dessous.

### Outil en ligne de commande seul

L’outil en ligne de commande suffit pour jouer le [premier penalty](#un-penalty-à-deux-joueurs) et générer le code du serveur et du client. Dans un répertoire vide, créez un module Go pour l’outil.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Le guide indique la commande `elan` qui correspond au compilateur installé. Exécutez-la, puis vérifiez votre installation avec `koto doctor`.

### À partir des sources

Les [exemples multijoueurs](#exemples-multijoueurs) et les [exemples d’E/S en Go](#relier-un-participant-à-son-hôte) utilisent les fichiers du dépôt. Depuis la racine du dépôt, installez la version de Lean indiquée, l’outil en ligne de commande et le validateur.

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

Pour vérifier l’installation, jouez le [penalty fourni](examples/penalty-kick/round.json). Le tireur vise à gauche, le gardien plonge à droite et les deux joueurs reçoivent `true` car il y a but.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

## Un penalty à deux joueurs

Le tireur et le gardien choisissent chacun un côté. S’ils choisissent des côtés différents, il y a but (`true`). Sinon, le gardien arrête le tir (`false`).

### Vérifier un seul participant

Dans un nouveau répertoire, enregistrez le [programme de l’arbitre](examples/penalty-kick/referee.koto) sous le nom `referee.koto`. L’arbitre calcule `goal` une seule fois et envoie le résultat à chacun des deux joueurs.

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

Lisez `session` du point de vue de l’arbitre. Les deux `?Bool` correspondent aux choix qu’il reçoit et les deux `!Bool` aux verdicts qu’il envoie. À `end`, il peut fermer la session.

Si vous vérifiez plusieurs versions d’un programme, exécutez `export LAKE_ARTIFACT_CACHE=true` dans votre terminal. Lake pourra réutiliser la bibliothèque de preuves déjà compilée. Lean vérifiera le certificat de chaque version.

Vérifiez l’arbitre avant d’écrire les programmes des joueurs. Le `-` final indique que le code est lu sur l’entrée standard. L’option `-json` produit un [rapport structuré](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json - < referee.koto
```

Le rapport indique `Bool` pour `result_type` et `false` pour `residual.HasSession`. L’arbitre renvoie un booléen après avoir fermé la session. La liste `required_bindings` indique les opérations à fournir par l’hôte (`recv.bool`, `send.bool` et `close`).

### Essayer un but et un arrêt

Chaque joueur envoie une direction et attend le verdict. Enregistrez ce programme sous le nom `left.koto`. La valeur `true` signifie gauche et `false` signifie droite.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

Exportez les programmes de l’arbitre et du tireur avec `koto ir`. Chaque fichier `.kir` contient le code source `.koto` et un graphe d’instructions portable. Conservez le fichier avec son certificat, par exemple `referee.kir.proof.lean`. Pour le gardien, copiez le programme du joueur et inversez la direction.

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

Jouez le même tir deux fois. Pour le deuxième essai, changez uniquement le côté où plonge le gardien.

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

Faites maintenant diverger les verdicts. Dans une copie du programme de l’arbitre, remplacez la première réponse (ligne 5) par `send true;`. Rejouez le tir arrêté avec cette copie.

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]kir/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

Le tireur vise à gauche dans les trois cas. Dans chaque rapport, lisez `value.Bool` dans les deux dernières entrées de `messages`. Chaque joueur renvoie la réponse qu’il reçoit. La valeur renvoyée par l’arbitre figure dans `participants`.

| Fichier | Plongeon | Réponse au tireur | Réponse au gardien | Retour de l’arbitre |
| --- | --- | --- | --- | --- |
| `round.json` | Droite | `true` | `true` | `true` |
| `save.json` | Gauche | `false` | `false` | `false` |
| `split.json` | Gauche | `true` | `false` | `false` |

Les trois cas passent les vérifications du protocole. Dans `split.json`, l’arbitre envoie deux booléens dans l’ordre prévu, mais annonce un but au tireur alors que le gardien a arrêté le tir. C’est la règle du jeu qui exige que les deux réponses concordent. Le [test d’arbitrage](examples/penalty-kick/round_test.go) couvre les quatre combinaisons de tir et de plongeon.

### Travailler avec un agent de programmation

Confiez à l’agent un seul programme et une règle qu’il pourra vérifier à l’envoi comme à la réception. Demandez-lui de lire les consignes du projet et le [guide](AGENTS.md) fourni par `koto guide`. Si le projet ne contient pas encore de fichier `AGENTS.md`, vous pouvez y enregistrer le guide directement.

```sh
koto guide > AGENTS.md
```

> Vérifie `referee.koto` sans modifier les programmes des joueurs. Pour un tir à gauche, on attend un arrêt avec `save.json` et un but avec `round.json`. Compare les deux réponses et les trois valeurs renvoyées au verdict attendu. Indique quel joueur reçoit une réponse erronée dans `split.json`. Une fois les deux cas d’origine validés, génère le code Go de l’arbitre et le client web du tireur.

Les deux configurations d’origine utilisent `referee.kir`. Après chaque modification du code source, régénérez ce graphe avant de rejouer les deux tirs. Sinon, l’éditeur de liens utilisera encore l’ancienne version de l’arbitre.

```sh
koto check referee.koto
koto ir -o referee.kir referee.koto
koto link round.json
koto link save.json
```

## Générer le code du serveur et du client

Reprenez les programmes d’origine de l’arbitre et du tireur. La commande `koto ir -check` vérifie que chaque graphe et son certificat correspondent au code source actuel. Avec `koto target`, l’extension du fichier de sortie détermine le langage ou le format binaire.

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
```

| Cible | Utilisation du code généré |
| --- | --- |
| Serveur Go | `go build referee.go` vérifie que le paquet `endpoint` généré se compile. |
| Navigateur | Chargez directement `striker.wasm` ou importez le JavaScript issu de `striker.ts`. Envoyez la direction du tir, transmettez la réponse de l’arbitre au tireur et affichez le verdict qu’il renvoie. |
| [Client natif](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | Choisissez l’extension `.cs` pour du code C# ou `.hpp` pour un en-tête C++17. |

Les cinq cibles exposent les [deux mêmes fonctions](realization/endpoint-ir.md#project-to-a-host-driven-target). Commencez à l’adresse 0 et appelez `KotoOffer` pour connaître la prochaine opération ou la valeur finale. Après chaque tentative, transmettez le résultat à `KotoNext` pour obtenir l’adresse de l’instruction suivante. Si l’opération d’E/S risque de bloquer, `committed = 0` laisse l’adresse inchangée. L’hôte garde la trace des octets déjà transférés.

Sur un serveur Go, vous pouvez associer les opérations aux méthodes de l’hôte à la compilation. La méthode `Step` générée par `koto compile` les appelle directement. L’[émetteur de trames](#du-message-à-la-méthode-go) utilise `code.hybscloud.com/urex` pour envoyer une trame, fermer la sortie et libérer le tampon. [Installer les bibliothèques de l’hôte](AGENTS.md#install-the-host-runtime) · [Bibliothèques d’E/S en Go](https://code.hybscloud.com/)

## Exemples multijoueurs

Revenez à la [racine du dépôt](#à-partir-des-sources) et utilisez l’outil compilé à partir de ces sources. Vous pouvez jouer une série de tirs au but, [changer le programme d’un joueur en cours de manche](#changer-le-programme-dun-joueur-en-cours-de-manche) ou [relier les 15 participants d’un salon](#relier-les-participants-dun-salon-multijoueur). [Guide des outils](tooling.md) · [Index des exemples](examples/INDEX.md)

### Jouer une série de tirs au but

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

`repeat` définit la séquence de messages de chaque tour. `become` transmet au tour suivant la direction choisie par le gardien. Les commandes suivantes vérifient la mise en forme et le programme du gardien, puis relient les trois rôles.

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

Le graphe du gardien comporte quatre instructions (`graph_nodes`). À chaque côté correspondent deux instructions, l’une pour envoyer la direction du plongeon, l’autre pour recevoir le verdict. Dans le rapport de liaison, `period` indique un but, un arrêt, un autre but et un autre arrêt. Les trois rôles retrouvent leur instruction de départ et [le cycle peut recommencer](realization/roles.md#carry-a-decision-into-the-next-turn).

Après quatre tirs, le gardien va de nouveau plonger à droite, mais il a encaissé deux buts. Une [nouvelle version qui compte les buts modulo quatre](realization/roles.md#move-to-the-state-reached-by-this-match) doit distinguer cet instant du début de la série. Pour ces deux programmes, `koto relocate -history` calcule une table que l’hôte peut suivre dès le premier tir en conservant un seul bit en plus de l’adresse de l’instruction.

Dans [Beacon](examples/beacon/README.md), l’arbitre envoie `Award` au premier joueur présent qui réclame la récompense. Il garde en mémoire le gagnant jusqu’à la fin de la manche. Si le gagnant renouvelle sa demande, il reçoit `Receipt`. Si l’autre joueur réclame la récompense, il reçoit `Refused`.

### Changer le programme d’un joueur en cours de manche

La [version d’entraînement du tireur](examples/penalty-kick/practice.koto) envoie le même tir et reçoit le même verdict que la version d’origine. Elle renvoie toujours `true`, même après un arrêt. `koto relocate` examine chaque instruction pour déterminer où un changement de version préserverait les opérations restantes et la valeur de retour.

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

```text
[null,null,2,3,null,null]
```

Prenez comme indice l’adresse de l’instruction d’origine, en commençant à zéro. À l’adresse 1, le tireur attend encore. Les deux verdicts restent possibles, donc l’entrée vaut `null`. Après un but, l’entrée 2 permet à la version d’entraînement de reprendre à l’adresse 2, de fermer la session et de renvoyer `true`. Après un arrêt, l’entrée 4 vaut `null` car le tireur doit renvoyer `false`. [Essayer la mise à jour](examples/penalty-kick/README.md#change-a-player-during-a-round) · [Ce que garantit une adresse de reprise](realization/endpoint-ir.md#resume-in-another-layout)

L’arbitre répond d’abord au tireur. Si le gardien a reçu le verdict alors que le tireur attend encore, la réponse destinée au tireur est déjà dans sa file. `koto link -replace` peut en tenir compte. Exécutez les [trois programmes WebAssembly](examples/penalty-kick/README.md#switch-with-a-queued-verdict) avec Node.js.

```sh
node examples/penalty-kick/queued-verdict.mjs
```

Les trois dernières lignes indiquent quelle version du tireur a terminé chaque tir et quelle valeur elle a renvoyée.

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

Les deux premiers tirs sont des buts. Ce qui change, c’est l’information disponible à l’adresse 1. Une fois la réponse reçue par le gardien, le rapport de l’arbitre confirme que le tireur lira `true`. L’hôte peut alors changer de programme. Sans ce rapport, ou si la réponse en attente indique un arrêt, il conserve le programme d’origine.

### Relier les participants d’un salon multijoueur

Huit joueurs votent pour décider si la partie peut commencer. Six tables regroupent les votes deux par deux, puis l’arbitre fait redescendre la décision jusqu’aux joueurs. La description du salon nomme certains correspondants et laisse Koto déduire les autres. Utilisez `koto link` pour prédire les messages et les valeurs de retour, puis exécutez l’hôte en Go pour vérifier ces prédictions. [Description du salon](examples/lobby/inferred.json) · [Arbitre](examples/lobby/referee/role.koto)

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

`player7` vote `false`, donc les 15 participants renvoient `false`. Chacune des six tables transfère son programme en cours d’exécution à une autre goroutine du même processus. En remplaçant `inferred.json` par [unanimous.json](examples/lobby/unanimous.json) dans les deux commandes, on obtient `all_ready=true`. Les deux exécutions comptent 28 messages et six passages de relais.

Les mêmes participants peuvent échanger leurs bulletins dans des files de capacité limitée. Si une file est pleine, la goroutine conserve l’envoi en attente et le reprend dès qu’une place se libère. Avant de libérer le tampon du bulletin, l’hôte vérifie que la session est close et qu’il détient toujours le tampon. [Transport sur des files bornées](examples/lobby/README.md#bounded-session-transport) · [Durée de vie du bulletin](examples/lobby/wire/port.go)

Dans un salon où les échanges sont en nombre fini, `koto link -fifo` détermine la capacité commune minimale des files d’attente qui permet à tous les participants de terminer. Utilisez `-placements` pour attribuer des capacités différentes selon les trajets. Dans le [relais cyclique](realization/roles.md#when-everyone-sends-first), trois files de même taille nécessitent chacune deux places. Une répartition 2–1–1 fonctionne aussi. [Dimensionner les files d’attente](realization/linking.md#buffered-delivery)

### État à conserver lors du passage de relais

Lors d’une [révision du score](examples/lobby/README.md#choosing-a-referee-at-handoff), l’inspecteur appelle toujours `inspect`. S’il poursuit la révision jusqu’au bout, il peut oublier le nombre de réponses reçues. S’il peut passer le relais à l’un ou l’autre des arbitres, ce nombre compte. L’un répète `camera, score` et l’autre `camera, camera, score`.

Les deux cycles coïncident toutes les six réponses. À partir des [passages de relais autorisés](examples/lobby/referee/routes.json), Koto déduit que l’inspecteur doit conserver le nombre de réponses modulo six en plus de la valeur courante. [Interpréter le résultat](examples/pure.md#keeping-a-review-ready-for-another-move)

### Quand les joueurs arrivent et repartent

La composition du salon est fixe. Dans la [galerie](realization/discovery.md), Pip souhaite garder le même guide pendant qu’Aya et Bo s’en vont et que Cy arrive. Au début comme à la fin, Pip a la garantie d’avoir un guide de Grove. Si Cy arrive en premier, Pip pourrait entre-temps se retrouver avec un guide de Lantern.

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto place le départ d’Aya dans `handoff.wait_for` et l’arrivée de Cy dans `handoff.hold`. Selon ce plan, Cy peut entrer dès le départ d’Aya. Bo peut partir à tout moment. [Rejouez les changements](realization/discovery.md#did-the-host-follow-the-plan) avec `-applied` et consultez `applied.enabled` pour voir lesquels l’hôte peut appliquer ensuite.

### Rejouer un tour des deux côtés

Un [joueur](examples/ports/player.koto) envoie `Play(Turn(Scout, true))`, puis transmet le tampon au [terrain](examples/ports/court.koto). Le terrain répond `Scout`. Les deux parties peuvent s’accorder sur le coup joué et se contredire sur un point essentiel. Le joueur était-il prêt ? Utilisez les [appels enregistrés](realization/ports.md#check-a-running-game) pour vérifier le message entier et le transfert du tampon.

```sh
koto link -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

Chaque opération peut être retentée deux fois. Dans `execution.roles`, on compte sept appels côté joueur et six côté terrain. [Rejouez les six premiers événements du joueur et les deux premiers du terrain](realization/ports.md#which-call-can-commit-next). Le terrain connaît déjà le coup joué. Le joueur doit encore attendre la fin de la requête 7 pour transmettre le tampon.

Une autre goroutine peut prendre le relais alors que des requêtes sont encore en cours. Dans l’[exemple du tableau de score](realization/ports.md#derive-a-handoff-table), `koto trace -updates` construit une table pour l’émetteur et détermine quelles mises à jour la nouvelle goroutine doit recevoir. L’hôte choisit le [transport](realization/network.md). Les mêmes tables fonctionnent avec un tube, une file de session de capacité limitée ou une connexion TCP.

Une réponse envoyée avant le passage de relais peut arriver après. Dans l’[exemple à deux joueurs](examples/ports/handoff.md#follow-replies-after-the-cut), `live.json` indique à quels messages chaque confirmation de livraison peut correspondre. Exécutez `koto handoff -monitor monitor.go live.json` pour générer un moniteur en Go qui détermine quelles réponses antérieures peuvent encore arriver.

## Relier un participant à son hôte

Le destinataire doit savoir quelles réponses peuvent encore arriver. L’émetteur doit savoir quand il pourra réutiliser le tampon. Même une fois le message entièrement lu par le destinataire, le moteur d’exécution d’E/S peut encore utiliser le tampon.

Exécutez les exemples à la [racine du dépôt](#à-partir-des-sources). Vous pouvez utiliser un [hôte en mémoire](#vérifier-un-programme), rejouer un [échange enregistré](#vérifier-une-trace-dexécution) ou exécuter l’[émetteur TCP sur `urex`](#exécuter-lémetteur-avec-urex).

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

Ici, `?Unit` indique la réception d’un accusé de réception sans données. Après `close`, l’endpoint possède encore `payload`. Il doit libérer le tampon avant de renvoyer le résultat.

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

Dans une copie de la trace, remplacez `"more": false` par `"more": true` dans la dernière notification. Koto refuse `release payload` parce que la requête utilise encore le tampon. [Format des traces et vérification des prêts](realization/execution.md)

### Du message à la méthode Go

Un bit suffit à l’arbitre pour communiquer le résultat d’un penalty. Au moment où le joueur le reçoit, le moteur d’exécution peut encore utiliser le tampon d’envoi du serveur. L’[émetteur](examples/framed/send.koto) traite donc la fermeture de la sortie et la libération du tampon comme deux opérations distinctes.

```text
resource buffer payload;
session !Bool.end;
send true;
close;
release payload;
return true;
```

`koto ir` produit quatre instructions. À partir du [fichier de liaison](examples/framed/host.json), `koto compile` génère une méthode `Step` qui appelle directement l’[hôte en Go](examples/framed/host.go) et renvoie `(progress, result, done, err)`. L’hôte implémente les trois opérations d’E/S avec `urex`.

| Adresse | Instruction dans `send.kir` | Code Go généré | Méthode de `urex` |
| ---: | --- | --- | --- |
| 0 | `["send",true,1]` | `host.SendBool(true)` | `Framed.TrySend` |
| 1 | `["close",2]` | `host.CloseOutput()` | `Framed.End` |
| 2 | `["release",0,3]` | `host.ReleasePayload()` | `Receipt.Return` |
| 3 | `["return",true]` | `return 0, true, true, nil` | — |

`Framed.TrySend` renvoie un reçu dès qu’il accepte la trame. La fermeture de la sortie empêche de nouveaux envois. Le reçu permet à l’hôte de déterminer quand il peut libérer le tampon.

Dans `["release",0,3]`, `0` désigne la première ressource, `payload`, et `3` l’adresse à atteindre en cas de succès. Si `Receipt.Return` renvoie `ErrWouldBlock`, `Step` reste à l’adresse 2. L’appel suivant tente à nouveau de libérer le tampon sans renvoyer le verdict. Dès que la libération réussit, le même appel renvoie `true` avec `done` à vrai.

### Exécuter l’émetteur avec urex

Dans le [test de l’émetteur](examples/framed/send_test.go), l’hôte utilise délibérément 8 193 octets pour représenter `true`. Les 8 192 premiers remplissent un bloc à eux seuls. Le dernier occupe un second bloc, ce qui permet de suspendre le test juste avant le traitement de la dernière notification de fin d’E/S.

Sous Linux 6.18 ou version ultérieure avec `io_uring` activé, exécutez ces commandes depuis la racine du dépôt. La chaîne de compilation Go standard suffit, avec un compilateur C pour la détection des accès concurrents. Atomix Go est facultatif.

Ces commandes compilent `send.kir` dans une copie temporaire du [module d’exemple](examples/framed/go.mod), vérifient le code Go généré à partir du graphe et de l’hôte, puis comparent l’émetteur à une version écrite à la main sur une connexion TCP locale.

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

Le destinataire a lu les 8 193 octets et `Receipt.Return` renvoie encore `ErrWouldBlock`. Une autre goroutine peut reprendre à l’adresse 2 si elle garde accès au propriétaire initial des E/S. Une fois le tampon libéré par le moteur d’exécution, l’appel suivant à `Step` rend le reçu à `urex` et se termine avec la valeur `true`. Le destinataire reçoit une seule trame. [Émetteur de trames TCP](examples/framed/README.md) · [Test du passage de relais](examples/framed/send_test.go)

## Lire la spécification

Pour les endpoints finis avec des séquences et des branchements, Lean vérifie qu’à réponses identiques, le code source et le graphe proposent les mêmes opérations et renvoient les mêmes valeurs. Pour les [rôles récurrents](realization/roles.md#checking-a-cycle), la comparaison porte sur toute suite finie d’appels.

L’hôte planifie l’exécution des participants, gère les E/S et suit les prêts de ressources en cours. La borne sur le nombre d’appels dépend du nombre de tentatives autorisées. Pour garantir un délai réel, il faut aussi borner la durée des appels et le temps d’attente de chaque participant avant son exécution.

Une nouvelle version de l’endpoint peut reprendre à une instruction vérifiée tandis que le propriétaire initial des E/S traite les requêtes en cours. Pour une suite d’événements fixée sur chaque voie d’exécution, Koto peut déduire jusqu’où chacune doit avancer avant que l’hôte puisse libérer un tampon partagé.

Exécutez `koto-validate -timeout 2h` à la racine du dépôt pour vérifier la distribution autonome. Les documents ci-dessous présentent le langage dans son ensemble, les résultats démontrés et les hypothèses dont ils dépendent.

| Sujet | Documentation |
| --- | --- |
| Langage | [Présentation du langage](KOTO.md) · [Noyau](kernel.md) · [Notation](notation.md) · [Preuves et hypothèses](correspondence.md) |
| Exécution | [Passage de relais et responsabilité des E/S](realization/execution.md#worker-retries-at-a-surviving-custodian) · [Ordre de libération](realization/retirement.md) · [Vérification des reçus](realization/causality.md) |
| Génération de code | [Cibles disponibles](realization/endpoint-ir.md) · [Une fonction auxiliaire qui appelle directement l’hôte](examples/pure.md#native-calls) |
| Vérifications et limites | [Validation](validation.md) · [Bornes sur les tentatives](realization/progress.md) · [Architecture](architecture.md) · [Obligations de preuve](metatheory/properties.md) · [Index du dépôt](INDEX.md) |

## Licence

[Licence MIT](LICENSE). © 2026 Robin He et [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
