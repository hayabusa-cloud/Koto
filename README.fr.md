# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Mesures de performance](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Rapports de couverture Go](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![Référence des commandes](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | **Français**

Compilez des protocoles multijoueurs en Go, C#, C++17, TypeScript et WebAssembly.

## Présentation

Koto est une représentation intermédiaire typée (IR) et un compilateur pour composer des protocoles multijoueurs sur des systèmes d’E/S qui signalent la fin de chaque opération.

Commencez par un seul participant. Son programme, appelé *endpoint*, décrit les messages qu’il envoie et reçoit, leur ordre et les ressources dont il a la charge. Vous pouvez vérifier chaque programme séparément, puis les relier pour simuler une manche sans avoir à configurer de serveur.

Prenons un [penalty](#un-penalty-à-deux-joueurs). Si l’arbitre oublie une réponse, `koto check` peut le détecter avant même que vous écriviez les programmes des joueurs. L’arbitre pourrait pourtant annoncer « But » au tireur et « Arrêt » au gardien. Les deux réponses sont des booléens valides. Avec `koto link`, vous pouvez suivre le tir, le plongeon et les deux réponses, puis [comparer chaque verdict à la règle du jeu](#comparer-les-verdicts).

Si la manche se déroule comme prévu, vous pouvez [générer le code du serveur et des clients](#générer-le-code-du-serveur-et-du-client) à partir de ces mêmes programmes. Le code généré décide quoi envoyer et quand attendre. Votre application se charge des E/S. Dans [l’exemple en réseau](#générer-un-service-go-et-deux-clients), deux clients, l’un en TypeScript et l’autre en WebAssembly, se disputent le dernier objet par l’intermédiaire d’un service Go qui utilise `urex`, le moteur d’E/S de [code.hybscloud.com](https://code.hybscloud.com/).

[Installer Koto](#installation) · [Jouer une manche](#un-penalty-à-deux-joueurs) · [Travailler avec un agent](#travailler-avec-un-agent-de-programmation) · [Relier un hôte](#relier-un-participant-à-son-hôte) · [Autres exemples](#exemples-multijoueurs) · [Spécification](#lire-la-spécification) · [Plateformes](#plateformes-prises-en-charge)

## Installation

Installez Go 1.27 ou une version ultérieure ainsi qu’[elan](https://lean-lang.org/install/), le gestionnaire de versions de Lean. Ajoutez le répertoire des exécutables Go (`GOBIN` ou, par défaut, `$(go env GOPATH)/bin`) à votre `PATH`.

Choisissez l’une des deux méthodes d’installation ci-dessous. Koto utilise Lean pour vérifier le certificat de chaque programme. La première compilation peut prendre plusieurs minutes. Pour réutiliser la bibliothèque de preuves lors des vérifications suivantes, définissez cette variable dans votre terminal.

```sh
export LAKE_ARTIFACT_CACHE=true
```

### Outil en ligne de commande seul

Pour essayer le penalty sans cloner le dépôt, installez la version publiée de l’outil en ligne de commande dans un répertoire vide. Pour suivre tout le tutoriel, [compilez l’outil à partir des sources](#à-partir-des-sources) qui accompagnent les exemples.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
GOWORK=off go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Exécutez la commande `elan toolchain install` indiquée par `koto guide`, puis lancez `koto doctor` pour vérifier que les outils sont disponibles. Vous pouvez ensuite [jouer le premier tour](#un-penalty-à-deux-joueurs) sans compiler Koto à partir des sources.

### À partir des sources

Pour l’[exercice avec un agent de programmation](#travailler-avec-un-agent-de-programmation), le [service Go](#générer-un-service-go-et-deux-clients) et les [exemples multijoueurs](#exemples-multijoueurs), lancez ces commandes à la racine du dépôt.

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

Avant d’écrire du code, essayez le [penalty fourni](examples/penalty-kick/round.json). Le tireur vise à gauche et le gardien plonge à droite. Les deux dernières entrées de `messages` contiennent `true`, qui indique un but.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

## Un penalty à deux joueurs

Le tireur vise à gauche et le gardien plonge du même côté. Les deux joueurs devraient voir « Arrêt ». Si le gardien plonge à droite, les deux devraient voir « But ».

### Vérifier un seul participant

Chaque joueur envoie une direction (`true` pour la gauche, `false` pour la droite). L’arbitre répond par un verdict (`true` pour un but, `false` pour un arrêt). Dans un nouveau répertoire, enregistrez le [programme de l’arbitre](examples/penalty-kick/referee.koto) sous le nom `referee.koto`.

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

La première ligne déclare le *type de session* de l’arbitre. Il se lit de gauche à droite. Chaque `?Bool` indique qu’il doit recevoir un booléen et chaque `!Bool` qu’il doit en envoyer un. Une fois à `end`, il peut fermer la session.

Le tireur marque si les directions diffèrent. L’arbitre calcule `goal` une seule fois avec `shotLeft != diveLeft`, envoie le résultat aux deux joueurs et renvoie cette même valeur à la fin de la session.

Vérifiez le programme de l’arbitre avant d’écrire ceux des joueurs. L’option `-json` produit un [rapport structuré](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json referee.koto
```

Vérifiez que `result_type` vaut `Bool` et que `residual.HasSession` vaut `false`. L’arbitre ferme la session et renvoie un booléen.

Supprimez maintenant la première réponse sans modifier le fichier. Le `-` final indique à Koto de lire le programme modifié sur l’entrée standard.

```sh
sed '5d' referee.koto | koto check -
```

Koto signale `close requires the end session`. Il reste une réponse à envoyer.

### Essayer un but et un arrêt

Chaque joueur envoie une direction et renvoie la décision de l’arbitre comme résultat. Enregistrez le programme du joueur qui choisit la gauche dans `left.koto`.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

Le tireur vise à gauche. Copiez le programme pour le gardien et changez la valeur envoyée pour le faire plonger à droite.

```sh
sed 's/send true;/send false;/' left.koto > right.koto
```

Le type de session de l’arbitre indique qu’il doit recevoir deux booléens. Lequel représente le tir ? La configuration suivante associe un programme à chaque rôle et indique à Koto de qui vient le premier message. Enregistrez-la sous le nom `round.json` dans le même répertoire que les trois programmes.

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

Les entrées de `peers` suivent l’ordre des échanges de l’arbitre. Il lit d’abord le choix du tireur et lui répond en premier. Comme chaque joueur envoie et reçoit un seul message, Koto peut [déduire que les deux entrées `null` désignent le gardien](realization/linking.md#which-peers-follow-from-the-declarations). Le [guide du penalty](examples/penalty-kick/README.md) montre ce qui se passe lorsque deux affectations sont possibles.

Lancez `koto link` pour voir le but. Donnez ensuite au gardien le même programme qu’au tireur. Tous deux choisissent la gauche et le gardien arrête le tir.

```sh
koto link round.json
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link save.json
```

### Comparer les verdicts

Que se passe-t-il si l’arbitre envoie les deux réponses mais se trompe dans l’une d’elles ? Rejouez l’arrêt avec une copie du programme de l’arbitre qui annonce toujours « But » au tireur.

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]koto/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

Les deux commandes réussissent. `koto check` confirme que l’arbitre envoie deux booléens dans l’ordre prévu. `koto link` montre que chaque joueur en reçoit un. Pour vérifier que l’arbitre applique bien la règle du jeu, examinez les valeurs consignées dans le rapport.

Les deux premières entrées de `messages` indiquent la direction du tir et celle du plongeon. Si elles coïncident, les deux réponses doivent valoir `false`. Sinon, elles doivent valoir `true`. Dans les deux dernières entrées, vérifiez la valeur `value.Bool` de chaque destinataire (`recipient`). La valeur renvoyée par l’arbitre figure dans `participants`.

| Fichier | Tir / plongeon | Résultat attendu | Réponse au tireur | Réponse au gardien | Retour de l’arbitre |
| --- | --- | --- | --- | --- | --- |
| `round.json` | Gauche / droite | But (`true`) | `true` | `true` | `true` |
| `save.json` | Gauche / gauche | Arrêt (`false`) | `false` | `false` | `false` |
| `split.json` | Gauche / gauche | Arrêt (`false`) | `true` | `false` | `false` |

Dans `split.json`, l’arbitre renvoie le bon résultat mais transmet une réponse erronée au tireur. Il suffit de comparer les réponses pour constater qu’elles diffèrent. En vérifiant chacune d’elles à partir du tir et du plongeon, vous pouvez aussi repérer un arbitre qui annonce « But » aux **deux** joueurs après un arrêt.

Pour chacune des quatre combinaisons de tir et de plongeon, le [test de la règle du jeu](examples/penalty-kick/round_test.go) compare les deux réponses et les trois valeurs de retour à `shotLeft != diveLeft`. Pour tester les programmes fournis, exécutez `GOWORK=off go test -v ./examples/penalty-kick` à la racine du dépôt.

## Générer le code du serveur et du client

Compilez maintenant les trois programmes de `round.json` pour des plateformes différentes. Choisissez Go pour l’arbitre côté serveur, TypeScript pour le tireur et WebAssembly pour le gardien. L’extension du fichier de sortie détermine la cible.

```sh
koto compile -o referee.go referee.koto
koto compile -o striker.ts left.koto
koto compile -o keeper.wasm right.koto

koto check -target referee.go referee.koto
koto check -target striker.ts left.koto
koto check -target keeper.wasm right.koto
go build referee.go
```

Pour chaque endpoint, `koto check -target` vérifie le fichier généré et sa preuve par rapport au code source Koto. L’application qui exécute l’endpoint est son *hôte*. L’hôte choisit la connexion, effectue les E/S et indique à l’endpoint quand il peut avancer.

| Cible | Utilisation du code généré |
| --- | --- |
| Serveur Go | `referee.go` définit le paquet `endpoint`. `go build` vérifie que ce paquet compile. Le serveur fournit la boucle d’E/S. |
| Navigateur | Importez le JavaScript obtenu à partir de `striker.ts` ou chargez directement `keeper.wasm`. Transmettez la réponse de l’arbitre au programme de chaque joueur et affichez le verdict qu’il renvoie. |
| [Client natif](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | Choisissez l’extension `.cs` pour du code C# ou `.hpp` pour un en-tête C++17. |

### Exporter un programme portable

Le fichier `.koto` suffit pour générer du code. Si deux clients doivent utiliser les mêmes adresses d’instructions, exportez le programme une seule fois avec `koto ir`. Le fichier `.kir` contient le code source et le graphe d’instructions. Conservez `striker.kir` avec son certificat `striker.kir.proof.lean`.

```sh
koto ir -o striker.kir left.koto
koto ir -check -o striker.kir left.koto
```

`koto ir -check` vérifie le graphe et son certificat à partir du texte exact du programme. Un même programme peut admettre [plusieurs dispositions des instructions](realization/endpoint-ir.md#check-an-installed-layout). Pour conserver la même disposition en TypeScript et en WebAssembly, compilez les deux versions du tireur à partir de `striker.kir`.

```sh
koto compile -o replay.ts striker.kir
koto compile -o striker.wasm striker.kir
koto check -target replay.ts striker.kir
koto check -target striker.wasm striker.kir
cmp striker.ts replay.ts
```

Ici, `cmp` n’affiche rien. Les deux fichiers TypeScript sont identiques à l’octet près. Leurs [certificats](realization/endpoint-ir.md#project-to-a-host-driven-target) indiquent l’entrée de chaque compilation, `left.koto` pour `striker.ts` et `striker.kir` pour `replay.ts`.

## Travailler avec un agent de programmation

Les programmes des deux joueurs peuvent servir dans un autre jeu. Chacun envoie un booléen et en attend un en retour. Cette fois, chaque joueur choisit le Soleil ou la Lune et une porte s’ouvre si les symboles coïncident.

Confiez à l’agent [une seule décision](intake.md#give-a-coding-agent-one-decision) et donnez-lui les deux programmes avec lesquels la porte doit communiquer, [`left.koto`](examples/penalty-kick/left.koto) et [`right.koto`](examples/penalty-kick/right.koto). Demandez-lui de lire les consignes du projet et d’exécuter `koto guide` pour consulter le [guide de Koto](AGENTS.md).

Dans un nouveau projet, vous pouvez enregistrer le guide dans `AGENTS.md` si ce fichier n’existe pas encore.

```sh
koto guide > AGENTS.md
```

Précisez la règle et la façon de la vérifier.

> Chaque joueur choisit le Soleil (`left.koto`, `true`) ou la Lune (`right.koto`, `false`). Ouvre la porte si les symboles sont identiques et laisse-la fermée s’ils diffèrent. Envoie la même décision aux deux joueurs et renvoie-la comme résultat du programme de la porte. Utilise `true` si elle s’ouvre.
>
> Écris d’abord `gate.koto`. Exécute `koto check -json gate.koto`, puis utilise `koto link` pour essayer les quatre combinaisons de symboles. Compare les deux réponses et les trois valeurs de retour au résultat attendu. Corrige tout écart dans le code source Koto.
>
> Exporte les graphes `.kir` avec `koto ir` et vérifie-les avec `koto ir -check`. Utilise `koto compile` pour générer le programme de la porte en Go, un client en TypeScript et l’autre en WebAssembly. Compile les deux choix pour chaque client, puis rejoue les quatre cas avec le code généré.

Vous souhaitez maintenant ajouter une deuxième salle.

> Dans la deuxième salle, ouvre la porte si les symboles diffèrent et laisse-la fermée s’ils sont identiques. Réutilise les deux clients et rejoue les quatre cas.

Seul [le programme de la porte](examples/penalty-kick/gate.koto) connaît les deux choix. Une ligne suffit pour changer la règle.

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

Chaque joueur envoie toujours un choix et reçoit une décision. L’agent peut relier la porte modifiée aux graphes enregistrés des joueurs, vérifier les quatre cas et régénérer uniquement le code Go de la porte. Si un cas échoue, indiquez-lui les deux choix, le résultat attendu et les messages de cette exécution. Vous pouvez laisser le code généré des clients hors de la requête.

Une fois Node.js 24 installé et `koto` accessible dans le `PATH`, exécutez [l’énigme des deux salles](examples/penalty-kick/gate.md) depuis la racine du dépôt.

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

Comparez `first sun sun open` et `second sun sun closed`. Les quatre résultats s’inversent. Seul le programme Go de la porte change. Les deux salles utilisent les mêmes clients TypeScript et WebAssembly.

## Relier un participant à son hôte

L’hôte relie les participants. Pour le penalty, il choisit l’interlocuteur à chaque envoi et à chaque réception. Une fois le protocole lié, Koto peut générer des programmes qui vérifient l’expéditeur et le numéro de l’échange. En Go, le code généré peut aussi appeler directement vos méthodes d’E/S.

| Point de départ | Commande | Code généré |
| --- | --- | --- |
| Un seul participant | `koto compile` | Un programme que l’hôte pilote opération par opération |
| Un hôte Go doté de méthodes d’E/S | `koto compile -binding host.json -host .` | Une [méthode `Step`](#du-message-à-la-méthode-go) qui appelle directement ces méthodes |
| Un rôle `protocol` lié aux autres | `koto link -protocol -role` | Un [programme qui peut vérifier à la fois l’expéditeur et l’échange](#générer-un-service-go-et-deux-clients) |
| Un rôle lié aux autres et exécuté sur `urex` | Ajoutez `-transport framed` ou `-transport stream` | Une commande Go par défaut ou un paquet Go importable avec `-package` |

### Attendre le verdict

Revenons aux deux versions du tireur générées à partir de `striker.kir`. Pour ce graphe, les cinq cibles exposent [les deux mêmes fonctions](realization/endpoint-ir.md#project-to-a-host-driven-target). L’hôte commence à l’adresse 0 et appelle `KotoOffer(pc)` pour connaître la prochaine opération ou la valeur de retour. Après chaque tentative d’E/S, `KotoNext(pc, committed, received)` donne l’adresse suivante.

À l’adresse 1 de `striker.kir`, l’instruction `["branch",2,4]` attend le verdict. Un `0` dans `received` est ambigu. Le gardien a-t-il arrêté le tir ou le tireur attend-il encore la réponse ? Consultez d’abord `committed`.

| Réception | Appel | Adresse suivante | Étape suivante |
| --- | --- | ---: | --- |
| En attente | `KotoNext(1, 0, 0)` | 1 | Attendre le verdict |
| But | `KotoNext(1, 1, 1)` | 2 | Fermer la session et renvoyer `true` |
| Arrêt | `KotoNext(1, 1, 0)` | 4 | Fermer la session et renvoyer `false` |

Dans le répertoire où vous avez généré `replay.ts` et `striker.wasm`, essayez ces trois appels avec Node.js 24. Les deux versions affichent `1 2 4`.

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

Le tireur a seulement besoin de savoir si la réception a abouti et quelle valeur il a reçue. L’hôte choisit la connexion et suit le nombre d’octets transférés.

### Associer les opérations à des méthodes Go

Pour un hôte Go, chaque opération est associée à une méthode. Koto génère une méthode `Step` qui appelle ces méthodes dans l’ordre prévu par le programme.

Dans le rapport de `koto check -json` pour l’arbitre, `required_bindings` indique les trois opérations que l’hôte doit fournir (`recv.bool`, `send.bool` et `close`). Si vous écrivez l’hôte en Go, `go_signatures` donne les signatures des méthodes correspondantes.

Dans le [salon multijoueur](examples/lobby/README.md#bounded-session-transport), par exemple, vous pouvez remplacer TCP par des files de capacité limitée. Ce choix modifie la façon dont l’hôte attend les votes. Les mêmes programmes générés décident si la partie peut commencer.

Exécutez les exemples à la [racine du dépôt](#à-partir-des-sources). Vous pouvez utiliser un [hôte en mémoire](#vérifier-un-programme), rejouer un [échange enregistré](#vérifier-une-trace-dexécution) ou exécuter l’[émetteur TCP sur `urex`](#exécuter-lémetteur-avec-urex).

Pour suivre une décision depuis la règle du jeu jusqu’au socket, essayez la [porte du donjon](#garder-une-clé-pour-la-prochaine-visite). Même si la porte se ferme avant l’envoi de la réponse, elle garde en mémoire si le joueur pouvait entrer à son arrivée.

[Installer le moteur d’exécution de l’hôte](AGENTS.md#install-the-host-runtime) · [Parcours d’un vote dans le moteur d’exécution Go](rules/runtime/packages.md#follow-one-ballot) · [Paquets Go pour les E/S](https://code.hybscloud.com/)

#### Vérifier un programme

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

Ici, `?Unit` indique la réception d’un accusé de réception sans données. Après `close`, l’endpoint possède encore `payload`. L’action suivante libère ce tampon.

Avant de choisir un hôte, vérifiez quelles obligations subsistent au retour de l’endpoint.

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions
at return: no resources, session none
```

Dans une copie du fichier, supprimez `close;` et `release payload;`. Koto affiche alors `at return: buffer payload, session end`. L’appelant conserve le tampon et la session. À l’état `end`, tous les messages ont été échangés, mais la session reste ouverte. Après `close`, Koto affiche `session none`.

Pour voir ce que vérifie la déclaration de session, copiez le fichier et remplacez `send true;` par `send ();`. Lancez `koto check` sur la copie. Le diagnostic `expected send Bool` désigne la ligne modifiée. La valeur `()` est de type `Unit`.

#### Compiler et exécuter le programme

Le [fichier de liaison](examples/compiler/host.json) associe chaque opération à une méthode de l’[hôte Go en mémoire](examples/compiler/exchange/host.go). Ces commandes régénèrent le fichier Go de l’exemple, le certificat Lean et le fichier JSON qui consigne les données utilisées pour la vérification. Elles vérifient ensuite le code produit à partir des sources et de l’hôte, puis lancent l’échange.

```sh
GOWORK=off koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off koto check -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

Le [test Go](examples/compiler/exchange/exchange_test.go) attend la sortie `true [1 2 3 4]`. Le programme renvoie `true`. L’hôte enregistre `1` pour l’envoi, `2` pour la réception, `3` pour la fermeture de la session et `4` pour la libération du tampon. [Contrat entre le compilateur et l’hôte](compiler.md)

Avec cet hôte en mémoire et la chaîne de compilation Go utilisée pour le test, la méthode `Step` générée et sa version écrite à la main produisent les mêmes octets d’instructions et les mêmes entrées de relocalisation. La machine générée exécute les quatre opérations sans allouer de mémoire sur le tas. [Reproduire la comparaison en Go](examples/compiler/README.md#reproduce-cost-checks)

### Vérifier une trace d’exécution

L’hôte en mémoire répond immédiatement. Avec une socket, il faut parfois plusieurs tentatives pour recevoir un seul message. Vérifiez le [graphe portable](examples/branching/echo.kir) du [programme d’écho](examples/branching/echo.koto), puis rejouez les [réponses enregistrées](examples/branching/trace.json) pour voir quelle valeur le programme renvoie.

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

La première tentative signale `wouldBlock`. Le programme ignore donc la valeur provisoire `true`. À la tentative suivante, il reçoit `false`, renvoie cette valeur à son correspondant et la retourne comme résultat.

Le [rapport](realization/execution.md#acceptance-and-output) indique séparément si le programme a renvoyé son résultat (`execution.source_done`) et si toutes les requêtes d’E/S admises sont terminées (`execution.requests_drained`). Ici, les deux champs valent `true`. Dans l’[exemple d’annulation](examples/execution/README.md#replay-the-cancellation), le programme peut renvoyer son résultat alors que la demande d’annulation est encore en cours.

Dans une copie de la trace, remplacez `"more": false` par `"more": true` dans la dernière notification de fin d’E/S, puis rejouez la trace. Koto refuse `release payload`, car la requête 7 utilise encore le tampon. [Format de la trace et contrôle des prêts](realization/execution.md)

Que peut-on modifier tant que la requête utilise le tampon ? [Interrompez la relecture juste après `close`](examples/branching/README.md#inspect-the-remaining-source) et comparez trois fins possibles du programme avec `koto trace -edit`. Une seule libère le tampon et renvoie la valeur reçue.

### Du message à la méthode Go

Un joueur peut lire le verdict alors que le moteur d’E/S utilise encore le tampon de l’émetteur. C’est pourquoi l’[émetteur](examples/framed/send.koto) ferme sa sortie et libère son tampon en deux étapes distinctes.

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

`Framed.TrySend` renvoie un reçu dès qu’il accepte la trame. La fermeture de la sortie empêche de nouveaux envois. L’hôte conserve le reçu tant que le moteur d’E/S utilise le tampon.

Si une goroutine reçoit `iox.ErrWouldBlock`, l’[adresse enregistrée indique quelle opération reprendre](examples/framed/README.md#what-to-retry). À l’adresse 2, il tente de restituer le tampon sans renvoyer le verdict.

| Adresse | Motif de l’attente | Opération à reprendre |
| ---: | --- | --- |
| 0 | La trame précédente occupe encore le seul emplacement disponible. | Envoyer le verdict une fois que l’hôte a rendu le reçu précédent. |
| 2 | La trame contenant le verdict a été acceptée et son tampon est encore utilisé. | Rendre le reçu de cette trame. |

Dans `["release",0,3]`, `0` désigne la ressource `payload` et `3` l’adresse à atteindre une fois la ressource libérée. L’appel à `Step` qui libère le tampon renvoie aussi `true` avec `done` à vrai.

#### Exécuter l’émetteur avec urex

Pour rendre cette attente visible, l’[hôte de test](examples/framed/host.go) représente `true` par 8 193 octets valant chacun `1`. Le dernier octet occupe un bloc à lui seul. Le [test](examples/framed/send_test.go) peut ainsi marquer une pause entre le moment où le destinataire lit la décision et celui où le moteur d’E/S traite la dernière notification de fin d’opération.

Sous Linux 6.18 ou une version ultérieure avec `io_uring` activé, comparez le programme généré et la version écrite à la main sur une connexion TCP locale. Le détecteur de courses de données nécessite un compilateur C. [Compiler et vérifier l’émetteur à partir de son graphe](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramed(ReceiptReuse|Send)$' -v .
```

Dans `TestFramedReceiptReuse`, l’hôte rend le reçu précédent et l’émetteur reprend l’envoi à l’adresse 0. La nouvelle trame occupe le même emplacement. Une copie de l’ancien reçu ne permet plus de le libérer.

Dans `TestFramedSend`, le destinataire a lu les 8 193 octets et `Receipt.Return` renvoie encore `ErrWouldBlock`. Une autre goroutine reprend à l’adresse 2 en gardant accès au propriétaire initial des E/S. Une fois la dernière notification traitée, `Step` rend le reçu. Le destinataire reçoit le verdict une seule fois et le test affiche `records=0, receipts=0`.

[Émetteur de trames TCP](examples/framed/README.md) · [Test du passage de relais](examples/framed/send_test.go)

### Garder une clé pour la prochaine visite

Que se passe-t-il si la partie évolue en attendant qu’un emplacement se libère pour la trame de réponse ? Imaginez un donjon où chaque joueur ne peut porter qu’une clé. Les membres du groupe peuvent la dépenser pour entrer pendant les heures d’ouverture. Un joueur qui arrive trop tôt garde sa clé.

La salle vérifie le droit d’entrée du joueur au moment de sa visite. Le [programme de la porte](examples/framed/gate/gate.koto) mémorise si le joueur possède une clé.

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

`serve` reçoit un message `Visit`, envoie la valeur de `open` et conserve celle de `keep` pour le tour suivant. Koto vérifie les deux [lois](realization/roles.md#check-a-service) pour les huit combinaisons possibles entre la possession de la clé et les deux champs de la visite. Le premier `reduce` donne `Turn(false, true)`. Le joueur trouve une clé et la garde quand l’entrée lui est refusée.

Le second `reduce` donne `fn holding(v: Visit): Turn = Turn(v.mayEnter, !v.mayEnter);`. Une fois que le joueur possède une clé, seule l’autorisation d’entrer influe sur la décision. Le participant reçoit toujours les deux champs de `Visit`.

La [salle](examples/framed/gate/room.go) suit la composition du groupe et les périodes d’ouverture avec `tempo`. À l’arrivée du joueur, `NewVisit` dans le [bloc Go](compiler.md#embedding-go) consulte les deux conditions une seule fois et enregistre le résultat dans `mayEnter`. La salle envoie un seul message `Visit` via `sess`. `ReceiveBool` renvoie d’abord `foundKey` et conserve `mayEnter` pour la seconde lecture.

`koto compile` réunit les déclarations Go et la [méthode générée](examples/framed/gate/gate_koto.go) dans un même fichier. La méthode appelle [`SendBool`](examples/framed/gate/host.go) pour répondre. L’hôte utilise `takt` pour soumettre à `urex` l’opération suspendue dans `kont`. Si l’emplacement est occupé, `iox.ErrWouldBlock` laisse la réponse en attente. Chaque nouvelle tentative conserve la décision initiale, même si la période d’ouverture a pris fin entre-temps.

À la réception de `foundKey`, la porte lie le bit à une variable et teste sa valeur avant de demander `mayEnter`. La première commande vérifie que [deux réductions internes consécutives](realization/roles.md#bound-internal-work) suffisent à chaque étape de chaque visite, quelle que soit la durée des E/S.

La seconde commande lance le [test en boucle locale](examples/framed/README.md#run) sous Linux 6.18 ou version ultérieure, avec `io_uring` activé et un compilateur C pour le détecteur de courses de données.

```sh
koto check -max-silent 2 examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestGate$' -v .
```

Le [test](examples/framed/gate_test.go) conserve le premier reçu jusqu’à la fin de la période d’ouverture, pendant la deuxième visite. Le joueur voit la porte **fermée, ouverte, puis fermée**. Il a dépensé sa clé à la deuxième visite. À la prochaine ouverture, il lui en faudra une autre. [Compiler le programme de la porte et vérifier la règle](examples/framed/README.md#carry-a-key-between-visits)

## Générer un service Go et deux clients

Faites maintenant jouer deux personnes par l’intermédiaire d’un service Go. Ada et Bo réclament le dernier objet. La [table](examples/framed/testdata/award/table.koto) donne la priorité à la place nord. Si [Ada est au nord et Bo au sud](examples/framed/testdata/award/round.json), Ada gagne même si la demande de Bo arrive en premier.

À partir de cette configuration, générez [un service Go que vous pouvez importer](realization/ports.md#run-a-role-inside-a-go-service) et [les deux programmes clients](realization/ports.md#portable-linked-endpoints). Le service utilise `urex.Framed` et l’hôte de chaque client assure le transport.

Sous Linux, exécutez ces commandes à la [racine du dépôt](#à-partir-des-sources). Le module Go temporaire utilise [les mêmes dépendances que l’exemple d’envoi de trames](validation.md#check-the-go-modules). `GOWORK=off` empêche un espace de travail parent de modifier les versions choisies.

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

### Vérifier qui a répondu

La table annonce le même résultat aux deux joueurs, « Ada a gagné ». Comment le client d’Ada reconnaît-il la réponse qui lui est destinée ?

Le [rapport de liaison](realization/ports.md#bind-a-custom-transport) attribue un numéro d’échange à chaque message. La table envoie la réponse destinée à Ada à l’instruction `3` et son client la reçoit à l’instruction `1`. Les deux instructions correspondent à l’échange `2`. La réponse destinée à Bo correspond à l’échange `3`.

Dans le même terminal, utilisez Node.js 24 pour simuler trois livraisons. Dans le rapport, le champ `rank` vaut `1` pour les deux réponses. C’est le code de `Won(Ada)`. Seul l’expéditeur ou le numéro d’échange change.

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

Le programme affiche `0 0 1`. La première réponse vient de la table, mais elle est destinée à Bo. La deuxième porte le numéro d’échange d’Ada et vient de la place sud. Dans les deux cas, le client d’Ada continue d’attendre. Il avance uniquement lorsque la réponse vient de la table et correspond à son échange.

Pendant une partie, l’hôte lit le résultat dans le message, identifie l’expéditeur grâce à la connexion et retrouve le numéro d’échange dans le message ou la requête initiale. Dans l’[exemple à deux joueurs](examples/framed/testdata/award/seats.mjs), chacun dispose d’une connexion pour envoyer une demande et recevoir une réponse. Lancez `node examples/ports/channels.mjs` pour voir comment transmettre le numéro d’échange avec le résultat.

### Renvoyer une réponse perdue

La table a déjà désigné le vainqueur quand la première réponse se perd. Le moteur d’E/S utilise encore le tampon. Le processus qui prend le relais doit transmettre la décision initiale sans attribuer l’objet une deuxième fois.

L’hôte fournit la liste des appels et des livraisons déjà effectués. `koto link` s’en sert pour [planifier les opérations restantes](realization/ports.md#plan-a-route-change). Si le moteur d’E/S conserve la trame initiale jusqu’à ce que les deux joueurs aient reçu leur réponse, il faut [au moins deux emplacements de tampon](examples/framed/README.md#check-the-cost-of-the-retry). L’un conserve la trame initiale. L’autre sert à répondre à Bo, puis à retransmettre la réponse d’Ada.

Dans l’[exemple en conditions réelles](examples/framed/README.md#retry-an-award-on-a-new-route), un serveur Go et deux clients en TypeScript et WebAssembly suivent cet ordre. Il faut Node.js 24 et la [configuration des E/S sous Linux](examples/framed/README.md#run).

```sh
sh examples/framed/award.sh
```

Les deux clients annoncent la victoire d’Ada. Si vous intervertissez les places, tous deux annoncent celle de Bo. Dans les deux cas, le responsable initial des E/S rend le premier tampon après avoir traité la dernière notification de fin d’opération.

Pour jouer toute la partie en Go, lancez `sh examples/framed/native.sh`. Le script [génère la table et les deux joueurs](examples/framed/README.md#generate-the-table-and-both-players), puis joue la partie une fois avec des trames et une fois avec un flux d’octets.

Dans la [partie à 64 joueurs](examples/framed/README.md#change-routes-with-an-award-in-flight), huit joueurs savent déjà qu’Ada a gagné lorsque l’hôte doit modifier le routage. Les deux solutions envisagées donnent Ada gagnante, mais une seule respecte les échanges qui ont déjà eu lieu. Koto vérifie où en est chaque relais pour déterminer quelle solution convient et quels messages il reste à envoyer.

## Exemples multijoueurs

Une partie peut se poursuivre sur plusieurs manches, accueillir de nouveaux joueurs ou changer de processus en cours de jeu. Les exemples suivants montrent comment vérifier ces changements. Lancez-les à la [racine du dépôt](#à-partir-des-sources) avec l’outil compilé à partir de ces sources. [Guide des outils](tooling.md) · [Index des exemples](examples/INDEX.md)

| Objectif | Exemples |
| --- | --- |
| Poursuivre une partie | [Jouer une série de tirs au but](#jouer-une-série-de-tirs-au-but) · [Changer le programme du tireur](#changer-le-programme-dun-joueur-en-cours-de-manche) |
| Modifier une règle en cours de partie | [Changer le critère de départage](realization/roles.md#change-a-rule-during-a-request) · [Conserver le résultat pendant l’envoi des deux réponses](examples/framed/README.md#change-a-tie-breaker-during-play) |
| Gérer un salon | [Relier 15 participants](#relier-les-participants-dun-salon-multijoueur) · [Planifier les arrivées et les départs](#quand-les-joueurs-arrivent-et-repartent) |
| Décider avec des informations limitées | [Reprendre une révision du score](#état-à-conserver-lors-du-passage-de-relais) · [Choisir une sortie sûre](#choisir-une-sortie-avec-un-seul-bit) |
| Suivre un message | [Rejouer un tour](#rejouer-un-tour-des-deux-côtés) · [Renvoyer une réponse perdue](#renvoyer-une-réponse-perdue) · [Envoyer par TCP](#exécuter-lémetteur-avec-urex) |

### Jouer une série de tirs au but

Reprenons le premier exemple pour jouer une [séance de tirs au but](realization/roles.md#carry-a-decision-into-the-next-turn). Le [gardien](examples/penalty-kick/series/keeper.koto) change de côté après un but et le [tireur](examples/penalty-kick/series/striker.koto) après un arrêt. Dans la session `repeat` du gardien, `become` transmet au tour suivant le côté où il plongera.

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

Vérifiez le programme du gardien, puis liez les trois rôles pour observer le cycle des tirs.

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

Le champ `period` du rapport de liaison montre quatre tirs où buts et arrêts alternent. Les trois rôles reviennent à leur instruction initiale.

Après quatre tirs, le gardien va de nouveau plonger à droite, mais il a encaissé deux buts. Une [nouvelle version qui compte les buts modulo quatre](realization/roles.md#move-to-the-state-reached-by-this-match) doit distinguer cet instant du début de la série. Pour ces deux programmes, `koto relocate -history` calcule une table que l’hôte peut suivre dès le premier tir en conservant un seul bit en plus de l’adresse de l’instruction.

Arrêtons-nous juste après le premier but. Le gardien a déjà envoyé la direction de son prochain plongeon. L’arbitre l’a-t-il reçue ? Rejouez [les enregistrements des trois participants](examples/penalty-kick/README.md#which-messages-are-still-in-flight) avec une file d’attente pour chaque couple émetteur-destinataire.

```sh
koto link -repeat -fifo -calls "$series/cut.json" "$series/series.json"
```

Le champ `in_flight` contient la direction du plongeon (`true` pour la gauche). Un bit par file suffit pour ces enregistrements. Relancez la commande sans `-fifo` pour exiger que chaque envoi et la réception correspondante soient simultanés. Le diagnostic `role "keeper" action 3 (send to "referee")` indique quel envoi reste sans réception.

Dans [Beacon](examples/beacon/README.md), l’arbitre envoie `Award` au premier joueur présent qui réclame la récompense. Il garde en mémoire le gagnant jusqu’à la fin de la manche. Si le gagnant renouvelle sa demande, il reçoit `Receipt`. Si l’autre joueur réclame la récompense, il reçoit `Refused`.

### Changer le programme d’un joueur en cours de manche

Un changement de programme peut aussi intervenir pendant un tir. Le [tireur d’origine](#générer-le-code-du-serveur-et-du-client) et le [tireur d’entraînement](examples/penalty-kick/practice.koto) visent du même côté, mais la version d’entraînement renvoie toujours `true`, même après un arrêt. Quand peut-elle prendre le relais sans modifier le résultat ?

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

La [table de reprise](realization/endpoint-ir.md#resume-in-another-layout) contient `[null,null,2,3,null,null]`. Aux adresses 2 et 3, le tireur sait déjà qu’il a marqué. La version d’entraînement peut [reprendre à la même adresse](examples/penalty-kick/README.md#change-a-player-during-a-round). La valeur `null` signifie que le programme local seul ne suffit pas à justifier le changement.

À l’adresse 1, le tireur attend encore la réponse. Si l’arbitre confirme qu’un but est déjà dans la file, `koto link -replace` peut justifier un changement anticipé. Lancez l’[exemple WebAssembly](examples/penalty-kick/README.md#switch-with-a-queued-verdict) avec Node.js.

```sh
node examples/penalty-kick/queued-verdict.mjs
```

Les trois dernières lignes indiquent quelle version du tireur a terminé chaque tir et quelle valeur elle a renvoyée.

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

Les deux premiers tirs sont des buts. Seule la première exécution fournit le rapport qui autorise le changement.

### Relier les participants d’un salon multijoueur

Les huit joueurs ne peuvent commencer la partie que si tout le monde est prêt. Six tables regroupent les votes deux par deux, puis l’arbitre fait redescendre la décision jusqu’aux joueurs. La [description du salon](examples/lobby/inferred.json) précise qui transmet ses votes à chaque table et à [l’arbitre](examples/lobby/referee/role.koto). Koto en déduit les autres correspondants.

Utilisez `koto link` pour prédire l’issue du vote. L’hôte en Go compare chaque message et chaque valeur de retour à cette prédiction (`-expect`) et enregistre les appels qu’il effectue (`-record-calls`).

```sh
room=$(mktemp -d)
koto link examples/lobby/inferred.json > "$room/expected.json"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json \
  -expect "$room/expected.json" -record-calls "$room/calls.json" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

`player7` vote `false`, donc les 15 participants renvoient `false`. Chaque table transfère son programme en cours d’exécution à une autre goroutine du même processus. Pour vérifier le déroulement du vote au fil de ces passages de relais, confrontez les appels enregistrés à la même description du salon.

```sh
koto link -calls "$room/calls.json" examples/lobby/inferred.json
```

Lean vérifie qui a échangé chaque vote, si chaque envoi et la réception correspondante se sont chevauchés et si chaque participant a fermé sa session et libéré la mémoire tampon de son bulletin. Le rapport `koto/checked-calls/1` identifie l’enregistrement par son empreinte `calls_sha256`. [Vérifier un deuxième enregistrement avec le même certificat](examples/lobby/README.md#checking-a-recorded-room)

Remplacez `inferred.json` par [unanimous.json](examples/lobby/unanimous.json) dans les trois commandes. Le résultat passe à `all_ready=true`. Le salon compte toujours 28 messages et six passages de relais.

Les mêmes participants peuvent échanger leurs bulletins dans des [files de capacité limitée](examples/lobby/README.md#bounded-session-transport). Si une file est pleine, la goroutine conserve l’envoi en attente et le reprend dès qu’une place se libère. L’[hôte Go](examples/lobby/wire/port.go) utilise `tempo` pour suivre la progression de la session et savoir qui détient le bulletin. Une condition définie avec `cove` n’autorise la libération du tampon que si la session est close et que l’hôte détient encore ce tampon.

Dans un salon où les échanges sont en nombre fini, `koto link -fifo` détermine la capacité commune minimale des files d’attente qui permet à tous les participants de terminer. Utilisez `-placements` pour attribuer des capacités différentes selon les trajets. Dans le [relais cyclique](realization/roles.md#when-everyone-sends-first), trois files de même taille nécessitent chacune deux places. Une répartition 2–1–1 fonctionne aussi. [Dimensionner les files d’attente](realization/linking.md#buffered-delivery)

### Quand les joueurs arrivent et repartent

La composition du salon est fixe. Dans la [galerie](realization/discovery.md), Pip souhaite garder le même guide pendant qu’Aya et Bo s’en vont et que Cy arrive. Au début comme à la fin, Pip a la garantie d’avoir un guide de Grove. Si Cy arrive en premier, Pip pourrait entre-temps se retrouver avec un guide de Lantern.

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto place le départ d’Aya dans `handoff.wait_for` et l’arrivée de Cy dans `handoff.hold`. Selon ce plan, Cy peut entrer dès le départ d’Aya. Bo peut partir à tout moment. [Rejouez les changements](realization/discovery.md#did-the-host-follow-the-plan) avec `-applied` et consultez `applied.enabled` pour voir lesquels l’hôte peut appliquer ensuite.

### État à conserver lors du passage de relais

Les informations à conserver dépendent de la personne qui peut prendre le relais. Lors d’une [révision du score](examples/lobby/README.md#choosing-a-referee-at-handoff), l’inspecteur appelle toujours `inspect`. Tant que la révision lui revient, il peut oublier le nombre de réponses reçues. Pour pouvoir la confier à l’un ou l’autre des arbitres, il lui faut ce nombre. L’un répète `camera, score` et l’autre `camera, camera, score`.

Les deux cycles coïncident toutes les six réponses. À partir des [passages de relais autorisés](examples/lobby/referee/routes.json), Koto déduit que l’inspecteur doit conserver le nombre de réponses modulo six en plus de la valeur courante. [Interpréter le résultat](examples/pure.md#keeping-a-review-ready-for-another-move)

### Choisir une sortie avec un seul bit

Une des trois sorties est fermée. Le joueur ne voit que la porte de l’est. Si elle est ouverte, c’est la seule issue sûre dans les deux configurations possibles. Si elle est fermée, les sorties du nord et de l’ouest sont toutes deux ouvertes. Le [joueur](examples/ports/exit.koto) utilise `choose` pour retenir la première issue sûre dans l’ordre de la déclaration `East | North | West`.

```sh
koto check examples/ports/exit.koto
koto trace -events examples/ports/exit-closed.json examples/ports/exit.koto
```

Dans le [tour enregistré](examples/ports/exit-closed.json), la porte à l’est reste fermée. La première tentative d’envoi renvoie `wouldBlock`. Le relais passe à l’instance 1, qui envoie `North`. Le rapport indique `"returned": 1` car les sorties sont numérotées à partir de zéro. [Essayez d’envoyer `West`](realization/ports.md#choose-from-one-observation).

### Rejouer un tour des deux côtés

Un [joueur](examples/ports/player.koto) envoie `Play(Turn(Scout, true))`, puis transmet le tampon au [terrain](examples/ports/court.koto). La réponse `Scout` confirme le coup joué, mais ne dit pas si le joueur était prêt. Rejouez les [appels enregistrés](realization/ports.md#check-a-running-game) pour vérifier les deux champs et le transfert de propriété du tampon.

```sh
koto link -timeout 30m -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

Dans `execution.roles`, on compte sept appels côté joueur et six côté terrain. Chaque opération peut être retentée deux fois. Dans le [journal des appels](examples/ports/calls.json), le joueur tente de transmettre le tampon. L’opération reste en attente et un autre travailleur prend le relais. Les deux tentatives portent la même mention `"exchange":1`. Si l’hôte enregistre un numéro d’échange, Koto [le compare à celui prévu par le plan](realization/ports.md#record-and-replay-calls).

[Rejouez les six premiers événements du joueur et les deux premiers du terrain](realization/ports.md#which-call-can-commit-next). Le terrain connaît déjà le coup joué. Le joueur doit encore attendre la fin de la requête 7 pour transmettre le tampon.

Une autre goroutine peut prendre le relais alors que des requêtes sont encore en cours. Dans l’[exemple du tableau de score](realization/ports.md#derive-a-handoff-table), `koto trace -updates` construit une table pour l’émetteur et détermine quelles mises à jour la nouvelle goroutine doit recevoir. L’hôte choisit le [transport](realization/network.md). Les mêmes tables fonctionnent avec un tube, une file de session de capacité limitée ou une connexion TCP.

Une réponse envoyée avant le passage de relais peut arriver après. Dans l’[exemple à deux joueurs](examples/ports/handoff.md#follow-replies-after-the-cut), `live.json` indique à quels messages chaque confirmation de livraison peut correspondre. Exécutez `koto handoff -monitor monitor.go live.json` pour générer un moniteur en Go qui détermine quelles réponses antérieures peuvent encore arriver.

## Lire la spécification

La spécification distingue ce que Koto vérifie de ce que l’hôte doit garantir. Pour les endpoints finis composés de séquences et de branchements, Lean vérifie qu’à réponses identiques, le code source et le graphe proposent les mêmes opérations et renvoient les mêmes valeurs. Pour les [rôles récurrents](realization/roles.md#checking-a-cycle), la comparaison porte sur toute suite finie de scrutations.

L’hôte planifie l’exécution des participants, gère les E/S et suit les prêts de ressources en cours. La borne sur le nombre d’appels dépend du nombre de tentatives autorisées. Pour garantir un délai réel, il faut aussi borner la durée des appels et le temps d’attente de chaque participant avant son exécution.

Une nouvelle version de l’endpoint peut reprendre à une instruction vérifiée tandis que le propriétaire initial des E/S traite les requêtes en cours. Pour une suite d’événements fixée sur chaque voie d’exécution, Koto peut déduire jusqu’où chacune doit avancer avant que l’hôte puisse libérer un tampon partagé.

Le [guide de validation](validation.md#full-acceptance) explique comment vérifier la distribution. Les documents ci-dessous précisent les fonctionnalités couvertes par chaque garantie et les hypothèses dont elle dépend.

| Sujet | Documentation |
| --- | --- |
| Langage | [Présentation du langage](KOTO.md) · [Noyau](kernel.md) · [Notation](notation.md) · [Preuves et hypothèses](correspondence.md) |
| Exécution | [Passage de relais et responsabilité des E/S](realization/execution.md#worker-retries-at-a-surviving-custodian) · [Ordre de libération](realization/retirement.md) · [Vérification des reçus](realization/causality.md) |
| Génération de code | [Cibles disponibles](realization/endpoint-ir.md) · [Une fonction auxiliaire qui appelle directement l’hôte](examples/pure.md#native-calls) |
| Vérifications et limites | [Validation](validation.md) · [Bornes sur les tentatives](realization/progress.md) · [Architecture](architecture.md) · [Obligations de preuve](metatheory/properties.md) · [Index du dépôt](INDEX.md) |

## Plateformes prises en charge

Vous pouvez simuler le premier penalty en local avec Go et Lean, sans démarrer de serveur réseau. Les exemples de clients web utilisent Node.js 24 pour exécuter TypeScript et WebAssembly en dehors du navigateur. Les [exemples Go qui communiquent sur le réseau](examples/framed/README.md#run) utilisent `urex` sous Linux 6.18 ou version ultérieure avec `io_uring` activé.

## Licence

[Licence MIT](LICENSE). © 2026 Robin He et [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
