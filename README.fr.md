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

Un [penalty](#un-penalty-à-deux-joueurs) donne lieu à quatre messages. Le tireur indique à l’arbitre la direction du tir, le gardien celle du plongeon, puis l’arbitre communique son verdict à chacun. Une réponse manquante laisse un joueur dans l’attente. Deux réponses contradictoires peuvent afficher un but chez l’un et un arrêt chez l’autre.

Avec Koto, vous écrivez un programme par participant. Ce programme, appelé *point de terminaison*, décrit les messages qu’il échange, leur ordre et les ressources qu’il détient. Le programme de l’arbitre suffit à `koto check` pour détecter la réponse manquante.

Une contradiction est plus difficile à repérer. Les deux réponses ont le type attendu, `Bool`. Reliez les trois programmes avec `koto link` pour lire les quatre messages et [vérifier chaque verdict à partir du tir et du plongeon](#comparer-les-verdicts) avant de lancer un serveur.

Ces mêmes programmes servent à [générer le code du serveur et des clients](#générer-le-code-du-serveur-et-du-client). Le code généré détermine la prochaine opération. L’application se charge des E/S et signale la fin de chaque opération. Dans [l’exemple en réseau](#générer-un-service-go-et-deux-clients), un service Go communique avec des clients TypeScript et WebAssembly grâce à `urex`, le moteur d’E/S de [code.hybscloud.com](https://code.hybscloud.com/).

[Installation](#installation) · [Jouer un penalty](#un-penalty-à-deux-joueurs) · [Travailler avec un agent](#travailler-avec-un-agent-de-programmation) · [Relier un hôte](#relier-un-participant-à-son-hôte) · [Autres exemples](#exemples-multijoueurs) · [Spécification](#lire-la-spécification)

## Installation

Installez Go 1.27 ou une version ultérieure ainsi qu’[elan](https://lean-lang.org/install/), le gestionnaire de versions de Lean. Ajoutez le répertoire des exécutables Go (`GOBIN` ou, par défaut, `$(go env GOPATH)/bin`) à votre `PATH`.

Koto utilise Lean pour vérifier les certificats des programmes. La première vérification peut prendre plusieurs minutes, le temps que Lean compile la bibliothèque de preuves de Koto. Activez le cache pour réutiliser les modules compilés lors des vérifications suivantes.

```sh
export LAKE_ARTIFACT_CACHE=true
```

### À partir des sources

Pour suivre ce tutoriel, utilisez le compilateur et les exemples de la même révision. Exécutez ces commandes à la racine du [dépôt de Koto](https://github.com/hayabusa-cloud/Koto).

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

Avant d’écrire du code, essayez le [penalty fourni](examples/penalty-kick/round.json). Le tireur vise à gauche et le gardien plonge à droite. Les deux dernières entrées de `messages` contiennent `true`, qui indique un but.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

### Outil en ligne de commande seul

Pour essayer Koto sans cloner le dépôt, installez la version publiée de l’outil dans un répertoire vide.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
GOWORK=off go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Exécutez la commande `elan toolchain install` indiquée par `koto guide`, puis lancez `koto doctor`. Suivez les exemples de penalty et de compilation de `koto guide` pour utiliser les commandes de la version installée.

## Un penalty à deux joueurs

Le tireur et le gardien choisissent chacun la gauche (`true`) ou la droite (`false`). Si leurs choix diffèrent, il y a but. Les deux joueurs doivent recevoir le même verdict, `true` pour un but ou `false` pour un arrêt.

### Vérifier un seul participant

Dans un nouveau répertoire, enregistrez le [programme de l’arbitre](examples/penalty-kick/referee.koto) sous le nom `referee.koto`.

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

La première ligne est le *type de session* de l’arbitre. Lisez `?Bool` comme « recevoir un booléen » et `!Bool` comme « envoyer un booléen ». Après deux réceptions et deux envois, `end` autorise la fermeture de la session. La ligne `let goal = shotLeft != diveLeft;` détermine s’il y a but.

```sh
koto check -timeout 30m -json referee.koto
```

Le [rapport](tooling.md#machine-readable-results) indique que l’arbitre renvoie un booléen (`result_type` vaut `Bool`) et ferme la session (`residual.HasSession` vaut `false`). Essayez de supprimer la première réponse. Cette commande transmet le programme modifié à Koto par l’entrée standard et conserve le fichier d’origine.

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

Enregistrez la répartition des rôles dans `round.json`. La liste `peers` suit l’ordre des quatre opérations de l’arbitre. Le tireur envoie la première direction et reçoit la première réponse. Comme chaque joueur envoie et reçoit un seul message, Koto peut [déduire que les deux entrées `null` désignent le gardien](realization/linking.md#which-peers-follow-from-the-declarations).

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

Les deux vérifications réussissent. L’arbitre envoie deux booléens et chaque joueur en reçoit un. Pour repérer l’erreur, consultez `messages` dans le rapport de `koto link`. Les deux premières valeurs indiquent le sens du tir et du plongeon. Comparez les deux dernières (`value.Bool` pour chaque `recipient`) au verdict qui en découle.

| Fichier | Tir / plongeon | Résultat attendu | Réponse au tireur | Réponse au gardien | Retour de l’arbitre |
| --- | --- | --- | --- | --- | --- |
| `round.json` | Gauche / droite | But (`true`) | `true` | `true` | `true` |
| `save.json` | Gauche / gauche | Arrêt (`false`) | `false` | `false` | `false` |
| `split.json` | Gauche / gauche | Arrêt (`false`) | `true` | `false` | `false` |

Dans `split.json`, le résultat de l’arbitre dans `participants` est correct, mais la réponse au tireur est fausse. Si l’arbitre annonçait un but aux deux joueurs après un arrêt, la seule comparaison des réponses laisserait passer l’erreur.

Le [test de la règle du jeu](examples/penalty-kick/round_test.go) utilise les programmes de `examples/penalty-kick/`. Exécutez-le depuis la racine du dépôt pour vérifier les deux réponses et les trois valeurs de retour dans les quatre cas.

```sh
GOWORK=off go test -run '^TestPenaltyKick$' -v ./examples/penalty-kick
```

## Générer le code du serveur et du client

Pour les commandes ci-dessous, [compilez Koto à partir des sources](#à-partir-des-sources). Si `koto check -h` ne propose pas `-target`, suivez l’exemple de compilation de `koto guide` pour votre version.

Revenez dans votre répertoire de travail. Compilez le programme initial de l’arbitre en Go, celui du tireur en TypeScript et celui du gardien en WebAssembly. L’extension du fichier de sortie détermine la cible.

```sh
koto compile -o referee.go referee.koto
koto compile -o striker.ts left.koto
koto compile -o keeper.wasm right.koto

koto check -target referee.go referee.koto
koto check -target striker.ts left.koto
koto check -target keeper.wasm right.koto
go build referee.go
```

`koto check -target` vérifie chaque fichier et son certificat par rapport au code source. Pour les [clients natifs](examples/penalty-kick/README.md#compile-the-striker-for-a-client), choisissez `.cs` pour C# ou `.hpp` pour un fichier d’en-tête C++17.

`go build` compile le programme de l’arbitre sous forme de paquet Go. Votre serveur fournit la boucle d’E/S. Si vous générez aussi le code des joueurs en Go, placez chaque programme dans un paquet distinct. Tous les trois définissent `KotoOffer` et `KotoNext`.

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

### Attendre le verdict

L’application qui exécute le programme du tireur est son hôte. Elle commence à l’adresse 0, consulte la prochaine opération avec `KotoOffer(pc)` et signale son résultat avec `KotoNext(pc, committed, received)`. Dans [cette disposition des instructions](realization/endpoint-ir.md#project-to-a-host-driven-target), le tireur attend le verdict à l’adresse 1.

Un zéro dans `received` peut signifier « arrêt » ou « toujours en attente ». Le bit `committed` permet de distinguer les deux cas.

| Réception | Appel | Adresse suivante | Étape suivante |
| --- | --- | ---: | --- |
| En attente | `KotoNext(1, 0, 0)` | 1 | Attendre le verdict |
| But | `KotoNext(1, 1, 1)` | 2 | Fermer la session et renvoyer `true` |
| Arrêt | `KotoNext(1, 1, 0)` | 4 | Fermer la session et renvoyer `false` |

<details>
<summary>Essayer les deux clients avec Node.js 24</summary>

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

</details>

## Travailler avec un agent de programmation

Réutilisez les programmes des joueurs dans une énigme en deux salles. Chacun envoie toujours un choix et attend une décision. Seule la porte doit connaître les combinaisons qui l’ouvrent.

Donnez à l’agent [une règle](intake.md#give-a-coding-agent-one-decision) et les fichiers `left.koto` et `right.koto`. Demandez-lui de lire les consignes du projet et d’exécuter `koto guide` pour consulter le [guide de Koto](AGENTS.md). Si votre projet ne contient pas encore de fichier `AGENTS.md`, vous pouvez y enregistrer le guide.

```sh
koto guide > AGENTS.md
```

> Chaque joueur choisit le soleil (`left.koto`, `true`) ou la lune (`right.koto`, `false`). Ouvre la première porte si et seulement si les deux symboles sont identiques. Envoie la décision aux deux joueurs et renvoie-la comme résultat. Utilise `true` pour une ouverture.
>
> Écris `gate.koto` et exécute `koto check -json gate.koto`. Essaie les quatre combinaisons avec `koto link`. Vérifie les deux réponses et les trois valeurs de retour au regard de la règle. Corrige tout écart dans le code Koto.
>
> Exporte et vérifie les graphes avec `koto ir` et `koto ir -check`. Compile la porte en Go et les deux choix des joueurs en TypeScript et WebAssembly. Rejoue les quatre cas avec le code généré.

La seconde porte s’ouvre quand les symboles diffèrent. Demandez à l’agent de modifier une ligne dans une copie du programme de la première porte, de vérifier à nouveau les quatre combinaisons et de régénérer uniquement le code Go.

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

Le [script des deux salles](examples/penalty-kick/gate.md) lit le [programme de la première porte](examples/penalty-kick/gate.koto) et crée la seconde version dans un répertoire temporaire. Laissez le fichier d’exemple intact. Avec Node.js 24 et `koto` dans le `PATH`, exécutez le script depuis la racine du dépôt.

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

Comparez `first sun sun open` et `second sun sun closed`. Les quatre résultats s’inversent. Seul le programme Go de la porte change. Les deux salles utilisent les mêmes clients TypeScript et WebAssembly.

## Relier un participant à son hôte

L’hôte choisit le transport, identifie son interlocuteur et suit les opérations d’E/S en cours. Koto peut lui indiquer la prochaine opération, appeler directement des méthodes Go existantes ou générer un service Go à partir d’un protocole lié.

| Point de départ | Commande | Code généré |
| --- | --- | --- |
| Un seul participant | `koto compile` | Un programme que l’hôte pilote opération par opération |
| Un hôte Go doté de méthodes d’E/S | `koto compile -binding host.json -host .` | Une [méthode `Step`](#du-message-à-la-méthode-go) qui appelle directement ces méthodes |
| Un rôle `protocol` lié aux autres | `koto link -protocol -role` | Un [programme qui peut vérifier à la fois l’expéditeur et l’échange](#générer-un-service-go-et-deux-clients) |
| Un rôle lié aux autres et exécuté sur `urex` | Ajoutez `-transport framed` ou `-transport stream` | Une commande Go par défaut ou un paquet Go importable avec `-package` |

Exécutez les exemples suivants depuis la [racine du dépôt](#à-partir-des-sources). Le [guide de l’hôte](AGENTS.md#install-the-host-runtime) explique comment installer les dépendances du service Go.

### Du message à la méthode Go

Quand l’arbitre peut-il réutiliser le tampon qui contenait le verdict ? Le joueur peut avoir lu tous les octets alors que le moteur d’E/S utilise encore le tampon. Cet [émetteur](examples/framed/send.koto) sépare la fermeture de la sortie de la libération du tampon.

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

Quand `Framed.TrySend` accepte une trame, l’hôte obtient un reçu. Une fois que `urex` a libéré le tampon, l’hôte rend le reçu pour libérer l’emplacement de la trame. Si `Step` renvoie `iox.ErrWouldBlock`, [l’adresse enregistrée](examples/framed/README.md#what-to-retry) indique au processus chargé de l’exécution quelle opération reste en attente.

| Adresse | Motif de l’attente | Opération à reprendre |
| ---: | --- | --- |
| 0 | La trame précédente occupe encore le seul emplacement disponible. | Envoyer le verdict une fois que l’hôte a rendu le reçu précédent. |
| 2 | La trame contenant le verdict a été acceptée et son tampon est encore utilisé. | Rendre le reçu de cette trame. |

Le [test en boucle locale](examples/framed/send_test.go) encode délibérément `true` sur 8 193 octets pour que le dernier occupe un bloc à lui seul. Il marque une pause après la lecture de la trame par le destinataire, avant le traitement de la dernière notification de fin d’E/S. Un autre exécutant reprend à l’adresse 2 avec accès au propriétaire initial de l’E/S. Il restitue le reçu sans renvoyer le verdict.

<details>
<summary>Exécuter l’émetteur sous Linux et le comparer au code Go écrit à la main</summary>

Sous Linux 6.18 ou une version ultérieure avec `io_uring` activé, comparez le programme généré et la version écrite à la main sur une connexion TCP locale. Le détecteur de courses de données nécessite un compilateur C. [Compiler et vérifier l’émetteur à partir de son graphe](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramed(ReceiptReuse|Send)$' -v .
```

Dans `TestFramedReceiptReuse`, l’hôte rend le reçu précédent et l’émetteur reprend l’envoi à l’adresse 0. La nouvelle trame occupe le même emplacement. Une copie de l’ancien reçu ne permet plus de le libérer.

</details>

### Garder une clé pour la prochaine visite

Un donjon ouvre ses portes aux membres du groupe pendant quelques secondes. Un joueur qui arrive avec une clé durant cet intervalle peut entrer même si la réponse tarde. S’il arrive trop tôt, il garde la clé pour sa prochaine visite.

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

La [salle](examples/framed/gate/room.go) suit la composition du groupe et les heures d’ouverture avec `tempo`. À l’arrivée du joueur, [`NewVisit`](examples/framed/gate/gate.koto) inscrit son droit d’entrée dans `mayEnter`. La salle transmet la visite via `sess`. L’[hôte Go](examples/framed/gate/host.go) utilise `takt` pour soumettre à `urex` l’opération suspendue dans `kont`. Si l’emplacement d’envoi est occupé, la décision reste en attente.

La première commande vérifie les lois et la [limite de deux réductions internes consécutives](realization/roles.md#bound-internal-work). La seconde exécute le [test en conditions réelles sous Linux](examples/framed/README.md#run).

```sh
koto check -max-silent 2 examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestGate$' -v .
```

Le [test](examples/framed/gate_test.go) conserve le premier reçu jusqu’à la fin de la période d’ouverture, pendant la deuxième visite. Le joueur voit la porte **fermée, ouverte, puis fermée**. Il a dépensé sa clé à la deuxième visite. À la prochaine ouverture, il lui en faudra une autre. [Compiler le programme de la porte et vérifier la règle](examples/framed/README.md#carry-a-key-between-visits)

## Générer un service Go et deux clients

Ada et Bo réclament le dernier objet. Le [service](examples/framed/testdata/award/table.koto) donne la priorité à la place nord, quel que soit l’ordre d’arrivée des demandes. Avec [Ada au nord et Bo au sud](examples/framed/testdata/award/round.json), les deux clients doivent recevoir `Won(Ada)`.

Sous Linux, générez les trois rôles à partir de la même répartition des places. Le [paquet Go](realization/ports.md#run-a-role-inside-a-go-service) utilise `urex.Framed`. Les hôtes des clients TypeScript et WebAssembly [choisissent leur transport](realization/ports.md#bind-a-custom-transport).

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

Les deux réponses ont la même valeur. Pour remettre la bonne, l’hôte identifie l’expéditeur à partir de la connexion et fournit le numéro de l’échange. Le client d’Ada attend la réponse de la table pour l’échange 2. L’échange 3 concerne Bo.

<details>
<summary>Essayer le mauvais échange, le mauvais expéditeur et la réponse attendue</summary>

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

</details>

### Renvoyer une réponse perdue

La table a déjà désigné le vainqueur quand la première réponse se perd. Le moteur d’E/S utilise encore le tampon. Le processus qui prend le relais doit transmettre la décision initiale sans attribuer l’objet une deuxième fois.

L’hôte fournit la liste des appels et des livraisons déjà effectués. `koto link` s’en sert pour [planifier les opérations restantes](realization/ports.md#plan-a-route-change). Si le moteur d’E/S conserve la trame initiale jusqu’à ce que les deux joueurs aient reçu leur réponse, il faut [au moins deux emplacements de tampon](examples/framed/README.md#check-the-cost-of-the-retry). L’un conserve la trame initiale. L’autre sert à répondre à Bo, puis à retransmettre la réponse d’Ada.

Dans l’[exemple en conditions réelles](examples/framed/README.md#retry-an-award-on-a-new-route), un serveur Go et deux clients en TypeScript et WebAssembly suivent cet ordre. Il faut Node.js 24 et la [configuration des E/S sous Linux](examples/framed/README.md#run).

```sh
sh examples/framed/award.sh
```

Les deux clients annoncent la victoire d’Ada. Si vous intervertissez les places, tous deux annoncent celle de Bo. Dans les deux cas, le responsable initial des E/S rend le premier tampon après avoir traité la dernière notification de fin d’opération.

Pour jouer toute la partie en Go, lancez `sh examples/framed/native.sh`. Le script [génère la table et les deux joueurs](examples/framed/README.md#generate-the-table-and-both-players), puis joue la partie une fois avec des trames et une fois avec un flux d’octets.

## Exemples multijoueurs

Dans le [salon](examples/lobby/README.md#checking-a-recorded-room), huit joueurs votent pour décider du début de la partie. Six tables regroupent les votes par paires et un arbitre annonce le résultat. Rejouez une manche enregistrée pour vérifier les 28 messages et les six passages de relais entre les tâches qui exécutent les 15 rôles.

Les mêmes participants peuvent échanger leurs bulletins dans des [files de capacité limitée](examples/lobby/README.md#bounded-session-transport). Si une file est pleine, la goroutine conserve l’envoi en attente et le reprend dès qu’une place se libère. L’[hôte Go](examples/lobby/wire/port.go) utilise `tempo` pour suivre la progression de la session et savoir qui détient le bulletin. Une condition définie avec `cove` n’autorise la libération du tampon que si la session est close et que l’hôte détient encore ce tampon.

| Question | Exemple |
| --- | --- |
| L’arbitre connaît-il déjà le prochain plongeon ? | [Inspecter les files](examples/penalty-kick/README.md#which-messages-are-still-in-flight) et [dimensionner chaque trajet](realization/linking.md#buffered-delivery). |
| Peut-on changer de tireur avant de recevoir la réponse ? | [Vérifier si le verdict en attente autorise le changement](examples/penalty-kick/README.md#switch-with-a-queued-verdict). |
| Que doit mémoriser le prochain exécutant ? | [Compter les buts de la série](realization/roles.md#move-to-the-state-reached-by-this-match) ou [reprendre une vérification du score](examples/pure.md#keeping-a-review-ready-for-another-move). |
| Peut-on changer les règles une fois le prix attribué ? | [Modifier le départage](examples/framed/README.md#change-a-tie-breaker-during-play) ou [changer les routes pour 64 joueurs](examples/framed/README.md#change-routes-with-an-award-in-flight) pendant l’acheminement des réponses. |
| Qui peut rejoindre le groupe maintenant ? | [Garder le même guide malgré les arrivées et les départs](realization/discovery.md). |
| Que peut décider un joueur à lui seul ? | [Choisir une sortie sûre avec un bit d’information](realization/ports.md#choose-from-one-observation). |
| Quelles opérations restent en attente ? | [Rejouer les deux côtés d’un tour](realization/ports.md#check-a-running-game), [examiner le prêt d’un tampon](examples/branching/README.md#inspect-the-remaining-source) ou [suivre les réponses tardives](examples/ports/handoff.md#follow-replies-after-the-cut). |

[Tous les exemples](examples/INDEX.md) · [Référence de la CLI](tooling.md#workflow) · [Suivre un vote dans le moteur d’exécution Go](rules/runtime/packages.md#follow-one-ballot)

## Lire la spécification

La spécification distingue ce que Koto vérifie de ce que l’hôte doit garantir. Pour les endpoints finis composés de séquences et de branchements, Lean vérifie qu’à réponses identiques, le code source et le graphe proposent les mêmes opérations et renvoient les mêmes valeurs. Pour les [rôles récurrents](realization/roles.md#checking-a-cycle), la comparaison porte sur toute suite finie de scrutations.

Les [deux versions du programme de vote](realization/branching.md#when-the-release-order-matters) renvoient au joueur le vote qu’il a émis. Après un vote `false`, la première libère d’abord le tampon de droite et la seconde celui de gauche. Tant que les E/S utilisent le tampon de gauche, seule la première peut terminer l’opération suivante. [Que peuvent observer le joueur et l’hôte ?](realization/finite-contract.md)

L’hôte planifie l’exécution des participants, gère les E/S et suit les prêts de ressources en cours. La borne sur le nombre d’appels dépend du nombre de tentatives autorisées. Pour garantir un délai réel, il faut aussi borner la durée des appels et le temps d’attente de chaque participant avant son exécution.

L’[échange en mémoire](examples/compiler/README.md#follow-one-exchange) compare la méthode Go `Step` générée à une version écrite à la main. Avec la chaîne de compilation Go utilisée, les octets des instructions et les entrées de relocation sont identiques. Le programme généré effectue les quatre opérations sans allocation sur le tas. [Reproduire la comparaison](examples/compiler/README.md#reproduce-cost-checks) avec cet hôte et cette séquence d’appels.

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
