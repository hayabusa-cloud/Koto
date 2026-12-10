# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-5B5B8A.svg)](lean-toolchain)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | **Français**

Koto est un langage de programmation système pour les mondes créés par les utilisateurs et les jeux multijoueurs. Un agent de programmation décrit les messages qu’échange chaque participant et les ressources dont il a la charge. Koto vérifie que les participants peuvent terminer une manche ensemble, puis compile chaque programme pour l’hôte qui l’exécutera.

Côté serveur, la pile `code.hybscloud.com` est l’environnement d’exécution natif de Koto. Le compilateur produit du Go pour le serveur, du code C# ou des fichiers d’en-tête C++17 pour les clients de jeu, et du TypeScript ou du WebAssembly pour les navigateurs.

## Un penalty à deux joueurs

L’arbitre attend que le tireur et le gardien aient chacun choisi un côté. Il accorde un but si leurs choix diffèrent, puis communique sa décision aux deux joueurs. [Programme de l’arbitre](examples/penalty-kick/referee.koto)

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

La session se lit de gauche à droite. Chaque `?Bool` reçoit un choix et chaque `!Bool` transmet le verdict. La manche précise les interlocuteurs de l’arbitre. Koto en déduit à qui s’adresse chaque joueur et vérifie les quatre messages. [Définition de la manche](examples/penalty-kick/round.json)

```sh
koto link examples/penalty-kick/round.json
```

Dans cet exemple, le tireur frappe à gauche (`true`) et le gardien plonge à droite (`false`). Les deux joueurs reçoivent `true`. Faites plonger le gardien à gauche pour qu’il arrête le tir. [Essayer les deux issues](examples/penalty-kick/README.md)

## Installation

Installez Go 1.27 ou une version ultérieure ainsi qu’elan. Ajoutez au `PATH` le répertoire où Go installe ses exécutables (`GOBIN`, ou `$(go env GOPATH)/bin` par défaut). À la racine du dépôt, installez la version de Lean indiquée par le projet et les deux commandes Koto. [Installer elan](https://lean-lang.org/install/)

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto guide
koto doctor
```

Pour installer les outils à partir du module publié, laissez Go choisir la dernière version. Lancez les exemples et le validateur depuis les sources correspondantes.

```sh
go install code.hybscloud.com/koto/cmd/koto@latest code.hybscloud.com/koto/cmd/koto-validate@latest
```

Suivez les instructions de `koto guide` pour installer `code.hybscloud.com/urex` dans le module Go du serveur. L’exemple d’envoi de trames TCP s’en sert pour les E/S réseau. L’échange ci-dessous s’exécute en mémoire, ce qui permet d’essayer le protocole sans ouvrir de connexion. [Envoi de trames TCP](examples/framed/README.md) · [Catalogue des paquets](https://code.hybscloud.com/) · [Guide des outils](tooling.md)

## Vérifier un programme

Supposons qu’un participant envoie `true`, attende un accusé de réception, puis libère un tampon. Voici le [programme complet](examples/compiler/exchange.koto).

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

## Compiler et exécuter le programme

Pour un serveur en Go, `koto compile` relie chaque opération à une méthode concrète de l’hôte. Le [fichier de liaison](examples/compiler/host.json) associe les quatre opérations aux méthodes de l’[hôte qui fonctionne en mémoire](examples/compiler/exchange/host.go). Compilez l’échange, vérifiez le fichier Go produit avec les mêmes sources et le même hôte, puis exécutez l’exemple.

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

L’exemple Go vérifie le résultat `true [1 2 3 4]`. La valeur renvoyée est `true`. Les quatre nombres correspondent, dans l’ordre, à l’envoi, à la réception, à la fermeture de la session et à la libération du tampon. `compile` produit aussi un certificat Lean et un fichier JSON qui consigne ses entrées. [Exemple Go exécutable](examples/compiler/exchange/exchange_test.go) · [Contrat entre le compilateur et l’hôte](compiler.md)

Pour un client web, compilez le programme du tireur en WebAssembly. Le client envoie la direction du tir et transmet la réponse de l’arbitre au programme généré. [Compiler le programme du tireur pour chaque client](examples/penalty-kick/README.md#compile-the-striker-for-a-client)

```sh
koto target -o /tmp/striker.wasm examples/penalty-kick/left.koto
```

## Vérifier une trace d’exécution

Dans l’exemple précédent, l’hôte en mémoire termine chaque opération immédiatement. Le [programme d’écho](examples/branching/echo.koto) illustre le cas où il faut attendre un message. Le fichier `.koto` en contient le code source. Le [fichier `.kir`](examples/branching/echo.kir) contient un graphe de contrôle portable que Koto peut vérifier séparément. Rejouez sur ce graphe les [événements enregistrés par l’hôte](examples/branching/trace.json).

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

La première tentative de réception signale `wouldBlock` et contient la valeur provisoire `true`. La suivante reçoit bien `false`, si bien que le programme renvoie `false` à son pair et rend cette même valeur comme résultat. La requête garde le tampon jusqu’à sa notification de fin. Dans le rapport JSON, `source_done` indique si le programme est terminé et `requests_drained` si toutes les requêtes d’E/S sont achevées.

Dans une copie de la trace, remplacez `"more": false` par `"more": true` dans la dernière notification, puis rejouez-la. Koto refuse `release payload` parce que la requête utilise encore le tampon. Avec une véritable connexion `urex`, le destinataire peut déjà avoir reçu le dernier octet alors que l’émetteur doit encore conserver son tampon. [Format des traces et vérification des prêts](realization/execution.md) · [Envoi de trames TCP](examples/framed/README.md)

## Relier les participants d’un salon multijoueur

Huit joueurs votent pour décider s’ils sont prêts à commencer. Six tables regroupent les votes deux par deux, puis l’[arbitre](examples/lobby/referee/role.koto) transmet la décision finale en redescendant l’arbre. `koto link` déduit les correspondants que la [description du salon](examples/lobby/inferred.json) laisse implicites. Exécutez un salon et comparez ses messages et ses valeurs de retour à la prédiction.

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

Un joueur a voté `false`, donc tous les participants renvoient `false`. Chacune des six tables confie son programme en cours d’exécution à une autre goroutine. Ce salon peut aussi utiliser des files `sess` de capacité bornée. Dans ce cas, `kont` et `takt` prennent en charge les opérations suspendues, tandis que `cove` et `tempo` vérifient l’état de la session et du bulletin de vote. [Transports et passage de relais](examples/lobby/README.md)

Pour des files bornées, `koto link -fifo` calcule la plus petite capacité commune permettant au protocole fini du salon de s’achever. Avec `-placements`, vous obtenez les répartitions minimales lorsque les files peuvent avoir des capacités différentes. [Répartition de la capacité des files](realization/linking.md#buffered-delivery)

## Lire la spécification

Le compilateur vérifie des séquences finies et des branchements commandés par les valeurs reçues. Lean vérifie que, pour les mêmes réponses, la représentation formelle du programme source et la machine produite effectuent les mêmes opérations et renvoient les mêmes valeurs. L’hôte fournit les événements d’E/S réels et identifie les ressources prêtées. [Présentation du langage](KOTO.md) · [Calcul de base](kernel.md) · [Notation](notation.md) · [Preuves et hypothèses](correspondence.md)

La commande `koto target` accepte aussi un graphe vérifié dont vous avez choisi les adresses des instructions. Pour une fonction auxiliaire dont l’exécution se termine, elle peut générer des appels directs aux fonctions de l’hôte. [Cibles disponibles](realization/endpoint-ir.md) · [Exemple de fonction auxiliaire](examples/pure.md#native-calls)

À un point vérifié, un participant peut reprendre son exécution dans une version révisée qui préserve les opérations restantes, la valeur de retour et les obligations portant sur les ressources. L’hôte conserve les E/S en cours. Si la suite des événements de chaque voie d’exécution est fixée, Koto peut aussi déterminer jusqu’où chacune doit avancer avant la libération d’un tampon partagé. [Remplacement en cours d’exécution](realization/endpoint-ir.md#resume-in-another-layout) · [Ordre de libération](realization/retirement.md) · [Vérification des reçus](realization/causality.md)

L’[architecture](architecture.md) décrit les contrats du système dans son ensemble et les [obligations de preuve](metatheory/properties.md) qui en découlent. Le nombre maximal de tentatives dépend du budget de relance de l’hôte. Le respect des échéances et le coût réel demandent des justifications distinctes. À la racine des sources, lancez `koto-validate` pour rejouer les contrôles de validation de la distribution. [Bornes sur les tentatives](realization/progress.md) · [Comparaison avec du Go écrit à la main](examples/compiler/README.md#reproduce-cost-checks) · [Validation](validation.md) · [Index du dépôt](INDEX.md)

## Licence

[Licence MIT](LICENSE). © 2026 Robin He, [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
