# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Pruebas de rendimiento](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Informes de cobertura de Go](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![Referencia de comandos](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | **Español** | [日本語](README.ja.md) | [Français](README.fr.md)

Koto es un lenguaje de representación intermedia para protocolos de juegos multijugador. El programa de cada participante, llamado *extremo del protocolo*, describe los mensajes que intercambia y los recursos que tiene a su cargo.

Imagina que en un mismo [penalti](#un-penalti-entre-dos-jugadores) el delantero ve «gol» y el portero ve «parada». Ambos han recibido un booleano, tal como estaba previsto. Para localizar la discrepancia, comprueba el programa del árbitro por separado y luego enlaza los tres programas y compara las respuestas.

Koto genera el código del protocolo para un servidor en Go y sus clientes a partir de esos mismos programas. Tú eliges el transporte. En el [ejemplo de envío de una trama por TCP](#de-un-mensaje-a-un-método-de-go), `send` se traduce en una llamada directa a un método de Go que envía la trama mediante `urex`, el entorno de ejecución de E/S de [code.hybscloud.com](https://code.hybscloud.com/).

[Instalación](#instalación) · [Primera ronda](#un-penalti-entre-dos-jugadores) · [Generación de código](#generar-el-código-del-servidor-y-del-cliente) · [Agente de programación](#trabajar-con-un-agente-de-programación) · [Ejemplos multijugador](#ejemplos-multijugador) · [E/S en Go](#conectar-un-extremo-del-protocolo-con-su-anfitrión) · [Especificación](#leer-la-especificación)

## Instalación

Necesitas Go 1.27 o posterior y [elan](https://lean-lang.org/install/) para instalar la versión de Lean que usa Koto. Añade el directorio de ejecutables de Go a `PATH` (`GOBIN` o, por defecto, `$(go env GOPATH)/bin`). Elige uno de los dos métodos de instalación.

### Solo la herramienta de línea de comandos

La herramienta de línea de comandos basta para [jugar una ronda](#un-penalti-entre-dos-jugadores) y generar el código del servidor y los clientes. Ejecuta estos comandos en un directorio vacío.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Ejecuta el comando `elan toolchain install` que muestra `koto guide`. Después, comprueba la instalación con `koto doctor`.

### Desde el código fuente

Los [ejemplos multijugador](#ejemplos-multijugador) y los de [E/S en Go](#conectar-un-extremo-del-protocolo-con-su-anfitrión) usan archivos del repositorio. Desde la raíz, instala la versión indicada de Lean, la herramienta de línea de comandos y el validador.

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

Para comprobar la instalación, ejecuta el [penalti de ejemplo](examples/penalty-kick/round.json). El delantero tira a la izquierda, el portero se lanza a la derecha y ambos reciben `true` porque es gol.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

## Un penalti entre dos jugadores

El delantero elige hacia dónde tirar y el portero, hacia dónde lanzarse. Ambos usan `true` para la izquierda y `false` para la derecha. Si eligen lados distintos, el árbitro envía `true` a ambos (gol). Si coinciden, les envía `false` (parada).

### Comprobar un participante

Guarda el [programa del árbitro](examples/penalty-kick/referee.koto) como `referee.koto` en un directorio nuevo. El árbitro calcula `goal` una sola vez y envía el resultado a cada jugador.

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

Lee la primera línea desde el punto de vista del árbitro. Recibe dos booleanos (`?Bool`), envía dos (`!Bool`) y al llegar a `end` puede cerrar la sesión. La regla de puntuación está en `let goal = shotLeft != diveLeft;`.

Puedes comprobar el programa del árbitro antes de escribir el de los jugadores. El `-` final indica que se lea el programa de la entrada estándar. Usa `-json` para obtener un [informe estructurado](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json - < referee.koto
```

El árbitro devuelve un booleano (`result_type` es `Bool`) con la sesión cerrada (`residual.HasSession` es `false`). En `required_bindings` figuran las tres operaciones que debe proporcionar el anfitrión (`recv.bool`, `send.bool` y `close`).

Si vas a comprobar varias versiones de un programa, ejecuta `export LAKE_ARTIFACT_CACHE=true` en la terminal. Lake podrá reutilizar la biblioteca de pruebas ya compilada. Lean comprobará el certificado de cada versión.

### Probar un gol y una parada

Los dos jugadores siguen el mismo protocolo. Cada uno envía una dirección, recibe el veredicto y lo devuelve. Guarda el programa del jugador que elige la izquierda como `left.koto`.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

El delantero elige la izquierda. Exporta su programa y el del árbitro con `koto ir`. Para el portero, copia el programa del delantero y cambia la dirección a la derecha.

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

Edita el código fuente en el archivo `.koto`. El archivo `.kir` exportado incluye ese código y un grafo portátil de instrucciones. Guarda cada grafo junto con su certificado de Lean, por ejemplo, `referee.kir` y `referee.kir.proof.lean`.

Guarda la siguiente alineación como `round.json`. Combina los dos grafos con el código fuente del portero.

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

Las cuatro posiciones de `peers` corresponden a las dos recepciones y los dos envíos del árbitro, en ese orden. El delantero ocupa las posiciones 1 y 3, así que el árbitro recibe primero su elección y le responde primero. Como cada jugador envía y recibe una vez, Koto [deduce que las dos posiciones con `null` corresponden al portero](realization/linking.md#which-peers-follow-from-the-declarations). [Probar una alineación ambigua](examples/penalty-kick/README.md)

Enlaza dos veces a los mismos participantes. El delantero siempre tira a la izquierda. El portero se lanza a la derecha en el primer penalti y a la izquierda en el segundo.

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

### Comparar los veredictos

Repite la parada con un solo cambio. En una copia del programa del árbitro, sustituye la primera respuesta de la línea 5 por `send true;`. El delantero siempre recibirá «gol».

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]kir/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

Las dos últimas entradas de `messages` en cada informe de enlace muestran lo que recibió cada jugador. Compara el campo `value.Bool` de cada una con el valor que devuelve el árbitro en `participants`.

| Alineación | Estirada | Recibe el delantero | Recibe el portero | Devuelve el árbitro |
| --- | --- | --- | --- | --- |
| `round.json` | Derecha | `true` | `true` | `true` |
| `save.json` | Izquierda | `false` | `false` | `false` |
| `split.json` | Izquierda | `true` | `false` | `false` |

Incluso `split.json` pasa las comprobaciones del protocolo. La primera respuesta tiene el tipo y el destinatario correctos, pero su valor incumple la regla del juego. La [prueba de puntuación](examples/penalty-kick/round_test.go) compara las dos respuestas y los tres valores de retorno con `shotLeft != diveLeft` para las cuatro combinaciones de tiro y estirada.

## Generar el código del servidor y del cliente

Genera el código del servidor a partir del grafo `referee.kir` que usaste en `round.json` y `save.json`. Solo `split.koto` contiene la respuesta errónea. Si modificas el programa original del árbitro, vuelve a exportar el grafo y a enlazar ambas rondas.

`koto ir -check` coteja cada grafo y su certificado con el código fuente. `koto target` elige el formato de salida según la extensión del archivo. Con `-check`, compara el módulo WebAssembly y el certificado guardados con los que vuelve a generar a partir del mismo grafo.

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
koto target -check -o striker.wasm striker.kir
```

| Destino | Uso del código generado |
| --- | --- |
| Servidor en Go | `referee.go` define el paquete `endpoint`. `go build` comprueba que compile. El servidor aporta el bucle de E/S. |
| Navegador | Carga `striker.wasm` directamente o importa el JavaScript compilado a partir de `striker.ts`. Envía el tiro, pasa la respuesta del árbitro al delantero y muestra el veredicto que devuelva. |
| [Cliente nativo](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | Usa la extensión `.cs` para generar código C# o `.hpp` para una cabecera C++17. |

Para este grafo, los cinco destinos ofrecen [las mismas dos funciones](realization/endpoint-ir.md#project-to-a-host-driven-target). El anfitrión empieza en la dirección 0. Consulta `KotoOffer(pc)` para conocer la siguiente operación o el valor de retorno. Tras cada intento de E/S, `KotoNext(pc, committed, received)` le da la siguiente dirección.

En la dirección 1, el delantero espera el resultado. Un cero en `received` puede significar que sigue esperando o que el portero ha parado el tiro. El anfitrión solo asigna el valor 1 a `committed` cuando termina la recepción.

| Recepción | Llamada | Dirección siguiente | Paso siguiente |
| --- | --- | ---: | --- |
| Pendiente | `KotoNext(1, 0, 0)` | 1 | Esperar el veredicto |
| Gol | `KotoNext(1, 1, 1)` | 2 | Cerrar la sesión y devolver `true` |
| Parada | `KotoNext(1, 1, 0)` | 4 | Cerrar la sesión y devolver `false` |

Prueba las tres llamadas de la tabla con Node.js 24. El resultado es `1 2 4`.

```sh
node --input-type=module <<'JS'
import { readFile } from 'node:fs/promises'
const { instance } = await WebAssembly.instantiate(await readFile('striker.wasm'))
const { KotoNext } = instance.exports
console.log(KotoNext(1, 0, 0), KotoNext(1, 1, 1), KotoNext(1, 1, 0))
JS
```

El anfitrión dirige cada mensaje al destinatario previsto en la ronda y lleva la cuenta de los bytes transferidos. En el servidor, `koto compile` permite vincular cada operación directamente a un método de Go. El [ejemplo de envío de una trama](#de-un-mensaje-a-un-método-de-go) muestra cómo funciona el método `Step` generado con `code.hybscloud.com/urex`. [Instalar el entorno de ejecución](AGENTS.md#install-the-host-runtime) · [Paquetes de E/S en Go](https://code.hybscloud.com/)

## Trabajar con un agente de programación

Los mismos programas sirven para resolver el acertijo de una puerta. Cada jugador sigue enviando una elección y esperando una respuesta. Ahora `true` significa Sol y `false` significa Luna.

En el directorio de [`left.koto`](examples/penalty-kick/left.koto) y [`right.koto`](examples/penalty-kick/right.koto), pide al agente que lea las instrucciones del proyecto y ejecute `koto guide`. Si todavía no tienes un archivo `AGENTS.md`, puedes guardar la [guía](AGENTS.md) con ese nombre.

```sh
koto guide > AGENTS.md
```

Indica al agente la regla y cómo comprobarla.

> Crea una puerta que se abra si los dos jugadores eligen el mismo símbolo y permanezca cerrada en caso contrario. Ambos deben ver el mismo resultado. Usa `left.koto` para Sol y `right.koto` para Luna.
>
> Escribe primero el programa de la puerta en Koto. Comprueba cada programa con `koto check -json -`. Enlaza las cuatro combinaciones y compara las dos respuestas con el resultado esperado. Corrige cualquier discrepancia en Koto.
>
> Exporta y verifica los grafos `.kir`. Genera el código de la puerta en Go, el de un jugador en TypeScript y el del otro en WebAssembly. Genera las dos opciones para cada jugador y vuelve a probar los cuatro casos con el código generado.

Ahora cambia una sola regla.

> Abre la puerta solo si los símbolos son distintos. Conserva los dos clientes y repite las cuatro pruebas.

La decisión de la puerta cambia en una sola línea.

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

Ahora, si ambos jugadores eligen Sol, la puerta se queda cerrada. Como el protocolo de los jugadores sigue siendo el mismo, el agente puede enlazar los grafos existentes con la nueva puerta y volver a generar solo el código Go.

## Ejemplos multijugador

Ejecuta los siguientes ejemplos desde la [raíz del repositorio](#desde-el-código-fuente) con la herramienta compilada a partir de ese código. [Guía de herramientas](tooling.md) · [Índice de ejemplos](examples/INDEX.md)

| Tarea | Ejemplos |
| --- | --- |
| Continuar una partida | [Jugar una tanda de penaltis](#jugar-una-tanda-de-penaltis) · [Cambiar el programa del delantero](#cambiar-el-programa-de-un-jugador-durante-la-ronda) |
| Gestionar una sala | [Enlazar a 15 participantes](#conectar-una-sala-multijugador) · [Planificar entradas y salidas](#cuando-entran-y-salen-jugadores) |
| Decidir con información limitada | [Retomar una revisión del marcador](#estado-que-se-conserva-en-cada-traspaso) |
| Seguir un mensaje | [Reproducir un turno](#reproducir-un-turno-desde-ambos-lados) · [Enviar por TCP](#ejecutar-el-emisor-con-urex) |

### Jugar una tanda de penaltis

En una tanda de penaltis, el [portero](examples/penalty-kick/series/keeper.koto) empieza por la derecha y cambia de lado tras cada gol. El [delantero](examples/penalty-kick/series/striker.koto) cambia de lado tras cada parada.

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

`repeat` define la secuencia de mensajes de cada turno. `become` pasa al turno siguiente la dirección elegida por el portero. Estos comandos comprueban el formato y el programa del portero y después enlazan los tres roles.

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

El grafo del portero tiene cuatro instrucciones (`graph_nodes`). A cada lado le corresponden dos, una para enviar la dirección de la estirada y otra para recibir el veredicto. El campo `period` del informe de enlace indica un gol, una parada, otro gol y otra parada. Los tres programas vuelven a sus instrucciones iniciales, de modo que [la secuencia puede repetirse](realization/roles.md#carry-a-decision-into-the-next-turn).

Tras cuatro tiros, el portero vuelve a apuntar a la derecha, pero ya ha encajado dos goles. Una [versión que cuenta los goles módulo cuatro](realization/roles.md#move-to-the-state-reached-by-this-match) necesita distinguir ese momento del inicio de la tanda. Para estas dos versiones, `koto relocate -history` calcula una tabla que el anfitrión puede seguir desde el primer tiro con un solo bit adicional junto a la dirección de la instrucción.

En [Beacon](examples/beacon/README.md), el árbitro envía `Award` al primer jugador que reclama el premio y cumple los requisitos. Recuerda quién ganó hasta que termina la ronda. Si el ganador vuelve a reclamarlo, recibe `Receipt`. Si lo reclama el otro jugador, recibe `Refused`.

### Cambiar el programa de un jugador durante la ronda

La [versión de práctica del delantero](examples/penalty-kick/practice.koto) envía el mismo tiro y recibe el mismo veredicto que la original. Siempre devuelve `true`, incluso tras una parada. `koto relocate` comprueba en qué instrucciones se puede cambiar de versión conservando las acciones pendientes y el valor de retorno.

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

```text
[null,null,2,3,null,null]
```

Usa la [dirección de la instrucción del delantero original](#generar-el-código-del-servidor-y-del-cliente) como índice, empezando por cero. Un número indica dónde reanudar la ejecución en la versión de práctica. Si la entrada vale `null`, los dos programas por sí solos no bastan para justificar el cambio.

| Dirección original | Estado | ¿Basta la información local para cambiar de versión? |
| --- | --- | --- |
| 0 o 1 | Antes del tiro o a la espera del resultado | No. El portero aún podría parar el tiro. |
| 2 o 3 | Gol | Sí. Ambas versiones devuelven `true`. Se reanuda en la misma dirección. |
| 4 o 5 | Parada | No. El programa original debe devolver `false`. |

[Ejecutar el cambio](examples/penalty-kick/README.md#change-a-player-during-a-round) · [Qué garantiza una entrada de la tabla](realization/endpoint-ir.md#resume-in-another-layout)

En la dirección 1, la ronda enlazada aporta más información. El árbitro responde primero al delantero. Si el portero ya ha leído el resultado y el delantero sigue esperando, la respuesta del delantero ya está en la cola. Ejecuta los [tres participantes en WebAssembly](examples/penalty-kick/README.md#switch-with-a-queued-verdict) con Node.js para ver cómo aprovecha este dato `koto link -replace`.

```sh
node examples/penalty-kick/queued-verdict.mjs
```

Las tres últimas líneas indican qué versión del delantero terminó cada jugada y qué valor devolvió.

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

Los dos primeros tiros acaban en gol. Como el portero ya ha leído su respuesta, el anfitrión sabe que la del delantero está en la cola. En la primera ejecución, el árbitro confirma además que su valor es `true`, lo que permite el cambio. Sin ese informe o ante una parada confirmada, el delantero original termina la jugada.

### Conectar una sala multijugador

Ocho jugadores votan para decidir si empieza la partida. Seis mesas combinan los votos por parejas y el árbitro comunica la decisión a todas las ramas del árbol. La descripción de la sala fija algunos interlocutores y deja que Koto deduzca los demás. Usa `koto link` para predecir los mensajes y valores de retorno. Después ejecuta el anfitrión en Go para comprobarlos. [Descripción de la sala](examples/lobby/inferred.json) · [Árbitro](examples/lobby/referee/role.koto)

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

`player7` vota `false`, por lo que los 15 participantes devuelven `false`. Cada una de las seis mesas transfiere su programa en ejecución a otra gorutina del mismo proceso. Al sustituir `inferred.json` por [unanimous.json](examples/lobby/unanimous.json) en ambos comandos, el resultado cambia a `all_ready=true`. En las dos ejecuciones se intercambian 28 mensajes y se realizan seis traspasos.

Los mismos participantes pueden intercambiar votos mediante colas de capacidad limitada. Si una cola se llena, la gorutina conserva el envío pendiente y lo reanuda cuando queda espacio. Antes de liberar el búfer de la papeleta, el anfitrión comprueba que la sesión se ha cerrado y que el búfer sigue a su cargo. [Transporte con colas acotadas](examples/lobby/README.md#bounded-session-transport) · [Ciclo de vida de la papeleta](examples/lobby/wire/port.go)

En una sala con un protocolo finito, `koto link -fifo` calcula la menor capacidad común de las colas que permite terminar a todos. Usa `-placements` si cada ruta admite una capacidad distinta. En la [carrera de relevos](realization/roles.md#when-everyone-sends-first), tres colas iguales necesitan dos posiciones cada una. El reparto 2–1–1 también funciona. [Asignación de capacidad a las colas](realization/linking.md#buffered-delivery)

### Estado que se conserva en cada traspaso

En una [revisión del marcador](examples/lobby/README.md#choosing-a-referee-at-handoff), el inspector siempre llama a `inspect`. Si se encarga del resto de la revisión, puede olvidar cuántas respuestas ha recibido. Si puede pasar el caso a cualquiera de los dos árbitros, el recuento importa. Uno repite `camera, score` y el otro `camera, camera, score`.

Los ciclos coinciden cada seis respuestas. A partir de los [traspasos permitidos](examples/lobby/referee/routes.json), Koto deduce que el inspector debe conservar el número de respuestas módulo seis junto con el valor actual. [Cómo interpretar el resultado](examples/pure.md#keeping-a-review-ready-for-another-move)

### Cuando entran y salen jugadores

La sala tiene una lista fija de jugadores. En la [galería](realization/discovery.md), Pip quiere conservar su guía mientras Aya y Bo se marchan y Cy entra. Tanto al principio como al final, Pip tiene garantizado un guía de Grove. Si Cy entra antes de que salgan los demás, a Pip podría tocarle un guía de Lantern durante la transición.

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto incluye la salida de Aya en `handoff.wait_for` y la entrada de Cy en `handoff.hold`. Con este plan, Cy puede entrar en cuanto Aya se vaya. Bo puede salir en cualquier momento. [Reproduce los cambios](realization/discovery.md#did-the-host-follow-the-plan) con `-applied` y consulta `applied.enabled` para saber cuáles puede aplicar el anfitrión a continuación.

### Reproducir un turno desde ambos lados

Un [jugador](examples/ports/player.koto) envía `Play(Turn(Scout, true))` y después entrega el búfer a la [pista](examples/ports/court.koto). La pista responde `Scout`. Ambos pueden coincidir en la jugada y discrepar sobre si el jugador estaba listo. Usa las [llamadas registradas](realization/ports.md#check-a-running-game) para comprobar el mensaje completo y la transferencia del búfer.

```sh
koto link -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

Cada operación admite dos reintentos. En `execution.roles` figuran siete sondeos del jugador y seis de la pista. [Reproduce solo los seis primeros eventos del jugador y los dos primeros de la pista](realization/ports.md#which-call-can-commit-next). La pista ya conoce la jugada. El jugador aún debe esperar a que termine la solicitud 7 para entregar el búfer.

Otro trabajador puede tomar el relevo mientras hay solicitudes pendientes. En el [ejemplo del marcador](realization/ports.md#derive-a-handoff-table), `koto trace -updates` genera una tabla para el emisor e identifica las actualizaciones que necesita el nuevo trabajador. El anfitrión elige el [transporte](realization/network.md). Las mismas tablas sirven para una tubería, una cola de sesión de capacidad limitada y una conexión TCP.

Una respuesta enviada antes del traspaso puede llegar después. En el [ejemplo de dos jugadores](examples/ports/handoff.md#follow-replies-after-the-cut), `live.json` indica a qué mensajes puede corresponder cada confirmación de entrega. Ejecuta `koto handoff -monitor monitor.go live.json` para generar un monitor en Go que determina qué respuestas anteriores aún pueden llegar.

## Conectar un extremo del protocolo con su anfitrión

El anfitrión del delantero consulta `KotoOffer` para averiguar qué hacer a continuación. En un servidor Go también puedes indicar a `koto compile` qué método implementa cada operación. El método `Step` generado llama directamente al anfitrión e intenta una operación por llamada.

Ejecuta los ejemplos desde la [raíz del repositorio](#desde-el-código-fuente). Puedes usar un [anfitrión en memoria](#comprobar-un-programa), reproducir un [intercambio grabado](#comprobar-una-traza-de-ejecución) o ejecutar el [emisor TCP con `urex`](#ejecutar-el-emisor-con-urex).

### Comprobar un programa

Este programa envía `true`, espera una confirmación, cierra la sesión y libera su búfer. [Código del intercambio](examples/compiler/exchange.koto)

```text
resource buffer payload;
session !Bool.?Unit.end;
send true;
recv Unit;
close;
release payload;
return true;
```

Aquí `?Unit` indica la recepción de un acuse de recibo sin datos. Tras `close`, el extremo sigue siendo propietario de `payload` y debe liberar el búfer antes de devolver el resultado.

Puedes comprobar el intercambio antes de elegir un anfitrión. Koto indica cuántas operaciones ha comprobado y qué recursos siguen a cargo del extremo al terminar.

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions; 0 residual resources; session present: false
```

Para ver qué comprueba la declaración de sesión, haz una copia del archivo y cambia `send true;` por `send ();`. Ejecuta `koto check` sobre la copia. El diagnóstico señala la línea modificada con el mensaje `expected send Bool`. El valor `()` tiene tipo `Unit`.

### Compilar y ejecutar el programa

El [archivo de enlace](examples/compiler/host.json) asocia cada operación a un método del [anfitrión en memoria escrito en Go](examples/compiler/exchange/host.go). Estos comandos vuelven a generar el archivo Go del ejemplo, el certificado de Lean y el registro JSON de las entradas de la verificación. A continuación, verifican el código generado con el código fuente y el anfitrión, y ejecutan el intercambio.

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

La [prueba en Go](examples/compiler/exchange/exchange_test.go) espera la salida `true [1 2 3 4]`. El programa devuelve `true`. El anfitrión registra `1` al enviar, `2` al recibir, `3` al cerrar la sesión y `4` al liberar el búfer. [Contrato del compilador y el anfitrión](compiler.md)

Con este anfitrión en memoria y la versión de Go usada en la prueba, el método `Step` generado y el escrito a mano producen los mismos bytes de instrucciones y las mismas reubicaciones. La máquina generada completa sus cuatro operaciones sin asignaciones de memoria en el *heap*. [Reproducir la comparación en Go](examples/compiler/README.md#reproduce-cost-checks)

### Comprobar una traza de ejecución

El anfitrión en memoria responde de inmediato. Con un socket, una sola recepción puede requerir varios sondeos. Comprueba el [grafo portátil](examples/branching/echo.kir) del [programa de eco](examples/branching/echo.koto) y reproduce las [respuestas registradas](examples/branching/trace.json) para ver qué valor devuelve.

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

El primer sondeo indica `wouldBlock`, así que el programa ignora el valor provisional `true`. El siguiente entrega `false`. El programa reenvía ese valor y lo devuelve como resultado.

El [informe](realization/execution.md#acceptance-and-output) distingue dos hechos. `execution.source_done` indica si el programa ha devuelto su resultado y `execution.requests_drained` si han terminado todas las solicitudes de E/S admitidas. En esta traza, ambos campos valen `true`.

En una copia de la traza, cambia `"more": false` por `"more": true` en la última notificación y vuelve a reproducirla. Koto rechaza `release payload` porque la solicitud 7 todavía usa el búfer. [Formato de la traza y comprobación de préstamos](realization/execution.md)

### De un mensaje a un método de Go

Volvamos al bit con el que el árbitro comunica el resultado. En cuanto el anfitrión acepta la trama, el programa puede avanzar más allá de `send`. El jugador puede haber leído ya el resultado mientras el entorno de ejecución aún usa el búfer. Por eso el [emisor](examples/framed/send.koto) cierra la salida y libera el búfer en dos pasos distintos.

```text
resource buffer payload;
session !Bool.end;
send true;
close;
release payload;
return true;
```

`koto ir` produce cuatro instrucciones. A partir del [archivo de enlace](examples/framed/host.json), `koto compile` genera un método `Step` que llama directamente al [anfitrión en Go](examples/framed/host.go) y devuelve `(progress, result, done, err)`. El anfitrión implementa las tres operaciones de E/S con `urex`.

| Dirección | Instrucción en `send.kir` | Código Go generado | Método de `urex` |
| ---: | --- | --- | --- |
| 0 | `["send",true,1]` | `host.SendBool(true)` | `Framed.TrySend` |
| 1 | `["close",2]` | `host.CloseOutput()` | `Framed.End` |
| 2 | `["release",0,3]` | `host.ReleasePayload()` | `Receipt.Return` |
| 3 | `["return",true]` | `return 0, true, true, nil` | — |

`Framed.TrySend` devuelve un recibo al aceptar la trama. El cierre de la salida impide nuevos envíos. El anfitrión usa el recibo para determinar cuándo puede liberar el búfer.

En `["release",0,3]`, `0` identifica el primer recurso, `payload`, y `3` es la dirección a la que se avanza si la operación tiene éxito. Si `Receipt.Return` devuelve `ErrWouldBlock`, `Step` se queda en la dirección 2. La siguiente llamada vuelve a intentar liberar el búfer sin reenviar el veredicto. Si la liberación tiene éxito, esa misma llamada devuelve `true` con `done` activado.

### Ejecutar el emisor con urex

Para mostrar ese intervalo, el [anfitrión de prueba](examples/framed/host.go) representa `true` con una carga útil de 8193 bytes, todos de valor `1`. Los primeros 8192 llenan un bloque. El último ocupa un segundo bloque, lo que permite [detener la prueba](examples/framed/send_test.go) justo antes de que el entorno de ejecución procese la última notificación de finalización.

Ejecuta estos comandos desde la raíz del repositorio en Linux 6.18 o posterior con `io_uring` habilitado. Basta con Go estándar y un compilador de C para el detector de carreras de datos. Atomix Go es opcional.

Los comandos compilan `send.kir` en una copia temporal del [módulo de ejemplo](examples/framed/go.mod), verifican el código Go generado con el grafo y el anfitrión y comparan el emisor con una versión escrita a mano mediante una conexión TCP local.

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

El destinatario ya ha leído los 8193 bytes y `Receipt.Return` aún devuelve `ErrWouldBlock`. Otro trabajador puede reanudar la ejecución en la dirección 2 si mantiene el acceso al propietario original de la E/S. Cuando el entorno de ejecución libera el búfer, la siguiente llamada a `Step` devuelve el recibo a `urex` y termina con `true`. El destinatario recibe una sola trama. [Emisor de tramas TCP](examples/framed/README.md) · [Prueba de traspaso](examples/framed/send_test.go)

## Leer la especificación

Para los extremos finitos con secuencias y bifurcaciones, Lean comprueba que el código fuente y el grafo ofrecen las mismas operaciones y devuelven los mismos valores ante las mismas respuestas. En los [roles recurrentes](realization/roles.md#checking-a-cycle), la comparación abarca cualquier secuencia finita de sondeos.

El anfitrión planifica la ejecución de los participantes, realiza las operaciones de E/S y lleva la cuenta de los préstamos pendientes. El límite de sondeos depende de los reintentos permitidos. Para garantizar un plazo real también hay que acotar la duración de los sondeos y la espera de cada participante hasta que pueda ejecutarse.

Una versión nueva del programa puede reanudar la ejecución en una instrucción verificada mientras el propietario original se ocupa de las solicitudes de E/S pendientes. Dada una secuencia fija de eventos por cada vía de ejecución, Koto puede deducir hasta dónde debe avanzar cada una antes de que el anfitrión pueda liberar un búfer compartido.

Ejecuta `koto-validate -timeout 2h` desde la raíz del repositorio para comprobar la distribución independiente. Las referencias siguientes describen el diseño del lenguaje, los resultados demostrados y los supuestos de cada uno.

| Tema | Documentación |
| --- | --- |
| Lenguaje | [Descripción del lenguaje](KOTO.md) · [Núcleo](kernel.md) · [Notación](notation.md) · [Pruebas e hipótesis](correspondence.md) |
| Ejecución | [Relevo y custodia de la E/S](realization/execution.md#worker-retries-at-a-surviving-custodian) · [Orden de liberación](realization/retirement.md) · [Comprobación de recibos](realization/causality.md) |
| Generación de código | [Formatos de destino](realization/endpoint-ir.md) · [Una función auxiliar que llama directamente al anfitrión](examples/pure.md#native-calls) |
| Comprobaciones y límites | [Validación](validation.md) · [Límites de sondeo](realization/progress.md) · [Arquitectura](architecture.md) · [Obligaciones de prueba](metatheory/properties.md) · [Índice del repositorio](INDEX.md) |

## Licencia

[Licencia MIT](LICENSE). © 2026 Robin He y [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
