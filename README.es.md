# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Pruebas de rendimiento](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Informes de cobertura de Go](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![Referencia de comandos](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | **Español** | [日本語](README.ja.md) | [Français](README.fr.md)

Koto es un lenguaje de representación intermedia para protocolos de juegos multijugador. Cada participante tiene su propio programa, llamado *extremo del protocolo*, que describe los mensajes que intercambia y los recursos a su cargo.

Imagina que, en un mismo [penalti](#un-penalti-entre-dos-jugadores), el delantero ve «gol» y el portero ve «parada». Ambos han recibido un booleano, tal como exige el protocolo. Con Koto puedes comprobar el programa del árbitro por separado y luego enlazarlo con los dos jugadores para ver dónde divergen las respuestas.

Cuando la ronda dé el resultado esperado, genera el código del servidor y de los clientes a partir de esos mismos programas. Tú eliges el transporte. En el [ejemplo de la mesa de juego](#generar-un-servicio-en-go-y-dos-clientes), un servicio en Go se comunica con clientes en TypeScript y WebAssembly. El [ejemplo de envío por TCP](#de-un-mensaje-a-un-método-de-go) muestra cómo `send` se convierte en una llamada directa a un método de Go que usa `urex`, el entorno de ejecución de E/S de [code.hybscloud.com](https://code.hybscloud.com/).

[Instalación](#instalación) · [Primera ronda](#un-penalti-entre-dos-jugadores) · [Generación de código](#generar-el-código-del-servidor-y-del-cliente) · [Agente de programación](#trabajar-con-un-agente-de-programación) · [Ejemplos multijugador](#ejemplos-multijugador) · [E/S en Go](#conectar-un-extremo-del-protocolo-con-su-anfitrión) · [Especificación](#leer-la-especificación)

## Instalación

Necesitas Go 1.27 o posterior y [elan](https://lean-lang.org/install/) para instalar la versión de Lean que utiliza Koto. Añade el directorio de ejecutables de Go a `PATH` (`GOBIN` o, por defecto, `$(go env GOPATH)/bin`). Elige una de las dos opciones de instalación.

### Solo la herramienta de línea de comandos

Para el penalti y el [ejercicio con un agente de programación](#trabajar-con-un-agente-de-programación) basta con instalar la CLI de Koto. Ejecuta estos comandos en un directorio vacío.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Ejecuta el comando `elan toolchain install` que muestra `koto guide` y después usa `koto doctor` para comprobar que las herramientas están disponibles.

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

Cada jugador envía una dirección. El delantero decide hacia dónde chutar y el portero hacia dónde lanzarse. Para ambos, `true` significa izquierda y `false`, derecha. El árbitro comunica el resultado a los dos. Si las direcciones son distintas, es gol (`true`). Si coinciden, es parada (`false`).

### Comprobar un participante

Empieza por el [árbitro](examples/penalty-kick/referee.koto). Guarda este programa como `referee.koto` en un directorio nuevo.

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

Lee la primera línea de izquierda a derecha. Cada `?Bool` indica que el árbitro recibe un booleano y cada `!Bool`, que envía uno. Al llegar a `end` puede cerrar la sesión. Una sola expresión, `shotLeft != diveLeft`, determina las dos respuestas y el valor de retorno.

Puedes comprobar el programa del árbitro antes de escribir el de los jugadores. El `-` final indica que se lea el programa de la entrada estándar. Usa `-json` para obtener un [informe estructurado](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json - < referee.koto
```

El informe muestra `Bool` en `result_type` y `false` en `residual.HasSession`. El árbitro devuelve el resultado con la sesión cerrada. La lista `required_bindings` indica las tres operaciones que debe implementar el anfitrión (`recv.bool`, `send.bool` y `close`).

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

Usa `left.koto` para el delantero. Exporta los programas del árbitro y del delantero con `koto ir`. Haz una copia del programa del jugador y cambia la dirección para que el portero se lance a la derecha.

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

Edita los archivos `.koto`. Cada archivo `.kir` contiene el código fuente en el momento de la exportación y un grafo de instrucciones portátil. Guárdalo junto a su certificado de Lean, como en el caso de `referee.kir` y `referee.kir.proof.lean`.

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

Las entradas de `peers` siguen el orden de las operaciones del árbitro. El delantero es el primero en enviar su dirección al árbitro y el primero en recibir el resultado. Cada jugador envía y recibe un solo mensaje, así que Koto puede [deducir que las dos posiciones `null` corresponden al portero](realization/linking.md#which-peers-follow-from-the-declarations). Prueba [qué ocurre si hay dos asignaciones posibles](examples/penalty-kick/README.md).

Enlaza dos veces a los mismos participantes. El delantero siempre tira a la izquierda. El portero se lanza a la derecha en el primer penalti y a la izquierda en el segundo.

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

### Comparar los veredictos

Reproduce la discrepancia del principio. En una copia del programa del árbitro, cambia el primer `send goal;` de la línea 5 por `send true;`. Repite la jugada de la parada con este árbitro.

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]kir/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

Las dos últimas entradas de `messages` en cada informe de enlace son las respuestas del árbitro. Compara sus campos `value.Bool` con el `value.Bool` del árbitro en `participants`.

| Alineación | Estirada | Recibe el delantero | Recibe el portero | Devuelve el árbitro |
| --- | --- | --- | --- | --- |
| `round.json` | Derecha | `true` | `true` | `true` |
| `save.json` | Izquierda | `false` | `false` | `false` |
| `split.json` | Izquierda | `true` | `false` | `false` |

Las tres rondas pasan las comprobaciones del protocolo. En `split.json`, el árbitro envía un booleano al jugador correcto en el momento previsto, pero anuncia un gol tras una parada. La [prueba de la regla de puntuación](examples/penalty-kick/round_test.go) recorre las cuatro combinaciones de tiro y estirada y comprueba que ambas respuestas y los tres valores de retorno coincidan con `shotLeft != diveLeft`.

## Generar el código del servidor y del cliente

Vuelve al árbitro original. El cambio en `split.koto` dejó intacto `referee.kir`. Si modificas `referee.koto`, vuelve a exportar el grafo y a enlazar las dos rondas.

Primero comprueba que los grafos y certificados guardados siguen correspondiendo a sus fuentes. Después, `koto target` genera el código de cada extremo en el formato que indica la extensión del archivo. El último comando usa `-check` para comparar el módulo WebAssembly y su certificado con los recién generados.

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

En la dirección 1 el delantero espera el resultado. Un cero en `received` puede indicar que aún no ha llegado la respuesta o que el portero ha parado el balón. El bit `committed` distingue ambos casos.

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

Con estas dos funciones, el anfitrión se encarga de dirigir los mensajes y llevar la cuenta de los bytes transferidos. Con un [rol enlazado](#generar-un-servicio-en-go-y-dos-clientes), Koto también puede comprobar el interlocutor en cada intercambio. En el servidor, `koto compile` permite asociar cada operación directamente a un método de Go, como en el [envío de una trama](#de-un-mensaje-a-un-método-de-go). [Instalar el entorno de ejecución del anfitrión](AGENTS.md#install-the-host-runtime) · [Paquetes de E/S en Go](https://code.hybscloud.com/)

## Trabajar con un agente de programación

Imagina un acertijo en el que dos jugadores eligen símbolos para abrir una puerta. Puedes reutilizar los programas del penalti. Cada jugador sigue enviando una elección y esperando una respuesta. La puerta ocupa el lugar del árbitro.

Empieza con [`left.koto`](examples/penalty-kick/left.koto) y [`right.koto`](examples/penalty-kick/right.koto). Pide al agente que lea las instrucciones del proyecto y ejecute `koto guide`. En un proyecto nuevo, puedes guardar la [guía](AGENTS.md) como `AGENTS.md` con el siguiente comando. Omite este paso si el archivo ya existe.

```sh
koto guide > AGENTS.md
```

Dale al agente la regla y una forma de comprobar el resultado.

> Crea una puerta para dos jugadores. Usa `left.koto` para el Sol y `right.koto` para la Luna. La puerta solo se abre si los dos eligen el Sol o los dos eligen la Luna. Ambos deben ver el mismo resultado.
>
> Escribe primero `gate.koto`. Comprueba cada extremo con `koto check -json -`. Enlaza las cuatro combinaciones y contrasta las dos respuestas con la regla. Corrige cualquier discrepancia en el código fuente de Koto.
>
> Exporta y verifica los grafos `.kir`. Genera Go para la puerta, TypeScript para un cliente y WebAssembly para el otro. Incluye ambas opciones en cada cliente. Vuelve a probar los cuatro casos con el código generado.

Cuando pasen las cuatro pruebas, pide un solo cambio.

> Abre la puerta únicamente si los símbolos son distintos. Conserva los dos clientes y repite las cuatro pruebas.

El cambio se limita a una línea del programa de la puerta.

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

Si los dos jugadores eligen el Sol, la puerta ahora permanece cerrada. Si uno cambia a la Luna, se abre. El agente puede enlazar los grafos existentes de los jugadores con la nueva puerta y regenerar solo el programa en Go. Los mismos cuatro casos permiten comprobar qué ve cada jugador.

## Ejemplos multijugador

Ejecuta los siguientes ejemplos desde la [raíz del repositorio](#desde-el-código-fuente) con la herramienta compilada a partir de ese código. [Guía de herramientas](tooling.md) · [Índice de ejemplos](examples/INDEX.md)

| Tarea | Ejemplos |
| --- | --- |
| Continuar una partida | [Jugar una tanda de penaltis](#jugar-una-tanda-de-penaltis) · [Cambiar el programa del delantero](#cambiar-el-programa-de-un-jugador-durante-la-ronda) |
| Gestionar una sala | [Enlazar a 15 participantes](#conectar-una-sala-multijugador) · [Planificar entradas y salidas](#cuando-entran-y-salen-jugadores) |
| Decidir con información limitada | [Retomar una revisión del marcador](#estado-que-se-conserva-en-cada-traspaso) · [Elegir una salida segura](#elegir-una-salida-con-un-solo-bit) |
| Seguir un mensaje | [Reproducir un turno](#reproducir-un-turno-desde-ambos-lados) · [Recuperar una respuesta perdida](#recuperar-una-respuesta-perdida) · [Enviar por TCP](#ejecutar-el-emisor-con-urex) |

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

### Elegir una salida con un solo bit

Una de las tres salidas está cerrada. El jugador solo ve si la del este está cerrada. Si está abierta, es la única salida segura en los dos casos posibles. Si está cerrada, tanto el norte como el oeste están abiertos. El [jugador](examples/ports/exit.koto) usa `choose` para elegir la primera ruta segura en el orden de la declaración `East | North | West`.

```sh
koto check examples/ports/exit.koto
koto trace -events examples/ports/exit-closed.json examples/ports/exit.koto
```

En el [turno registrado](examples/ports/exit-closed.json), la salida este está cerrada. El primer intento de envío devuelve `wouldBlock`. El trabajador 1 toma el relevo y envía `North`. El informe muestra `"returned": 1` porque la numeración de las rutas empieza en cero. [Prueba a enviar `West`](realization/ports.md#choose-from-one-observation).

### Reproducir un turno desde ambos lados

Un [jugador](examples/ports/player.koto) envía `Play(Turn(Scout, true))` y después entrega el búfer a la [pista](examples/ports/court.koto). La respuesta `Scout` confirma la jugada, pero no indica si el jugador estaba listo. Reproduce las [llamadas registradas](realization/ports.md#check-a-running-game) para comprobar los dos campos y la transferencia de propiedad del búfer.

```sh
koto link -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

Cada operación admite dos reintentos. En `execution.roles` figuran siete sondeos del jugador y seis de la pista. [Reproduce solo los seis primeros eventos del jugador y los dos primeros de la pista](realization/ports.md#which-call-can-commit-next). La pista ya conoce la jugada. El jugador aún debe esperar a que termine la solicitud 7 para entregar el búfer.

Otro trabajador puede tomar el relevo mientras hay solicitudes pendientes. En el [ejemplo del marcador](realization/ports.md#derive-a-handoff-table), `koto trace -updates` genera una tabla para el emisor e identifica las actualizaciones que necesita el nuevo trabajador. El anfitrión elige el [transporte](realization/network.md). Las mismas tablas sirven para una tubería, una cola de sesión de capacidad limitada y una conexión TCP.

Una respuesta enviada antes del traspaso puede llegar después. En el [ejemplo de dos jugadores](examples/ports/handoff.md#follow-replies-after-the-cut), `live.json` indica a qué mensajes puede corresponder cada confirmación de entrega. Ejecuta `koto handoff -monitor monitor.go live.json` para generar un monitor en Go que determina qué respuestas anteriores aún pueden llegar.

### Recuperar una respuesta perdida

Ada y Bo reclaman el mismo objeto. La mesa se lo concede a Ada, pero la primera respuesta se pierde mientras el entorno de E/S aún retiene el búfer. Otro trabajador debe entregar la decisión original sin volver a conceder el objeto.

A partir de las llamadas y entregas registradas, `koto link` puede [planificar las operaciones restantes y calcular cuántos espacios de búfer hacen falta como mínimo](realization/ports.md#plan-a-route-change). Esta ronda requiere dos. El primero conserva la trama original. El segundo sirve para enviar la respuesta a Bo y luego reenviar la de Ada.

El [ejemplo en vivo](examples/framed/README.md#retry-an-award-on-a-new-route) sigue ese orden en un servidor Go con clientes en TypeScript y WebAssembly. Requiere Node.js 24 y la [configuración de E/S para Linux](examples/framed/README.md#run).

```sh
sh examples/framed/award.sh
```

Ambos clientes ven que gana Ada. Al intercambiar los asientos, ambos ven que gana Bo. El responsable original de la E/S devuelve el primer búfer tras la última finalización.

Para jugar toda la ronda en Go, ejecuta `sh examples/framed/native.sh`. El script [genera la mesa y los dos jugadores](examples/framed/README.md#generate-the-table-and-both-players) y juega la ronda primero con tramas y después con un flujo de bytes.

### Generar un servicio en Go y dos clientes

La [mesa](examples/framed/testdata/award/table.koto) da prioridad al asiento norte. La [configuración de la ronda](examples/framed/testdata/award/round.json) sitúa a Ada en el norte y a Bo en el sur. Aunque la solicitud de Bo llegue antes, la mesa lee primero la de Ada. Usa la misma configuración para generar [un servicio en Go que puedas importar](realization/ports.md#run-a-role-inside-a-go-service) y [dos extremos para los clientes](realization/ports.md#portable-linked-endpoints).

En Linux, ejecuta estos comandos desde la raíz del repositorio para compilar el servicio con las dependencias del ejemplo.

```sh
out=$(mktemp -d)
cp examples/framed/go.mod examples/framed/go.sum "$out/"
round=examples/framed/testdata/award/round.json
mkdir "$out/award"
koto link -protocol -role table -transport framed -package award -o "$out/award/table.go" "$round"
koto link -protocol -role north -o "$out/north.ts" "$round"
koto link -protocol -role south -o "$out/south.wasm" "$round"
go -C "$out" build ./award
```

El servicio en Go usa `urex.Framed`. El anfitrión de cada cliente se encarga del transporte. Mientras el cliente norte espera el resultado, `KotoPeer()` devuelve `1`, la posición de la mesa en la lista de participantes. Pasa a `KotoCommit(peer, rank)` la posición del remitente real. Si la respuesta viene del sur, `KotoCommit(3, 1)` deja al cliente a la espera. Si el mismo valor viene de la mesa, `KotoCommit(1, 1)` lo hace avanzar.

Cuando cambia el trabajador, el servicio mantiene activo al propietario de los recursos de E/S. Incluso después de que el jugador vea el resultado, puede quedar pendiente la liberación del búfer.

## Conectar un extremo del protocolo con su anfitrión

El anfitrión puede consultar `KotoOffer` para ejecutar un extremo portátil paso a paso. En Go también puedes asociar cada operación a un método del anfitrión al compilar. El método `Step` generado llama a esos métodos directamente.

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

Cuando el jugador lee el resultado del penalti, el entorno de ejecución aún puede estar usando el búfer de envío. El [emisor](examples/framed/send.koto) puede avanzar más allá de `send` en cuanto el anfitrión acepta la trama. El cierre de la salida y la liberación del búfer son dos pasos distintos.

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

El [anfitrión de prueba](examples/framed/host.go) representa `true` con 8193 bytes de valor `1`. El tamaño se ha elegido para que solo el último byte ocupe un segundo bloque. Así, la [prueba](examples/framed/send_test.go) puede detenerse después de que el destinatario lea el resultado y antes de que el entorno de ejecución procese la última notificación de finalización.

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
