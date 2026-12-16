# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Pruebas de rendimiento](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Informes de cobertura de Go](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![Referencia de comandos](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | **Español** | [日本語](README.ja.md) | [Français](README.fr.md)

Koto es un lenguaje de representación intermedia para protocolos de juegos multijugador. El programa de cada participante representa un *extremo del protocolo* y describe los mensajes que intercambia y los recursos que tiene a su cargo.

Imagina que quieres añadir penaltis a un juego. El delantero elige hacia dónde tirar, el portero decide hacia dónde lanzarse y el árbitro comunica el resultado a ambos. Puedes comprobar por separado el orden de los mensajes del árbitro. Después, antes de elegir el transporte, enlaza los tres programas para ver si ambos jugadores reciben el veredicto correcto.

A partir de esos mismos programas puedes generar el código del servidor en Go y el de los clientes. El [ejemplo de envío de una trama](#de-un-mensaje-a-un-método-de-go) sigue una instrucción `send` hasta la llamada directa al método del anfitrión en Go, que envía los datos mediante el entorno de ejecución de E/S de [code.hybscloud.com](https://code.hybscloud.com/).

[Instalación](#instalación) · [Primera ronda](#un-penalti-entre-dos-jugadores) · [Agente de programación](#trabajar-con-un-agente-de-programación) · [Generación de código](#generar-el-código-del-servidor-y-del-cliente) · [Ejemplos multijugador](#ejemplos-multijugador) · [E/S en Go](#conectar-un-extremo-del-protocolo-con-su-anfitrión) · [Especificación](#leer-la-especificación)

## Instalación

Usa Go 1.27 o posterior para compilar las herramientas y [elan](https://lean-lang.org/install/) para instalar Lean. Añade a `PATH` el directorio donde Go instala los ejecutables (`GOBIN`, o `$(go env GOPATH)/bin` por defecto). Elige uno de los dos métodos siguientes.

### Solo la herramienta de línea de comandos

Con la herramienta de línea de comandos puedes jugar la [primera ronda](#un-penalti-entre-dos-jugadores) y generar código para el servidor y el cliente. Crea un módulo de Go para la herramienta en un directorio vacío.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Ejecuta el comando de `elan` que indica la guía del compilador instalado. Después comprueba la instalación con `koto doctor`.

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

El delantero y el portero eligen un lado cada uno. Si eligen lados distintos, es gol (`true`). Si coinciden, el portero para el tiro (`false`).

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

Lee `session` desde el punto de vista del árbitro. Los dos `?Bool` corresponden a las elecciones que recibe y los dos `!Bool`, a los veredictos que envía. Al llegar a `end`, puede cerrar la sesión.

Si vas a comprobar varias versiones de un programa, ejecuta `export LAKE_ARTIFACT_CACHE=true` en la terminal. Lake podrá reutilizar la biblioteca de pruebas ya compilada. Lean comprobará el certificado de cada versión.

Comprueba el programa del árbitro antes de escribir los de los jugadores. El `-` final indica que el código se lee de la entrada estándar y `-json` solicita un [informe estructurado](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json - < referee.koto
```

El informe muestra `Bool` en `result_type` y `false` en `residual.HasSession`. El árbitro devuelve un booleano con la sesión ya cerrada. La lista `required_bindings` indica qué operaciones debe proporcionar el anfitrión (`recv.bool`, `send.bool` y `close`).

### Probar un gol y una parada

Los dos jugadores envían una dirección y esperan el veredicto. Guarda este programa como `left.koto`. Para la dirección, `true` significa izquierda y `false`, derecha.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

Exporta los programas del árbitro y del delantero con `koto ir`. Cada archivo `.kir` incluye el código fuente `.koto` y un grafo de instrucciones portátil. Guárdalo junto con su certificado, como `referee.kir.proof.lean`. Para el portero, copia el programa del jugador e invierte la dirección.

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

Guarda esta alineación como `round.json`. Enlaza los grafos del árbitro y del delantero con el código fuente del portero.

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

El árbitro recibe primero el tiro del delantero y le responde a él primero. Como cada jugador envía y recibe una sola vez, Koto deduce que las dos posiciones con `null` corresponden al portero. [Cómo se deducen las conexiones](realization/linking.md#which-peers-follow-from-the-declarations) · [Probar una alineación ambigua](examples/penalty-kick/README.md)

Enlaza la ronda dos veces. Para el segundo tiro, cambia solo el lado al que se lanza el portero.

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

Ahora haz que los jugadores reciban veredictos distintos. En una copia del árbitro, cambia la primera respuesta (línea 5) por `send true;`. Repite la parada con esa copia.

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]kir/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

El delantero tira a la izquierda en los tres casos. En cada informe, consulta `value.Bool` en las dos últimas entradas de `messages`. Cada jugador devuelve la respuesta que recibe. El valor que devuelve el árbitro aparece en `participants`.

| Alineación | Estirada | Recibe el delantero | Recibe el portero | Devuelve el árbitro |
| --- | --- | --- | --- | --- |
| `round.json` | Derecha | `true` | `true` | `true` |
| `save.json` | Izquierda | `false` | `false` | `false` |
| `split.json` | Izquierda | `true` | `false` | `false` |

Los tres casos pasan las comprobaciones del protocolo. En `split.json` el árbitro envía dos booleanos en el orden previsto, pero le concede al delantero un gol que el portero ha evitado. La regla del juego exige que ambas respuestas coincidan. La [prueba de puntuación](examples/penalty-kick/round_test.go) cubre las cuatro combinaciones de tiro y estirada.

### Trabajar con un agente de programación

Encarga al agente un solo extremo del protocolo y dale una regla que pueda comprobar tanto en el emisor como en los destinatarios. Pídele que lea las instrucciones del proyecto y la [guía](AGENTS.md) que imprime `koto guide`. Si el proyecto aún no tiene un archivo `AGENTS.md`, puedes guardar la guía directamente.

```sh
koto guide > AGENTS.md
```

> Comprueba `referee.koto` sin cambiar los programas de los jugadores. Para un tiro a la izquierda, se espera una parada en `save.json` y un gol en `round.json`. Compara las dos respuestas y los tres valores devueltos con el veredicto esperado. Indica qué jugador recibe una respuesta incorrecta en `split.json`. Cuando pasen los dos casos originales, genera el árbitro en Go y el cliente del delantero para el navegador.

Las dos alineaciones originales leen `referee.kir`. Si modificas el código fuente, vuelve a generar el grafo antes de repetir los dos tiros. De lo contrario, el enlazador seguirá usando la versión anterior del árbitro.

```sh
koto check referee.koto
koto ir -o referee.kir referee.koto
koto link round.json
koto link save.json
```

## Generar el código del servidor y del cliente

Vuelve a los programas originales del árbitro y del delantero. Con `koto ir -check` compruebas que cada grafo y su certificado corresponden al código fuente actual. Con `koto target`, la extensión del archivo de salida determina el lenguaje o formato binario.

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
```

| Destino | Uso del código generado |
| --- | --- |
| Servidor en Go | `go build referee.go` comprueba que el paquete generado, `endpoint`, se compila correctamente. |
| Navegador | Carga `striker.wasm` directamente o importa el JavaScript compilado a partir de `striker.ts`. Envía el tiro, pasa la respuesta del árbitro al delantero y muestra el veredicto que devuelva. |
| [Cliente nativo](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | Usa la extensión `.cs` para generar código C# o `.hpp` para una cabecera C++17. |

Los cinco destinos ofrecen las mismas [dos funciones](realization/endpoint-ir.md#project-to-a-host-driven-target). Empieza en la instrucción 0. Llama a `KotoOffer` para consultar la siguiente operación o el valor final. Tras intentar la operación, pasa el resultado a `KotoNext` para obtener la dirección de la siguiente instrucción. Si la E/S se bloqueara, `committed = 0` mantiene la dirección actual. El anfitrión lleva la cuenta de los bytes ya transferidos.

En un servidor Go puedes vincular las operaciones a métodos del anfitrión al compilar. El método `Step` que genera `koto compile` los llama directamente. El [emisor de tramas](#de-un-mensaje-a-un-método-de-go) usa `code.hybscloud.com/urex` para enviar una trama, cerrar la salida y liberar el búfer. [Instalar el entorno de ejecución](AGENTS.md#install-the-host-runtime) · [Paquetes de E/S para Go](https://code.hybscloud.com/)

## Ejemplos multijugador

Vuelve a la [raíz del repositorio](#desde-el-código-fuente) y usa la herramienta compilada con ese código fuente. Puedes jugar una tanda de penaltis, [cambiar el programa de un jugador durante la ronda](#cambiar-el-programa-de-un-jugador-durante-la-ronda) o [conectar una sala de 15 participantes](#conectar-una-sala-multijugador). [Guía de herramientas](tooling.md) · [Índice de ejemplos](examples/INDEX.md)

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

Usa la dirección de la instrucción original como índice, empezando por cero. En la dirección 1 el delantero todavía espera. Puede recibir cualquiera de los dos veredictos, así que la entrada vale `null`. Tras un gol, la entrada 2 permite que la versión de práctica continúe en la dirección 2, cierre la sesión y devuelva `true`. Tras una parada, la entrada 4 vale `null` porque el delantero debe devolver `false`. [Ejecutar el cambio](examples/penalty-kick/README.md#change-a-player-during-a-round) · [Qué garantiza una entrada de la tabla](realization/endpoint-ir.md#resume-in-another-layout)

El árbitro responde primero al delantero. Si el portero ya ha recibido el veredicto y el delantero sigue esperando, la respuesta de este último ya está en la cola. `koto link -replace` puede tenerlo en cuenta. Ejecuta los [tres participantes en WebAssembly](examples/penalty-kick/README.md#switch-with-a-queued-verdict) con Node.js.

```sh
node examples/penalty-kick/queued-verdict.mjs
```

Las tres últimas líneas indican qué versión del delantero terminó cada jugada y qué valor devolvió.

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

Los dos primeros tiros acaban en gol. Lo que cambia es la información disponible en la dirección 1. Una vez que el portero ha recibido su respuesta, el informe del árbitro confirma que el delantero leerá `true` y el anfitrión puede hacer el cambio. Sin ese informe, o si hay una parada en la cola, conserva el programa original.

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

El receptor necesita saber qué respuestas pueden llegar todavía. El emisor necesita saber cuándo puede reutilizar el búfer. Aunque el destinatario ya haya leído el mensaje entero, el entorno de ejecución de E/S puede seguir usando el búfer.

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

Una vez comprobado el intercambio, asigna un método de Go a cada una de sus cuatro operaciones. El archivo de enlace identifica los métodos y el anfitrión en memoria los implementa. Compila el programa, verifica el archivo Go generado con el mismo código fuente y el mismo anfitrión, y ejecuta el ejemplo. [Archivo de enlace](examples/compiler/host.json) · [Anfitrión en Go](examples/compiler/exchange/host.go)

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

La prueba en Go comprueba la salida `true [1 2 3 4]`. El booleano es el valor devuelto. Los cuatro números registran, en orden, el envío, la recepción, el cierre y la liberación del búfer. Junto al archivo Go, `koto compile` escribe un certificado de Lean y un registro JSON de las entradas usadas en la verificación. [Ejemplo ejecutable en Go](examples/compiler/exchange/exchange_test.go) · [Contrato del compilador y el anfitrión](compiler.md)

Con este anfitrión en memoria y la versión de Go usada en la prueba, el método `Step` generado y el escrito a mano producen los mismos bytes de instrucciones y las mismas reubicaciones. La máquina generada completa sus cuatro operaciones sin asignaciones de memoria en el *heap*. [Reproducir la comparación en Go](examples/compiler/README.md#reproduce-cost-checks)

### Comprobar una traza de ejecución

El anfitrión en memoria responde de inmediato a cada operación. En un socket, una recepción puede necesitar varios sondeos. El ejemplo de eco incluye el código fuente `.koto`, un grafo de instrucciones portable `.kir` y un registro de las respuestas del anfitrión. Comprueba el grafo y reproduce esas respuestas para ver qué valor devuelve el eco. [Código del eco](examples/branching/echo.koto) · [IR portable](examples/branching/echo.kir) · [Eventos registrados](examples/branching/trace.json)

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

El primer intento de recepción indica `wouldBlock` y contiene `true` como valor provisional. El siguiente recibe `false` correctamente, de modo que el programa reenvía `false` y devuelve ese mismo valor. El búfer sigue prestado hasta que llega la notificación final de la solicitud correspondiente. En el informe JSON, `execution.source_done` indica si el programa ha terminado y `execution.requests_drained` si han concluido todas las solicitudes de E/S.

En una copia de la traza, cambia `"more": false` por `"more": true` en la última notificación. Koto rechaza `release payload` porque la solicitud sigue usando el búfer. [Formato de las trazas y comprobación de préstamos](realization/execution.md)

### De un mensaje a un método de Go

Al árbitro le basta un bit para comunicar el resultado de un penalti. Cuando el jugador lo recibe, el entorno de ejecución todavía puede estar usando el búfer de envío del servidor. Por ello, el [emisor](examples/framed/send.koto) trata el cierre de la salida y la liberación del búfer como dos operaciones distintas.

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

En la [prueba del emisor](examples/framed/send_test.go), el anfitrión representa `true` con 8193 bytes a propósito. Los primeros 8192 llenan un bloque y el último ocupa un segundo bloque. Así se puede pausar la prueba justo antes de que el entorno de ejecución procese la última notificación de finalización.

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
