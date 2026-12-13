# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Pruebas de rendimiento](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Informes de cobertura de Go](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![Referencia de comandos](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | **Español** | [日本語](README.ja.md) | [Français](README.fr.md)

Koto es un lenguaje de programación de sistemas para interacciones multijugador. Cada participante tiene un pequeño programa, llamado *extremo del protocolo*, que describe los mensajes que intercambia y los recursos a su cargo.

En un penalti, el árbitro decide si hay gol. Ambos jugadores deben ver el mismo resultado, incluso si actualizas el juego mientras uno de ellos sigue esperando la respuesta.

Puedes comprobar el programa del árbitro por separado y luego enlazarlo con los del delantero y el portero para ver qué recibe cada jugador. Koto guarda los programas comprobados como grafos de instrucciones portátiles. Esta es su representación intermedia (IR). A partir de los mismos grafos puedes generar el árbitro para un servidor Go con el entorno de ejecución de `code.hybscloud.com` y un jugador para el navegador.

[Jugar una ronda](#un-penalti-entre-dos-jugadores) · [Trabajar con un agente de programación](#trabajar-con-un-agente-de-programación) · [Jugar una tanda de penaltis](#jugar-una-tanda-de-penaltis)

## Instalación

Usa Go 1.27 o posterior y [elan](https://lean-lang.org/install/). Añade a `PATH` el directorio donde Go instala los ejecutables (`GOBIN`, o `$(go env GOPATH)/bin` por defecto).

**Desde el código fuente.** Para ejecutar los ejemplos de esta copia del repositorio, instala desde su directorio raíz la versión de Lean que le corresponde, el compilador y el validador.

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

**Herramienta de línea de comandos publicada.** También puedes probar Koto sin descargar el repositorio. Empieza en un directorio vacío para que la herramienta tenga su propio módulo de Go.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Ejecuta el comando de `elan` que indica la guía del compilador instalado. Después comprueba la instalación con `koto doctor`.

Si vas a comprobar varias versiones de un programa, ejecuta `export LAKE_ARTIFACT_CACHE=true` en la terminal. Lake podrá reutilizar la biblioteca de pruebas ya compilada. Lean comprobará el certificado de cada versión.

## Un penalti entre dos jugadores

Desde la raíz del repositorio, ejecuta la [ronda de ejemplo](examples/penalty-kick/round.json). El delantero tira a la izquierda, el portero se lanza a la derecha y los dos reciben `true` porque es gol.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

Para preparar la misma ronda por tu cuenta, abre un directorio vacío y guarda el [programa del árbitro](examples/penalty-kick/referee.koto) como `referee.koto`. Hay gol si el portero se lanza al lado contrario al tiro. El árbitro compara las dos direcciones una sola vez y envía el mismo valor de `goal` a ambos jugadores.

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

Lee la primera línea desde el punto de vista del árbitro. Cada `?Bool` indica que recibe un booleano, cada `!Bool` que envía uno y `end` que ya puede cerrar la sesión.

### Comprobar un participante

Puedes comprobar el programa del árbitro antes de escribir los de los jugadores. El `-` final indica que el borrador se lee de la entrada estándar. Con `-json` obtienes un [informe que otras herramientas pueden procesar](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json - < referee.koto
```

El informe indica `Bool` en `result_type` y `false` en `residual.HasSession`. El árbitro devuelve el veredicto con la sesión cerrada. El servidor tendrá que proporcionar las tres operaciones que figuran en `required_bindings` (`recv.bool`, `send.bool` y `close`).

### Probar un gol y una parada

Los dos jugadores envían una dirección y esperan el veredicto. Guarda este programa como `left.koto`. Para la dirección, `true` significa izquierda y `false`, derecha.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

Exporta los programas del árbitro y del delantero como grafos `.kir`. Conserva cada grafo junto con su archivo `.proof.lean`. Para el portero, copia el programa del jugador y cambia la dirección.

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

Juega dos veces. En el segundo penalti cambia solo el lado al que se lanza el portero.

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

Las dos últimas entradas de `messages` muestran los veredictos. En `participants` puedes ver qué devuelve cada uno de los tres programas.

| Alineación | Tiro | Estirada | Ambas respuestas | Los tres valores de retorno |
| --- | --- | --- | --- | --- |
| `round.json` | Izquierda | Derecha | `true` | `true` |
| `save.json` | Izquierda | Izquierda | `false` | `false` |

La sesión establece que el árbitro envía dos booleanos. Las dos jugadas permiten comprobar su significado. La [prueba de la regla del gol](examples/penalty-kick/round_test.go) cubre las cuatro combinaciones de tiro y estirada.

## Trabajar con un agente de programación

> Tiro a la izquierda. Si el portero se lanza a la izquierda, los dos debemos ver una parada. Si se lanza a la derecha, los dos debemos ver un gol. Comprueba ambas jugadas antes de generar el árbitro en Go y el jugador para el navegador.

Dale al agente la regla, los dos resultados esperados y la salida de `koto guide`. La [guía del compilador](AGENTS.md) incluye los tres archivos anteriores y los comandos para comprobarlos. Si el proyecto ya tiene instrucciones, consérvalas y pide al agente que lea también la guía. En un directorio nuevo y vacío puedes guardarla directamente.

```sh
koto guide > AGENTS.md
```

Imagina que alguien cambia la regla por `let goal = true;`. El árbitro sigue pasando `koto check`, pero al exportar el grafo modificado, `save.json` también da gol. Al agente le basta con corregir `referee.koto`, volver a comprobarlo y repetir las dos jugadas con el grafo corregido. Los programas de los jugadores quedan intactos.

## Generar el código del servidor y del cliente

Una vez que ambas jugadas dan el resultado esperado, contrasta los grafos guardados y sus pruebas con los dos archivos fuente. Genera cada programa a partir del grafo que figura en la ronda.

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
```

En `endpoint`, el paquete Go que acabas de generar, `KotoOffer` le indica al servidor qué operación le toca. El anfitrión la intenta y le pasa el resultado a `KotoNext`. Si la E/S tiene que esperar, `committed = 0` deja pendiente la operación. Un servidor Go también puede enlazar las operaciones directamente con la pila nativa, como hace el emisor de tramas TCP con `urex.Framed.TrySend`. [Llamadas del anfitrión](realization/endpoint-ir.md#project-to-a-host-driven-target) · [Enlace con Go](examples/framed/host.go)

En el navegador, carga `striker.wasm` o importa el JavaScript compilado a partir de `striker.ts`. Cuando llegue la respuesta del árbitro, pásasela al jugador y muestra el veredicto que devuelva. Para un cliente nativo, `.cs` genera código C# y `.hpp` una cabecera C++17. [Destinos para el cliente](examples/penalty-kick/README.md#compile-the-striker-for-a-client)

Para usar `code.hybscloud.com/urex` en un servidor Go, añade el paquete al módulo del servidor. Requiere Linux 6.18 o posterior con `io_uring` habilitado. Funciona con Go estándar. Atomix Go es opcional. [Instalar el entorno de ejecución](AGENTS.md#install-the-host-runtime) · [Paquetes de E/S para Go](https://code.hybscloud.com/)

Ejecuta los demás ejemplos desde la raíz del repositorio de Koto con el compilador correspondiente. [Guía de herramientas](tooling.md)

## Jugar una tanda de penaltis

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

Con `repeat`, los mensajes siguen el mismo orden en cada turno. `become` pasa la dirección elegida al turno siguiente. Comprueba primero el formato, luego el programa del portero y, por último, enlaza los tres participantes.

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

El portero solo necesita cuatro instrucciones (`graph_nodes`). Para cada lado, puede estar a punto de enviar su dirección o a la espera del veredicto. El campo `period` del informe muestra un gol, una parada, otro gol y otra parada. Los tres programas vuelven a sus instrucciones iniciales, así que [la secuencia puede repetirse](realization/roles.md#carry-a-decision-into-the-next-turn).

Tras cuatro tiros, el portero vuelve a apuntar a la derecha, pero ya ha encajado dos goles. Una [versión que cuenta los goles módulo cuatro](realization/roles.md#move-to-the-state-reached-by-this-match) necesita distinguir ese momento del inicio de la tanda. Para estas dos versiones, `koto relocate -history` calcula una tabla que el anfitrión puede seguir desde el primer tiro con un solo bit adicional junto a la dirección de la instrucción.

En [Beacon](examples/beacon/README.md), el árbitro envía `Award` al primer jugador que reclama el premio y cumple los requisitos. Recuerda quién ganó hasta que termina la ronda. Si el ganador vuelve a reclamarlo, recibe `Receipt`. Si lo reclama el otro jugador, recibe `Refused`.

## Cambiar el programa de un jugador durante la ronda

Volvamos al penalti individual. Imagina que añades un modo de práctica al delantero. El jugador envía el mismo tiro y recibe el mismo veredicto, pero siempre devuelve `true`. Si ya se ha lanzado el penalti, ¿cuándo puede entrar esta versión y devolver el resultado que prometió el delantero original? `koto relocate` lo comprueba en cada instrucción del programa original.

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

```text
[null,null,2,3,null,null]
```

Consulta la tabla con la dirección de instrucción del programa original. Si solo se considera el programa del delantero, en la dirección 1 aún son posibles ambos resultados. Después de un gol puede cambiar en la dirección 2, cerrar la sesión y devolver `true`. Tras una parada, la entrada 4 contiene `null` porque el programa original aún debe devolver `false`. [Ejecutar el cambio](examples/penalty-kick/README.md#change-a-player-during-a-round) · [Qué garantiza una entrada de la tabla](realization/endpoint-ir.md#resume-in-another-layout)

El árbitro responde primero al delantero y después al portero. Si el delantero sigue esperando cuando el portero recibe su respuesta, el entorno ya sabe que el veredicto del delantero está en su cola. Para cambiar su programa en la dirección 1, también importa el valor de ese veredicto. Ejecuta los tres participantes en WebAssembly con Node.js. [Probar el cambio con un veredicto en la cola](examples/penalty-kick/README.md#switch-with-a-queued-verdict)

```sh
node examples/penalty-kick/queued-verdict.mjs
```

Las tres últimas líneas indican qué versión del delantero terminó cada jugada y qué valor devolvió.

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

Las dos primeras ejecuciones reproducen el mismo gol. Cuando se informa de que la cola contiene `true`, se puede cambiar el programa del delantero. Si el valor sigue sin conocerse, el programa debe poder responder a cualquiera de los dos veredictos. Un `false` exige conservar el delantero original, ya que el de práctica devolvería `true` en una parada.

## Conectar una sala multijugador

El mismo procedimiento sirve para una sala de ocho jugadores que votan si empieza la partida. Seis mesas combinan los votos por parejas y el árbitro comunica la decisión a todas las ramas del árbol. La descripción de la sala fija algunos interlocutores y deja que Koto deduzca los demás. Ejecuta una sala y compara sus mensajes y valores de retorno con la predicción del enlazador. [Descripción de la sala](examples/lobby/inferred.json) · [Árbitro](examples/lobby/referee/role.koto)

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

Un jugador ha votado `false`, así que todos los participantes devuelven `false`. Cada una de las seis mesas transfiere su extremo en ejecución a otra gorutina de Go.

La misma sala admite colas `sess` de capacidad limitada. Si una cola está llena, el adaptador conserva la suspensión de `kont` que produce `takt.Step` y reintenta el mismo envío cuando queda espacio. El anfitrión usa `tempo` para llevar la cuenta de los intercambios y registrar si se ha liberado la papeleta. Antes de liberarla, comprueba con `cove` que la sesión está cerrada y que todavía tiene la papeleta a su cargo. [Transporte con colas acotadas](examples/lobby/README.md#bounded-session-transport) · [Ciclo de vida de la papeleta](examples/lobby/wire/port.go)

En una sala con un protocolo finito, `koto link -fifo` calcula la menor capacidad común de las colas que permite terminar a todos. Usa `-placements` si cada ruta admite una capacidad distinta. En la [carrera de relevos](realization/roles.md#when-everyone-sends-first), tres colas iguales necesitan dos posiciones cada una. El reparto 2–1–1 también funciona. [Asignación de capacidad a las colas](realization/linking.md#buffered-delivery)

### Cuando entran y salen jugadores

La sala tiene una lista fija de jugadores. En la [galería](realization/discovery.md), Pip quiere conservar su guía mientras Aya y Bo se marchan y Cy entra. Tanto al principio como al final, Pip tiene garantizado un guía de Grove. Si Cy entra antes de que salgan los demás, a Pip podría tocarle un guía de Lantern durante la transición.

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto incluye la salida de Aya en `handoff.wait_for` y la entrada de Cy en `handoff.hold`. Con este plan, Cy puede entrar en cuanto Aya se vaya. Bo puede salir en cualquier momento. [Reproduce los cambios](realization/discovery.md#did-the-host-follow-the-plan) con `-applied` y consulta `applied.enabled` para saber cuáles puede aplicar el anfitrión a continuación.

## Conectar un extremo del protocolo con su anfitrión

Un jugador puede salir mientras el servidor todavía está enviando un mensaje. Incluso después de que el destinatario lo lea, el entorno de ejecución puede seguir usando el búfer del emisor. ¿Cómo sabe el anfitrión cuándo puede liberarlo?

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

La declaración `!Bool.?Unit.end` se lee de izquierda a derecha. `!Bool` indica que se envía un booleano, `?Unit` que se recibe una confirmación sin datos y `end` que ya se puede cerrar la sesión. Tras `close`, el proceso sigue siendo propietario de `payload`, por lo que libera el búfer antes de devolver el resultado.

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

En una copia de la traza, cambia `"more": false` por `"more": true` en la última notificación. Koto rechaza `release payload` porque la solicitud sigue usando el búfer. En una conexión real, `urex` entrega un recibo al emisor cuando acepta la trama. Aunque el destinatario ya haya leído el último byte, `Receipt.Return` aún puede devolver `ErrWouldBlock`. La operación solo tiene éxito cuando el envío ha terminado y el entorno de ejecución ha liberado el almacenamiento. [Formato de las trazas y comprobación de préstamos](realization/execution.md) · [Envío de tramas por TCP](examples/framed/README.md)

## Leer la especificación

Para los protocolos finitos, Lean comprueba que el código fuente de cada participante y su grafo compilado ofrecen las mismas operaciones y devuelven los mismos valores ante las mismas respuestas. Para los [roles recurrentes](realization/roles.md#checking-a-cycle), comprueba la concordancia en cualquier secuencia finita de sondeos. El anfitrión realiza las operaciones de E/S, planifica la ejecución de los participantes y lleva la cuenta de los recursos prestados. [Descripción del lenguaje](KOTO.md) · [Núcleo](kernel.md) · [Notación](notation.md) · [Pruebas e hipótesis](correspondence.md)

Un anfitrión puede reanudar el programa revisado en una posición verificada mientras las operaciones de E/S pendientes siguen a cargo de su propietario original. Dada una secuencia fija de eventos por cada vía de ejecución, Koto también deduce hasta dónde debe avanzar cada vía antes de liberar un búfer compartido. [Relevo y custodia de la E/S](realization/execution.md#worker-retries-at-a-surviving-custodian) · [Orden de liberación](realization/retirement.md) · [Comprobación de recibos](realization/causality.md)

Para una función auxiliar que termina, Koto también puede generar llamadas directas a funciones del anfitrión. [Formatos de destino](realization/endpoint-ir.md) · [Ejemplo de función auxiliar](examples/pure.md#native-calls)

Ejecuta `koto-validate` desde la raíz del código fuente para repetir las comprobaciones de la distribución. La arquitectura y la metateoría describen el lenguaje completo y sus obligaciones de prueba. El número máximo de sondeos depende del presupuesto de reintentos del anfitrión. Las garantías sobre plazos reales requieren una verificación aparte. [Validación](validation.md) · [Límites de sondeo](realization/progress.md) · [Arquitectura](architecture.md) · [Obligaciones de prueba](metatheory/properties.md) · [Índice del repositorio](INDEX.md)

## Licencia

[Licencia MIT](LICENSE). © 2026 Robin He y [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
