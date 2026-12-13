# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Pruebas de rendimiento](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Informes de cobertura de Go](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![Referencia de comandos](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | **Español** | [日本語](README.ja.md) | [Français](README.fr.md)

Koto es un lenguaje de programación de sistemas para interacciones multijugador. Cada participante se programa por separado. Su programa, llamado *extremo del protocolo*, describe los mensajes que intercambia y los recursos a su cargo.

Imagina que añades un penalti a un mundo compartido. El delantero y el portero eligen un lado cada uno. Las dos pantallas deben mostrar el mismo resultado, aunque cambies la regla que decide el gol. Escribe la regla una sola vez en el árbitro y envía su veredicto a ambos jugadores.

Comprueba cada extremo por separado y enlaza los tres para ver qué recibe cada jugador. Koto permite exportar los programas comprobados como grafos de instrucciones portátiles, su representación intermedia (IR). Los mismos grafos sirven para generar el árbitro de un servidor Go con el entorno de ejecución de `code.hybscloud.com` y el delantero de un cliente web. [Probar el penalti](#un-penalti-entre-dos-jugadores) · [Trabajar con un agente de programación](#trabajar-con-un-agente-de-programación)

## Instalación

Usa Go 1.27 o posterior. Añade a `PATH` el directorio donde Go instala los ejecutables (`GOBIN`, o `$(go env GOPATH)/bin` por defecto). Para usar una versión publicada, instala la herramienta de línea de comandos y abre la guía que la acompaña.

```sh
go install code.hybscloud.com/koto/cmd/koto@latest
koto guide
```

La guía indica qué versión de Lean debes instalar con elan. Si tienes una copia del código fuente de Koto, puedes instalar desde la raíz del repositorio la versión indicada de Lean, la herramienta de línea de comandos y el validador de la distribución. [Instalar elan](https://lean-lang.org/install/)

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
```

Si vas a comprobar varias versiones de un programa, ejecuta `export LAKE_ARTIFACT_CACHE=true` en la terminal. Lake podrá reutilizar la biblioteca de pruebas ya compilada. Lean comprobará el certificado de cada versión.

Para conectar un servidor Go a la red, añade `code.hybscloud.com/urex` a su módulo. Necesita Linux 6.18 o posterior con io_uring habilitado. Funciona con Go estándar. Atomix Go es opcional. [Instalar el entorno de ejecución](AGENTS.md#install-the-host-runtime) · [Paquetes de E/S para Go](https://code.hybscloud.com/)

## Un penalti entre dos jugadores

Hay gol si el portero se lanza al lado contrario al tiro. El árbitro compara las dos direcciones una sola vez y envía el valor de `goal` a cada jugador. [Código del árbitro](examples/penalty-kick/referee.koto)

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

Lee la primera línea desde el punto de vista del árbitro. `?Bool` indica que recibe un booleano, `!Bool` que envía uno y `end` que ya puede cerrar la sesión. Desde la raíz del repositorio de Koto, enlaza a los tres participantes de la [jugada de ejemplo](examples/penalty-kick/round.json).

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

El delantero tira a la izquierda y el portero se lanza a la derecha. El campo `messages` recoge los cuatro pasos de la jugada.

| Mensaje | Valor | En el campo |
| --- | --- | --- |
| striker → referee | `true` | Tiro a la izquierda |
| keeper → referee | `false` | Estirada a la derecha |
| referee → striker | `true` | Gol |
| referee → keeper | `true` | Gol |

Cualquiera de los jugadores puede enviar un `Bool`. Con `["striker", null, "striker", null]` la ronda indica que el árbitro recibe primero el tiro del delantero y le responde a él primero. Cada jugador hace un envío y recibe una respuesta, así que los dos huecos corresponden al portero. Si pones `null` en la primera posición, Koto muestra a ambos jugadores como posibles remitentes. [Probar la ronda ambigua](examples/penalty-kick/README.md) · [Cómo se deducen las demás conexiones](realization/linking.md#which-peers-follow-from-the-declarations)

La sesión fija el tipo de la respuesta. Para comprobar si el árbitro acierta, la prueba recorre las cuatro combinaciones de tiro y estirada. En cada jugada comprueba las dos respuestas y los tres valores de retorno. [Prueba de la regla del gol](examples/penalty-kick/round_test.go)

## Trabajar con un agente de programación

> Tiro a la izquierda. Si el portero se lanza a la izquierda, los dos debemos ver una parada. Si se lanza a la derecha, los dos debemos ver un gol. Enséñame las dos jugadas y luego genera el árbitro para Go y mi jugador para el navegador.

`koto doctor` comprueba las herramientas y `koto guide` muestra la guía del proyecto, que incluye un árbitro, un jugador y la definición de la ronda. En un directorio nuevo y vacío, guárdala para que el agente pueda consultarla. [Guía incluida](AGENTS.md)

```sh
koto doctor
koto guide > AGENTS.md
```

En un proyecto existente, el agente puede consultar `koto guide` junto con las instrucciones del propio proyecto.

### Comprobar un participante

Empieza solo con el archivo `referee.koto` de la guía. Sin haber escrito aún los programas de los jugadores, el agente ya puede pasar el borrador al verificador por la entrada estándar. [Resultados en formato legible por herramientas](tooling.md#machine-readable-results)

```sh
koto check -timeout 30m -json - < referee.koto
```

El informe indica `Bool` en `result_type` y `false` en `residual.HasSession`. El árbitro devuelve el veredicto con la sesión cerrada. El servidor tendrá que proporcionar las tres operaciones que figuran en `required_bindings` (`recv.bool`, `send.bool` y `close`).

### Probar un gol y una parada

Guarda el jugador de la guía como `left.koto`. Exporta el árbitro y el delantero. Después, copia el programa del jugador y cambia la dirección para que el portero se lance a la derecha. Conserva cada grafo `.kir` junto a su archivo `.proof.lean`.

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

Guarda `round.json` tal como aparece en la guía. Combina los dos grafos con `right.koto` para el portero. Para probar una parada, cambia solo al portero en una segunda alineación.

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

Las dos últimas entradas de cada lista `messages` muestran la respuesta que recibe cada jugador.

| Ronda | Recibe el delantero | Recibe el portero |
| --- | --- | --- |
| `round.json` (gol) | `true` | `true` |
| `save.json` (parada) | `false` | `false` |

Prueba a poner `let goal = true;` en el árbitro. La sesión sigue pasando la comprobación. Vuelve a exportar el árbitro y a probar las dos jugadas. Ahora, incluso en `save.json`, ambos jugadores ven un gol. Restablece `shotLeft != diveLeft`, exporta el árbitro de nuevo y comprueba la parada.

### Generar el código del servidor y del cliente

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

Ejecuta los ejemplos que siguen desde la raíz del repositorio de Koto. El primero usa WebAssembly para cambiar de delantero durante el penalti. [Guía de herramientas](tooling.md)

## Cambiar el programa de un jugador durante la ronda

Imagina que la creadora le añade al delantero un modo de práctica. El jugador envía el mismo tiro y recibe el mismo veredicto, pero siempre devuelve `true`. Si ya se ha lanzado el penalti, ¿cuándo puede entrar esta versión y devolver el resultado que prometió el delantero original? `koto relocate` lo comprueba en cada instrucción del programa original.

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

## Jugar una tanda de penaltis

¿Qué pasa si cada jugador recuerda el último tiro? El [portero](examples/penalty-kick/series/keeper.koto) cambia de lado tras un gol. El [delantero](examples/penalty-kick/series/striker.koto) cambia de lado tras una parada. Ninguno cuenta los tiros.

```sh
koto link -repeat examples/penalty-kick/series/series.json
```

Fíjate en el campo `period`. Tras un gol, una parada, otro gol y otra parada, los tres participantes vuelven a sus instrucciones iniciales. A partir de ahí puede repetirse la [serie](realization/roles.md). En [Beacon](examples/beacon/README.md), el árbitro recuerda quién ganó. Si el ganador vuelve a reclamar el premio, recibe el comprobante original.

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

Para las colas de capacidad limitada, `koto link -fifo` calcula la menor capacidad común que permite terminar el protocolo finito de la sala. Con `-placements` puedes obtener las asignaciones mínimas cuando cada cola admite una capacidad distinta. [Asignación de capacidad a las colas](realization/linking.md#buffered-delivery)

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

El ejemplo de envío de tramas TCP usa el mismo mecanismo para comunicarse por la red. Los métodos Go llaman a `urex` para enviar una trama, cerrar la salida y devolver el recibo del envío. [Envío de tramas por TCP](examples/framed/README.md)

### Comprobar una traza de ejecución

El anfitrión en memoria responde de inmediato a cada operación. En un socket, una recepción puede necesitar varios sondeos. El ejemplo de eco incluye el código fuente `.koto`, un grafo de instrucciones portable `.kir` y un registro de las respuestas del anfitrión. Comprueba el grafo y reproduce esas respuestas para ver qué valor devuelve el eco. [Código del eco](examples/branching/echo.koto) · [IR portable](examples/branching/echo.kir) · [Eventos registrados](examples/branching/trace.json)

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

El primer intento de recepción indica `wouldBlock` y contiene `true` como valor provisional. El siguiente recibe `false` correctamente, de modo que el programa reenvía `false` y devuelve ese mismo valor. El búfer sigue prestado hasta que llega la notificación final de la solicitud correspondiente. En el informe JSON, `source_done` indica si el programa ha terminado y `requests_drained` si han concluido todas las solicitudes de E/S.

En una copia de la traza, cambia `"more": false` por `"more": true` en la última notificación. Koto rechaza `release payload` porque la solicitud sigue usando el búfer. En una conexión real, `urex` entrega un recibo al emisor cuando acepta la trama. Aunque el destinatario ya haya leído el último byte, `Receipt.Return` aún puede devolver `ErrWouldBlock`. La operación solo tiene éxito cuando el envío ha terminado y el entorno de ejecución ha liberado el almacenamiento. [Formato de las trazas y comprobación de préstamos](realization/execution.md) · [Envío de tramas por TCP](examples/framed/README.md)

## Leer la especificación

Para los protocolos finitos, Lean comprueba que el código fuente de cada participante y su grafo de instrucciones compilado ofrecen las mismas operaciones y devuelven los mismos valores ante las mismas respuestas. El anfitrión aporta los eventos reales de E/S e identifica los recursos que siguen prestados. [Descripción del lenguaje](KOTO.md) · [Núcleo](kernel.md) · [Notación](notation.md) · [Pruebas e hipótesis](correspondence.md)

Un anfitrión puede reanudar el programa revisado en una posición verificada mientras las operaciones de E/S pendientes siguen a cargo de su propietario original. Dada una secuencia fija de eventos por cada vía de ejecución, Koto también deduce hasta dónde debe avanzar cada vía antes de liberar un búfer compartido. [Relevo y custodia de la E/S](realization/execution.md#worker-retries-at-a-surviving-custodian) · [Orden de liberación](realization/retirement.md) · [Comprobación de recibos](realization/causality.md)

Para una función auxiliar que termina, Koto también puede generar llamadas directas a funciones del anfitrión. [Formatos de destino](realization/endpoint-ir.md) · [Ejemplo de función auxiliar](examples/pure.md#native-calls)

Ejecuta `koto-validate` desde la raíz del código fuente para repetir las comprobaciones de la distribución. La arquitectura y la metateoría describen el lenguaje completo y sus obligaciones de prueba. El número máximo de sondeos depende del presupuesto de reintentos del anfitrión. Las garantías sobre plazos reales requieren una verificación aparte. [Validación](validation.md) · [Límites de sondeo](realization/progress.md) · [Arquitectura](architecture.md) · [Obligaciones de prueba](metatheory/properties.md) · [Índice del repositorio](INDEX.md)

## Licencia

[Licencia MIT](LICENSE). © 2026 Robin He y [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
