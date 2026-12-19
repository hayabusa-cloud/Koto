# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Pruebas de rendimiento](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Informes de cobertura de Go](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![Referencia de comandos](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | **Español** | [日本語](README.ja.md) | [Français](README.fr.md)

Protocolos multijugador compilados a Go, C#, C++17, TypeScript y WebAssembly.

## Descripción general

Koto es un lenguaje y un compilador que permiten describir y comprobar cómo se comunican los participantes de un juego multijugador.

En el [ejemplo del penalti](#un-penalti-entre-dos-jugadores), el árbitro envía a cada jugador un valor booleano que indica si ha sido gol. Supón que el delantero tira a la izquierda y el portero se lanza al mismo lado. Es una parada. Si el delantero ve «gol» y el portero ve «parada», las dos respuestas tienen el tipo esperado, pero solo una es correcta.

En Koto, cada participante tiene un pequeño programa que representa un *extremo del protocolo*. Describe los mensajes que intercambia y los recursos que tiene a su cargo. Solo el programa del árbitro necesita la regla que determina si hay gol.

`koto check` comprueba el tipo y el orden de los mensajes de un participante. Incluso el árbitro que da dos veredictos contradictorios pasa esta comprobación. Con `koto link` puedes ejecutar los tres programas juntos y [comparar las dos respuestas](#comparar-los-veredictos) con el resultado esperado antes de escribir el código de red. Un [agente de programación](#trabajar-con-un-agente-de-programación) puede corregir el programa del árbitro y repetir la jugada sin modificar los programas de los jugadores.

Estos mismos programas forman una representación intermedia (IR) tipada a partir de la cual Koto [genera el código del servidor y de los clientes](#generar-el-código-del-servidor-y-del-cliente). El [ejemplo del servicio en Go](#generar-un-servicio-en-go-y-dos-clientes) conecta clientes en TypeScript y WebAssembly con un servidor en Go que utiliza `urex`, el entorno de ejecución de E/S de [code.hybscloud.com](https://code.hybscloud.com/).

[Instalación](#instalación) · [Primera ronda](#un-penalti-entre-dos-jugadores) · [Generación de código](#generar-el-código-del-servidor-y-del-cliente) · [Agente de programación](#trabajar-con-un-agente-de-programación) · [Servicio en Go](#generar-un-servicio-en-go-y-dos-clientes) · [E/S en Go](#conectar-un-extremo-del-protocolo-con-su-anfitrión) · [Ejemplos multijugador](#ejemplos-multijugador) · [Plataformas](#plataformas-compatibles) · [Especificación](#leer-la-especificación)

## Instalación

Instala Go 1.27 o posterior y [elan](https://lean-lang.org/install/). Koto utiliza Lean para comprobar los certificados que genera para tus programas. Las dos opciones de instalación explican cómo elegir la versión de Lean adecuada. Añade a `PATH` el directorio de ejecutables de Go (`GOBIN` o, por defecto, `$(go env GOPATH)/bin`).

### Solo la herramienta de línea de comandos

Para probar el penalti sin clonar el repositorio, instala la versión publicada de la CLI en un directorio vacío. Para seguir el tutorial completo, [compila desde el código fuente](#desde-el-código-fuente) de los ejemplos.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
GOWORK=off go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Ejecuta el comando `elan toolchain install` que muestra `koto guide` y después usa `koto doctor` para comprobar que las herramientas están disponibles. Ya puedes [jugar la primera ronda](#un-penalti-entre-dos-jugadores) sin compilar Koto desde el código fuente.

### Desde el código fuente

Para el [ejercicio con un agente de programación](#trabajar-con-un-agente-de-programación), el [servicio en Go](#generar-un-servicio-en-go-y-dos-clientes) y los [ejemplos multijugador](#ejemplos-multijugador), ejecuta estos comandos desde la raíz del repositorio.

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

El delantero elige hacia dónde chutar y el portero hacia dónde lanzarse. Cada uno envía al árbitro `true` para la izquierda o `false` para la derecha. Si eligen lados distintos, el árbitro responde a ambos con `true` (gol). Si coinciden, responde con `false` (parada).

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

Cada jugador envía una dirección y devuelve como resultado la respuesta del árbitro. Guarda el programa del jugador que elige la izquierda en `left.koto`.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

El delantero tira a la izquierda. Haz una copia del programa para el portero y cambia el valor que envía para que se lance a la derecha.

```sh
sed 's/send true;/send false;/' left.koto > right.koto
```

Guarda los tres roles y sus conexiones en `round.json`.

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

Las entradas de `peers` siguen el orden en que el árbitro recibe y envía los mensajes. El árbitro lee primero la elección del delantero y también le responde primero. Como cada jugador envía y recibe un solo mensaje, Koto puede [deducir que las dos entradas `null` corresponden al portero](realization/linking.md#which-peers-follow-from-the-declarations). La [guía del penalti](examples/penalty-kick/README.md) muestra qué pasa cuando hay dos asignaciones posibles.

Ejecuta `koto link` para ver el gol. Luego asigna al portero el mismo programa que al delantero. Los dos eligen la izquierda y el portero detiene el tiro.

```sh
koto link round.json
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link save.json
```

### Comparar los veredictos

Para reproducir la discrepancia, copia el programa del árbitro y sustituye `send goal;` por `send true;` en la línea 5. Repite la jugada que acabó en parada. Solo cambia la respuesta que recibe el delantero.

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]koto/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

Las dos últimas entradas de `messages` en cada informe de enlace son las respuestas del árbitro. Compara sus campos `value.Bool` con el `value.Bool` del árbitro en `participants`.

| Alineación | Estirada | Recibe el delantero | Recibe el portero | Devuelve el árbitro |
| --- | --- | --- | --- | --- |
| `round.json` | Derecha | `true` | `true` | `true` |
| `save.json` | Izquierda | `false` | `false` | `false` |
| `split.json` | Izquierda | `true` | `false` | `false` |

Las tres rondas pasan las comprobaciones del protocolo. En `split.json`, solo el delantero ve «gol». La [prueba de puntuación](examples/penalty-kick/round_test.go) verifica la regla del juego directamente. Para cada una de las cuatro combinaciones de tiro y estirada, compara las dos respuestas y los tres valores de retorno con `shotLeft != diveLeft`.

## Generar el código del servidor y del cliente

| Punto de partida | Comando | Código generado |
| --- | --- | --- |
| Un extremo del protocolo | `koto target` | Un programa que el anfitrión ejecuta paso a paso |
| Un rol `protocol` enlazado | `koto link -protocol -role` | Un [extremo que comprueba el interlocutor indicado por el anfitrión](#generar-un-servicio-en-go-y-dos-clientes) |
| Un rol enlazado que usa `urex` | Añade `-transport framed` o `-transport stream` | Un ejecutable en Go por defecto o un paquete importable si añades `-package` |
| Un anfitrión en Go con métodos de E/S | `koto compile` | Un [método `Step`](#de-un-mensaje-a-un-método-de-go) que llama directamente a esos métodos |

### Exportar un extremo portátil

Puedes generar un cliente directamente del código fuente con `koto target -o striker.ts left.koto`. Para usar el mismo grafo de instrucciones en varios destinos, guárdalo con `koto ir`. Conserva cada archivo `.kir` junto con su certificado de Lean. Para el árbitro, los archivos son `referee.kir` y `referee.kir.proof.lean`.

Vuelve a los programas originales del árbitro y del delantero. Los siguientes comandos exportan los dos grafos y usan `-check` para comparar los archivos guardados con una nueva exportación. La extensión del archivo de salida indica a `koto target` qué lenguaje o formato binario debe generar.

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto

koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
koto target -check -o striker.wasm striker.kir
```

Vuelve a usar la entrada original con `koto target -check`. En este ejemplo, `striker.wasm` se generó a partir de `striker.kir`, por lo que el certificado comprueba ese grafo. Al compilar `left.koto` directamente puedes obtener [el mismo código con un certificado distinto](realization/endpoint-ir.md#project-to-a-host-driven-target).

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

El delantero solo necesita saber si la recepción se ha completado y qué valor llegó. El anfitrión elige la conexión y lleva la cuenta de los bytes transferidos.

## Trabajar con un agente de programación

Imagina que estás diseñando un acertijo para dos jugadores. Cada uno elige el Sol o la Luna y espera a ver si se abre una puerta. Puedes reutilizar los programas de los jugadores del penalti. Cada uno envía un valor booleano y recibe otro.

Dale al agente los dos programas de los jugadores, [`left.koto`](examples/penalty-kick/left.koto) y [`right.koto`](examples/penalty-kick/right.koto). Pídele que lea las instrucciones del proyecto y ejecute `koto guide` para consultar [cómo comprobar, enlazar y compilar los programas](AGENTS.md).

Si el proyecto aún no tiene un archivo `AGENTS.md`, puedes guardar ahí la guía.

```sh
koto guide > AGENTS.md
```

Empieza por describir lo que deben ver los jugadores.

> Dos jugadores eligen entre el Sol (`left.koto`) y la Luna (`right.koto`). Abre la puerta solo si coinciden los símbolos. Envía la misma decisión a ambos y devuélvela como resultado del programa de la puerta. Usa `true` si se abre y `false` si sigue cerrada.
>
> Escribe primero `gate.koto` y compruébalo con `koto check -json gate.koto`. Enlázalo con los programas de los jugadores para cada una de las cuatro combinaciones. Compara las dos respuestas y los tres valores de retorno con el resultado previsto por la regla. Corrige cualquier discrepancia en el código fuente de Koto.
>
> Exporta y comprueba los grafos `.kir`. Genera el código de la puerta en Go, un cliente en TypeScript y el otro en WebAssembly. Compila las dos opciones de cada jugador y repite los cuatro casos con el código generado.

Ahora quieres añadir una segunda sala.

> Abre la puerta solo cuando los símbolos sean distintos. Conserva los dos clientes y repite los cuatro casos.

La decisión cambia en una sola línea.

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

Los jugadores siguen enviando su elección y mostrando la respuesta. El agente puede modificar [la puerta](examples/penalty-kick/gate.koto) sin leer el código generado de los clientes. Basta con enlazar la nueva versión con los grafos guardados de los jugadores, comprobar los cuatro resultados y regenerar solo el programa en Go.

Con Node.js 24 instalado y `koto` en `PATH`, ejecuta el [acertijo de las dos salas](examples/penalty-kick/gate.md) desde la raíz del repositorio.

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

Los mismos clientes en TypeScript y WebAssembly interactúan con las dos versiones de la puerta en Go. Busca `first sun sun open` y `second sun sun closed` en la salida. Los tipos de los mensajes siguen siendo los mismos, pero el resultado se invierte en los cuatro casos.

## Generar un servicio en Go y dos clientes

En el acertijo, intercambiar a los jugadores no cambia el resultado. En este juego, cambia quién gana. Ada y Bo reclaman el último objeto y la [mesa](examples/framed/testdata/award/table.koto) da prioridad al asiento norte. La [configuración de la ronda](examples/framed/testdata/award/round.json) sitúa a Ada en el norte y a Bo en el sur, así que Ada gana aunque la petición de Bo llegue antes.

Usa esa configuración para generar [un servicio en Go que puedas importar](realization/ports.md#run-a-role-inside-a-go-service) y [los dos extremos del lado cliente](realization/ports.md#portable-linked-endpoints). El servicio utiliza `urex.Framed` y el anfitrión de cada cliente se encarga del transporte. Ejecuta los comandos en Linux desde la [raíz del repositorio](#desde-el-código-fuente).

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

### Comprobar quién respondió

El cliente de Ada espera una respuesta de la mesa. Mientras espera, `KotoPeer()` devuelve `1`, el número que identifica a la mesa. El anfitrión guarda la posición de la solicitud pendiente e identifica al remitente por la conexión. En la misma terminal, usa Node.js 24 para simular tres respuestas que anuncian la misma ganadora.

```sh
(cd "$out" && node --input-type=module <<'JS'
import { Endpoint } from './north.ts'

const north = new Endpoint()
const table = 1, south = 3
const wonByAda = 1

const send = north.KotoPosition()
north.KotoCommit(table, 0)
const receive = north.KotoPosition()

console.log(north.KotoCommitAt(send, table, wonByAda))
console.log(north.KotoCommitAt(receive, south, wonByAda))
console.log(north.KotoCommitAt(receive, table, wonByAda))
JS
)
```

La primera respuesta corresponde a una instrucción anterior. La segunda procede del asiento sur, el rol `3`. En ambos casos, `KotoCommitAt` devuelve `0` y el cliente sigue esperando. La tercera respuesta viene de la mesa y corresponde a la solicitud pendiente, por lo que la llamada devuelve `1` y el cliente avanza.

### Recuperar una respuesta perdida

La mesa ya ha decidido quién gana cuando se pierde la primera respuesta. El entorno de E/S aún retiene el búfer. Otro trabajador debe entregar la decisión original sin conceder el objeto dos veces.

A partir de las llamadas y entregas registradas, `koto link` puede [planificar las operaciones restantes y calcular cuántos espacios de búfer hacen falta como mínimo](realization/ports.md#plan-a-route-change). Esta ronda requiere dos. El primero conserva la trama original. El segundo sirve para enviar la respuesta a Bo y luego reenviar la de Ada.

El [ejemplo en vivo](examples/framed/README.md#retry-an-award-on-a-new-route) sigue ese orden en un servidor Go con clientes en TypeScript y WebAssembly. Requiere Node.js 24 y la [configuración de E/S para Linux](examples/framed/README.md#run).

```sh
sh examples/framed/award.sh
```

Ambos clientes indican que ha ganado Ada. Si intercambias los asientos, los dos indican que ha ganado Bo. En ambos casos, el responsable original de la E/S devuelve el primer búfer una vez procesada la última notificación de finalización.

Para jugar toda la ronda en Go, ejecuta `sh examples/framed/native.sh`. El script [genera la mesa y los dos jugadores](examples/framed/README.md#generate-the-table-and-both-players) y juega la ronda primero con tramas y después con un flujo de bytes.

## Conectar un extremo del protocolo con su anfitrión

Hasta ahora, el anfitrión se ha encargado de la E/S. Con un extremo portátil, consulta `KotoOffer` para saber qué operación ejecutar a continuación. En Go también puedes asociar cada operación a un método del anfitrión al compilar. El método `Step` generado llama directamente a esos métodos.

Ejecuta los ejemplos desde la [raíz del repositorio](#desde-el-código-fuente). Puedes usar un [anfitrión en memoria](#comprobar-un-programa), reproducir un [intercambio grabado](#comprobar-una-traza-de-ejecución) o ejecutar el [emisor TCP con `urex`](#ejecutar-el-emisor-con-urex).

[Instalar el entorno de ejecución del anfitrión](AGENTS.md#install-the-host-runtime) · [Paquetes de E/S en Go](https://code.hybscloud.com/)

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
GOWORK=off koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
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

La misma distinción importa en una conexión real. Un jugador puede haber leído el veredicto mientras el entorno de ejecución aún utiliza el búfer del emisor. Una vez que el anfitrión acepta la trama, el [emisor](examples/framed/send.koto) puede cerrar la salida y liberar el búfer más tarde.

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

Para que se aprecie la espera, el [anfitrión de prueba](examples/framed/host.go) representa `true` con 8193 bytes de valor `1`. El último byte ocupa un bloque aparte. Así, la [prueba](examples/framed/send_test.go) puede detenerse después de que el destinatario lea el veredicto y antes de que el entorno de ejecución procese la última notificación de finalización.

En Linux 6.18 o posterior con `io_uring` habilitado, compara el emisor generado y el escrito a mano mediante una conexión TCP local. El detector de carreras necesita un compilador de C. [Compilar y verificar el emisor a partir de su grafo](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramedSend$' -v .
```

El destinatario ya ha leído los 8193 bytes y `Receipt.Return` aún devuelve `ErrWouldBlock`. Otro trabajador puede reanudar la ejecución en la dirección 2 si mantiene el acceso al propietario original de la E/S. Cuando el entorno de ejecución libera el búfer, la siguiente llamada a `Step` devuelve el recibo a `urex` y termina con `true`. El destinatario recibe una sola trama. [Emisor de tramas TCP](examples/framed/README.md) · [Prueba de traspaso](examples/framed/send_test.go)

## Ejemplos multijugador

Una partida puede continuar con otra ronda, incorporar jugadores o pasar a otro trabajador. Los siguientes ejemplos muestran cómo comprobar esos cambios. Ejecútalos desde la [raíz del repositorio](#desde-el-código-fuente) con la CLI compilada a partir de esas mismas fuentes. [Guía de herramientas](tooling.md) · [Índice de ejemplos](examples/INDEX.md)

| Tarea | Ejemplos |
| --- | --- |
| Continuar una partida | [Jugar una tanda de penaltis](#jugar-una-tanda-de-penaltis) · [Cambiar el programa del delantero](#cambiar-el-programa-de-un-jugador-durante-la-ronda) |
| Gestionar una sala | [Enlazar a 15 participantes](#conectar-una-sala-multijugador) · [Planificar entradas y salidas](#cuando-entran-y-salen-jugadores) |
| Decidir con información limitada | [Retomar una revisión del marcador](#estado-que-se-conserva-en-cada-traspaso) · [Elegir una salida segura](#elegir-una-salida-con-un-solo-bit) |
| Seguir un mensaje | [Reproducir un turno](#reproducir-un-turno-desde-ambos-lados) · [Recuperar una respuesta perdida](#recuperar-una-respuesta-perdida) · [Enviar por TCP](#ejecutar-el-emisor-con-urex) |

### Jugar una tanda de penaltis

Volvamos al penalti, esta vez para jugar una [tanda completa](realization/roles.md#carry-a-decision-into-the-next-turn). El [portero](examples/penalty-kick/series/keeper.koto) cambia de lado tras un gol y el [delantero](examples/penalty-kick/series/striker.koto) tras una parada. En la sesión `repeat` del portero, `become` conserva la dirección para el siguiente turno.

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

Comprueba el programa del portero y enlaza los tres roles para ver cómo se repite la tanda.

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

El campo `period` del informe de enlace muestra cuatro tiros en los que se alternan goles y paradas. Los tres roles vuelven a su instrucción inicial.

Tras cuatro tiros, el portero vuelve a apuntar a la derecha, pero ya ha encajado dos goles. Una [versión que cuenta los goles módulo cuatro](realization/roles.md#move-to-the-state-reached-by-this-match) necesita distinguir ese momento del inicio de la tanda. Para estas dos versiones, `koto relocate -history` calcula una tabla que el anfitrión puede seguir desde el primer tiro con un solo bit adicional junto a la dirección de la instrucción.

En [Beacon](examples/beacon/README.md), el árbitro envía `Award` al primer jugador que reclama el premio y cumple los requisitos. Recuerda quién ganó hasta que termina la ronda. Si el ganador vuelve a reclamarlo, recibe `Receipt`. Si lo reclama el otro jugador, recibe `Refused`.

### Cambiar el programa de un jugador durante la ronda

También puedes cambiar de programa durante un tiro. El [delantero original](#generar-el-código-del-servidor-y-del-cliente) y el [de entrenamiento](examples/penalty-kick/practice.koto) chutan al mismo lado, pero la versión de entrenamiento siempre devuelve `true`, incluso tras una parada. ¿En qué momento puede tomar el relevo sin alterar el resultado?

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

La [tabla de reanudación](realization/endpoint-ir.md#resume-in-another-layout) es `[null,null,2,3,null,null]`. En las direcciones 2 y 3, el delantero ya sabe que ha marcado. La versión de entrenamiento puede [continuar en la misma dirección](examples/penalty-kick/README.md#change-a-player-during-a-round). Un `null` indica que el programa local por sí solo no basta para justificar el cambio.

En la dirección 1, el delantero aún espera la respuesta. Si el árbitro confirma que ya hay un gol en la cola, `koto link -replace` puede justificar un cambio anticipado. Ejecuta el [ejemplo en WebAssembly](examples/penalty-kick/README.md#switch-with-a-queued-verdict) con Node.js.

```sh
node examples/penalty-kick/queued-verdict.mjs
```

Las tres últimas líneas indican qué versión del delantero terminó cada jugada y qué valor devolvió.

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

Los dos primeros tiros son goles. Solo la primera ejecución aporta el informe que permite el cambio.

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

### Cuando entran y salen jugadores

La sala tiene una lista fija de jugadores. En la [galería](realization/discovery.md), Pip quiere conservar su guía mientras Aya y Bo se marchan y Cy entra. Tanto al principio como al final, Pip tiene garantizado un guía de Grove. Si Cy entra antes de que salgan los demás, a Pip podría tocarle un guía de Lantern durante la transición.

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto incluye la salida de Aya en `handoff.wait_for` y la entrada de Cy en `handoff.hold`. Con este plan, Cy puede entrar en cuanto Aya se vaya. Bo puede salir en cualquier momento. [Reproduce los cambios](realization/discovery.md#did-the-host-follow-the-plan) con `-applied` y consulta `applied.enabled` para saber cuáles puede aplicar el anfitrión a continuación.

### Estado que se conserva en cada traspaso

La información que hay que conservar depende de quién pueda tomar el relevo. En una [revisión del marcador](examples/lobby/README.md#choosing-a-referee-at-handoff), el inspector siempre llama a `inspect`. Si la revisión queda en sus manos, puede olvidar cuántas respuestas ha recibido. Para devolver el caso a cualquiera de los dos árbitros, necesita ese dato. Uno repite `camera, score` y el otro `camera, camera, score`.

Los ciclos coinciden cada seis respuestas. A partir de los [traspasos permitidos](examples/lobby/referee/routes.json), Koto deduce que el inspector debe conservar el número de respuestas módulo seis junto con el valor actual. [Cómo interpretar el resultado](examples/pure.md#keeping-a-review-ready-for-another-move)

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

## Plataformas compatibles

Puedes simular el primer penalti en tu equipo con Go y Lean, sin arrancar un servidor de red. Los ejemplos de clientes web usan Node.js 24 para ejecutar TypeScript y WebAssembly fuera del navegador. Los [ejemplos en Go con conexiones de red](examples/framed/README.md#run) usan `urex` en Linux 6.18 o posterior con `io_uring` habilitado.

## Leer la especificación

La especificación distingue lo que comprueba Koto de lo que debe garantizar el anfitrión. Para los extremos finitos con secuencias y bifurcaciones, Lean comprueba que el código fuente y el grafo ofrecen las mismas operaciones y devuelven los mismos valores ante las mismas respuestas. En los [roles recurrentes](realization/roles.md#checking-a-cycle), la comparación abarca cualquier secuencia finita de sondeos.

El anfitrión planifica la ejecución de los participantes, realiza las operaciones de E/S y lleva la cuenta de los préstamos pendientes. El límite de sondeos depende de los reintentos permitidos. Para garantizar un plazo real también hay que acotar la duración de los sondeos y la espera de cada participante hasta que pueda ejecutarse.

Una versión nueva del programa puede reanudar la ejecución en una instrucción verificada mientras el propietario original se ocupa de las solicitudes de E/S pendientes. Dada una secuencia fija de eventos por cada vía de ejecución, Koto puede deducir hasta dónde debe avanzar cada una antes de que el anfitrión pueda liberar un búfer compartido.

La [guía de validación](validation.md#full-acceptance) explica cómo comprobar la distribución. Los siguientes documentos detallan a qué partes del lenguaje se aplica cada garantía y bajo qué supuestos.

| Tema | Documentación |
| --- | --- |
| Lenguaje | [Descripción del lenguaje](KOTO.md) · [Núcleo](kernel.md) · [Notación](notation.md) · [Pruebas e hipótesis](correspondence.md) |
| Ejecución | [Relevo y custodia de la E/S](realization/execution.md#worker-retries-at-a-surviving-custodian) · [Orden de liberación](realization/retirement.md) · [Comprobación de recibos](realization/causality.md) |
| Generación de código | [Formatos de destino](realization/endpoint-ir.md) · [Una función auxiliar que llama directamente al anfitrión](examples/pure.md#native-calls) |
| Comprobaciones y límites | [Validación](validation.md) · [Límites de sondeo](realization/progress.md) · [Arquitectura](architecture.md) · [Obligaciones de prueba](metatheory/properties.md) · [Índice del repositorio](INDEX.md) |

## Licencia

[Licencia MIT](LICENSE). © 2026 Robin He y [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
