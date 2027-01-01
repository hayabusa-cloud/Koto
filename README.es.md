# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Pruebas de rendimiento](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Informes de cobertura de Go](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![Referencia de comandos](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | **Español** | [日本語](README.ja.md) | [Français](README.fr.md)

Compila protocolos multijugador para Go, C#, C++17, TypeScript y WebAssembly.

## Descripción general

Koto es una representación intermedia tipada (IR) y un compilador para componer protocolos multijugador sobre sistemas de E/S que notifican la finalización de cada operación.

Empieza por un participante. Su programa, llamado *extremo del protocolo*, especifica qué mensajes envía y recibe, en qué orden y qué recursos tiene a su cargo. Puedes comprobar cada extremo por separado y luego enlazarlos para simular una ronda sin tener que configurar un servidor.

Piensa en un [penalti](#un-penalti-entre-dos-jugadores). Si el árbitro omite una respuesta, `koto check` puede detectarlo antes de que escribas los programas de los jugadores. El árbitro aún podría anunciar «gol» al delantero y «parada» al portero. Ambas respuestas son booleanos válidos. Con `koto link` puedes seguir el tiro, la estirada y las dos respuestas, y [comparar cada veredicto con la regla del juego](#comparar-los-veredictos).

Cuando la ronda se desarrolle como esperabas, Koto puede [generar el código del servidor y de los clientes](#generar-el-código-del-servidor-y-del-cliente) a partir de esos mismos extremos. El código generado decide qué enviar y cuándo esperar. Tu aplicación se encarga de la E/S. En el [ejemplo en red](#generar-un-servicio-en-go-y-dos-clientes), dos clientes, uno en TypeScript y otro en WebAssembly, compiten por el último objeto a través de un servicio en Go que usa `urex`, el entorno de ejecución de E/S de [code.hybscloud.com](https://code.hybscloud.com/).

[Instalar Koto](#instalación) · [Jugar una ronda](#un-penalti-entre-dos-jugadores) · [Trabajar con un agente](#trabajar-con-un-agente-de-programación) · [Conectar un anfitrión](#conectar-un-extremo-del-protocolo-con-su-anfitrión) · [Más ejemplos](#ejemplos-multijugador) · [Especificación](#leer-la-especificación) · [Plataformas](#plataformas-compatibles)

## Instalación

Instala Go 1.27 o posterior y [elan](https://lean-lang.org/install/), el gestor de versiones de Lean. Añade a `PATH` el directorio de ejecutables de Go (`GOBIN` o, por defecto, `$(go env GOPATH)/bin`).

Elige uno de los dos métodos de instalación. Koto usa Lean para comprobar el certificado de cada programa. La primera compilación puede tardar varios minutos. Para reutilizar la biblioteca de pruebas en las siguientes ejecuciones, define esta variable en la terminal.

```sh
export LAKE_ARTIFACT_CACHE=true
```

### Solo la herramienta de línea de comandos

Para probar el penalti sin clonar el repositorio, instala la herramienta de línea de comandos en un directorio vacío. Si vas a seguir el tutorial completo, [compila Koto desde el código fuente](#desde-el-código-fuente). Así usarás la misma versión que los ejemplos.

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

Prueba la [jugada de ejemplo](examples/penalty-kick/round.json) antes de escribir código. El delantero tira a la izquierda y el portero se lanza a la derecha. Las dos últimas entradas de `messages` contienen `true`, que indica gol.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

## Un penalti entre dos jugadores

El delantero tira a la izquierda y el portero se lanza al mismo lado. Ambos deberían ver «parada». Si el portero se lanza a la derecha, ambos deberían ver «gol».

### Comprobar un participante

Cada jugador envía una dirección (`true` para la izquierda y `false` para la derecha). El árbitro responde con un veredicto (`true` para gol y `false` para parada). Guarda el [programa del árbitro](examples/penalty-kick/referee.koto) como `referee.koto` en un directorio nuevo.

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

La primera línea declara el *tipo de sesión* del árbitro. Se lee de izquierda a derecha. Cada `?Bool` indica que debe recibir un booleano y cada `!Bool`, que debe enviarlo. Al llegar a `end`, puede cerrar la sesión.

El delantero marca si las direcciones son distintas. El árbitro calcula `goal` una sola vez con `shotLeft != diveLeft`, envía el resultado a ambos jugadores y lo devuelve al terminar.

Comprueba el árbitro antes de escribir los programas de los jugadores. Usa `-json` para obtener un [informe estructurado](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json referee.koto
```

Busca `Bool` en `result_type` y `false` en `residual.HasSession`. El árbitro cierra la sesión y devuelve un booleano.

Ahora omite la primera respuesta sin modificar el archivo. El `-` final indica a Koto que lea el programa modificado de la entrada estándar.

```sh
sed '5d' referee.koto | koto check -
```

Koto indica `close requires the end session` porque al árbitro le queda una respuesta por enviar.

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

El tipo de sesión del árbitro indica que debe recibir dos booleanos. ¿Cuál de ellos representa el tiro? Esta configuración asigna un programa a cada rol e indica a Koto de quién es el primer mensaje. Guárdala en `round.json`, junto a los tres programas.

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

¿Qué pasa si el árbitro envía las dos respuestas pero se equivoca en una? Repite la parada con una copia del árbitro que siempre anuncia «gol» al delantero.

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]koto/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

Ambos comandos se ejecutan correctamente. `koto check` confirma que el árbitro envía dos booleanos en el orden previsto. `koto link` muestra que cada jugador recibe uno. Para comprobar si se cumple la regla del juego, examina los valores que aparecen en el informe.

Las dos primeras entradas de `messages` indican hacia dónde tira el delantero y hacia dónde se lanza el portero. Si las direcciones coinciden, ambas respuestas deben ser `false`. En caso contrario, deben ser `true`. En las dos últimas entradas, comprueba el `value.Bool` de cada `recipient`. El valor que devuelve el árbitro figura en `participants`.

| Alineación | Tiro / estirada | Resultado esperado | Recibe el delantero | Recibe el portero | Devuelve el árbitro |
| --- | --- | --- | --- | --- | --- |
| `round.json` | Izquierda / derecha | Gol (`true`) | `true` | `true` | `true` |
| `save.json` | Izquierda / izquierda | Parada (`false`) | `false` | `false` | `false` |
| `split.json` | Izquierda / izquierda | Parada (`false`) | `true` | `false` | `false` |

En `split.json`, el árbitro devuelve el resultado correcto pero envía al delantero la respuesta equivocada. Basta con comparar las respuestas para ver que difieren. Si además contrastas cada una con el tiro y la estirada, también detectarás el error si el árbitro anuncia «gol» a **ambos** jugadores tras una parada.

Para cada una de las cuatro combinaciones de tiro y estirada, la [prueba de la regla del juego](examples/penalty-kick/round_test.go) compara las dos respuestas y los tres valores de retorno con `shotLeft != diveLeft`. Para probar los programas incluidos en el repositorio, ejecuta `GOWORK=off go test -v ./examples/penalty-kick` desde la raíz.

## Generar el código del servidor y del cliente

Ahora compila los tres programas de `round.json` para distintas plataformas. Usa Go para el árbitro en el servidor, TypeScript para el delantero y WebAssembly para el portero. La extensión del archivo de salida determina el destino.

```sh
koto compile -o referee.go referee.koto
koto compile -o striker.ts left.koto
koto compile -o keeper.wasm right.koto

koto check -target referee.go referee.koto
koto check -target striker.ts left.koto
koto check -target keeper.wasm right.koto
go build referee.go
```

Para cada extremo, `koto check -target` verifica el archivo generado y su prueba con respecto al código fuente de Koto. La aplicación que ejecuta el extremo es su *anfitrión*. El anfitrión elige la conexión, se encarga de la E/S e indica al extremo cuándo puede avanzar.

| Destino | Uso del código generado |
| --- | --- |
| Servidor en Go | `referee.go` define el paquete `endpoint`. `go build` comprueba que compile. El servidor aporta el bucle de E/S. |
| Navegador | Importa el JavaScript compilado a partir de `striker.ts` o carga `keeper.wasm` directamente. Pasa a cada jugador la respuesta del árbitro y muestra el veredicto que devuelve su programa. |
| [Cliente nativo](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | Usa la extensión `.cs` para generar código C# o `.hpp` para una cabecera C++17. |

### Exportar un extremo portátil

Para generar código basta con el archivo `.koto`. Si dos clientes necesitan las mismas direcciones de instrucción, exporta el extremo una sola vez con `koto ir`. El archivo `.kir` contiene el código fuente y el grafo de instrucciones. Guarda `striker.kir` junto con su certificado, `striker.kir.proof.lean`.

```sh
koto ir -o striker.kir left.koto
koto ir -check -o striker.kir left.koto
```

`koto ir -check` verifica el grafo y su certificado con respecto al texto exacto del programa. Un mismo programa admite [varias disposiciones de instrucciones](realization/endpoint-ir.md#check-an-installed-layout). Para usar la misma en TypeScript y WebAssembly, compila ambas versiones del delantero a partir de `striker.kir`.

```sh
koto compile -o replay.ts striker.kir
koto compile -o striker.wasm striker.kir
koto check -target replay.ts striker.kir
koto check -target striker.wasm striker.kir
cmp striker.ts replay.ts
```

Aquí `cmp` no imprime nada. Los dos archivos TypeScript son idénticos byte a byte. Sus [certificados](realization/endpoint-ir.md#project-to-a-host-driven-target) identifican entradas distintas, `left.koto` para `striker.ts` y `striker.kir` para `replay.ts`.

## Trabajar con un agente de programación

Los mismos programas de los jugadores sirven para otro juego. Cada uno envía un booleano y espera otro como respuesta. Esta vez, cada jugador elige el Sol o la Luna y una puerta se abre si los símbolos coinciden.

Encarga al agente [una sola decisión](intake.md#give-a-coding-agent-one-decision) y dale los dos programas de los jugadores, [`left.koto`](examples/penalty-kick/left.koto) y [`right.koto`](examples/penalty-kick/right.koto). Pídele que lea las instrucciones del proyecto y ejecute `koto guide` para consultar la [guía de Koto](AGENTS.md).

Si el proyecto aún no tiene un archivo `AGENTS.md`, puedes guardar ahí la guía.

```sh
koto guide > AGENTS.md
```

Describe la regla y cómo comprobarla.

> Cada jugador elige el Sol (`left.koto`, `true`) o la Luna (`right.koto`, `false`). Abre la puerta si los símbolos coinciden y déjala cerrada si son distintos. Envía la misma decisión a ambos jugadores y devuélvela como resultado del programa de la puerta. Usa `true` si se abre.
>
> Escribe primero `gate.koto`. Ejecuta `koto check -json gate.koto` y usa `koto link` para probar las cuatro combinaciones de símbolos. Compara ambas respuestas y los tres valores de retorno con el resultado previsto por la regla. Corrige cualquier discrepancia en el código fuente de Koto.
>
> Exporta los grafos `.kir` con `koto ir` y verifícalos con `koto ir -check`. Usa `koto compile` para generar el programa de la puerta en Go, un cliente en TypeScript y otro en WebAssembly. Compila las dos opciones para cada cliente y repite los cuatro casos con el código generado.

Ahora quieres añadir una segunda sala.

> En la segunda sala, abre la puerta si los símbolos son distintos y déjala cerrada si coinciden. Reutiliza los dos clientes y repite los cuatro casos.

Solo [el programa de la puerta](examples/penalty-kick/gate.koto) conoce las dos elecciones. Basta con cambiar una línea.

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

Cada jugador sigue enviando una elección y recibiendo una decisión. El agente puede enlazar la puerta modificada con los grafos guardados de los jugadores, comprobar los cuatro casos y regenerar solo el código de la puerta en Go. Si falla un caso, dale las dos elecciones, el resultado esperado y los mensajes de esa ejecución. Puedes omitir el código generado de los clientes.

Con Node.js 24 instalado y `koto` en `PATH`, ejecuta el [acertijo de las dos salas](examples/penalty-kick/gate.md) desde la raíz del repositorio.

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

Busca `first sun sun open` y `second sun sun closed`. Los cuatro resultados se invierten. Solo cambia la puerta en Go. Las dos salas usan los mismos clientes de TypeScript y WebAssembly.

## Conectar un extremo del protocolo con su anfitrión

El anfitrión conecta a los participantes. En el penalti, selecciona al interlocutor en cada envío y recepción. Para un protocolo enlazado, Koto puede generar extremos que comprueben el remitente y el número de intercambio. En Go, el código generado también puede llamar directamente a tus métodos de E/S.

| Punto de partida | Comando | Código generado |
| --- | --- | --- |
| Un extremo del protocolo | `koto compile` | Un programa que el anfitrión ejecuta paso a paso |
| Un anfitrión en Go con métodos de E/S | `koto compile -binding host.json -host .` | Un [método `Step`](#de-un-mensaje-a-un-método-de-go) que llama directamente a esos métodos |
| Un rol `protocol` enlazado | `koto link -protocol -role` | Un [extremo que puede comprobar tanto el remitente como el intercambio](#generar-un-servicio-en-go-y-dos-clientes) |
| Un rol enlazado que usa `urex` | Añade `-transport framed` o `-transport stream` | Un ejecutable en Go por defecto o un paquete importable si añades `-package` |

### Esperar el veredicto

Volvamos a las dos versiones del delantero generadas a partir de `striker.kir`. Para este grafo, los cinco destinos ofrecen [las mismas dos funciones](realization/endpoint-ir.md#project-to-a-host-driven-target). El anfitrión empieza en la dirección 0 y llama a `KotoOffer(pc)` para consultar la siguiente acción o el valor de retorno. Tras cada intento de E/S, `KotoNext(pc, committed, received)` devuelve la dirección siguiente.

En la dirección 1 de `striker.kir`, la instrucción `["branch",2,4]` espera el veredicto. Un `0` en `received` es ambiguo. ¿Ha parado el balón el portero o sigue esperando el delantero? Consulta primero `committed`.

| Recepción | Llamada | Dirección siguiente | Paso siguiente |
| --- | --- | ---: | --- |
| Pendiente | `KotoNext(1, 0, 0)` | 1 | Esperar el veredicto |
| Gol | `KotoNext(1, 1, 1)` | 2 | Cerrar la sesión y devolver `true` |
| Parada | `KotoNext(1, 1, 0)` | 4 | Cerrar la sesión y devolver `false` |

Vuelve al directorio donde generaste `replay.ts` y `striker.wasm` y prueba las tres llamadas con Node.js 24. Ambas versiones imprimen `1 2 4`.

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

El delantero solo necesita saber si la recepción se ha completado y qué valor llegó. El anfitrión elige la conexión y lleva la cuenta de los bytes transferidos.

### Asociar las operaciones a métodos de Go

En un anfitrión en Go, cada operación se asocia a un método. Koto genera un método `Step` que los invoca en el orden indicado por el extremo.

En el informe de `koto check -json` del árbitro, `required_bindings` enumera las tres operaciones que debe ofrecer el anfitrión (`recv.bool`, `send.bool` y `close`). Si usas Go, encontrarás las firmas de los métodos en `go_signatures`.

En la [sala multijugador](examples/lobby/README.md#bounded-session-transport), por ejemplo, puedes sustituir TCP por colas de capacidad limitada. Cambia la forma en que el anfitrión espera cada voto. Los mismos programas generados siguen decidiendo si puede empezar la partida.

Ejecuta los ejemplos desde la [raíz del repositorio](#desde-el-código-fuente). Puedes usar un [anfitrión en memoria](#comprobar-un-programa), reproducir un [intercambio grabado](#comprobar-una-traza-de-ejecución) o ejecutar el [emisor TCP con `urex`](#ejecutar-el-emisor-con-urex).

Para seguir una decisión desde la regla del juego hasta el socket, prueba la [puerta de la mazmorra](#guardar-una-llave-para-la-próxima-visita). La puerta recuerda si el jugador podía entrar al llegar, aunque se cierre antes de que salga la respuesta.

[Instalar el entorno de ejecución del anfitrión](AGENTS.md#install-the-host-runtime) · [Recorrido de un voto en el entorno de ejecución de Go](rules/runtime/packages.md#follow-one-ballot) · [Paquetes de E/S en Go](https://code.hybscloud.com/)

#### Comprobar un programa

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

Aquí `?Unit` indica la recepción de un acuse de recibo sin datos. Tras `close`, el extremo sigue siendo propietario de `payload`. La operación siguiente libera ese búfer.

Antes de elegir un anfitrión, comprueba qué obligaciones quedan cuando el extremo devuelve el resultado.

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions
at return: no resources, session none
```

En una copia del archivo, elimina `close;` y `release payload;`. Koto mostrará `at return: buffer payload, session end`. Quien hizo la llamada conserva el búfer y la sesión. En el estado `end` ya se han intercambiado todos los mensajes, pero la sesión sigue abierta. Tras `close`, Koto muestra `session none`.

Para ver qué comprueba la declaración de sesión, haz una copia del archivo y cambia `send true;` por `send ();`. Ejecuta `koto check` sobre la copia. El diagnóstico señala la línea modificada con el mensaje `expected send Bool`. El valor `()` tiene tipo `Unit`.

#### Compilar y ejecutar el programa

El [archivo de enlace](examples/compiler/host.json) asocia cada operación a un método del [anfitrión en memoria escrito en Go](examples/compiler/exchange/host.go). Estos comandos vuelven a generar el archivo Go del ejemplo, el certificado de Lean y el registro JSON de las entradas de la verificación. A continuación, verifican el código generado con el código fuente y el anfitrión, y ejecutan el intercambio.

```sh
GOWORK=off koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off koto check -binding examples/compiler/host.json -host examples/compiler/exchange \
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

El [informe](realization/execution.md#acceptance-and-output) indica por separado si el programa ya ha devuelto su resultado (`execution.source_done`) y si han terminado todas las solicitudes de E/S admitidas (`execution.requests_drained`). Aquí ambos campos valen `true`. En el [ejemplo de cancelación](examples/execution/README.md#replay-the-cancellation), el programa puede devolver su resultado mientras la solicitud de cancelación sigue pendiente.

En una copia de la traza, cambia `"more": false` por `"more": true` en la última notificación y vuelve a reproducirla. Koto rechaza `release payload` porque la solicitud 7 todavía usa el búfer. [Formato de la traza y comprobación de préstamos](realization/execution.md)

¿Qué puedes cambiar mientras la solicitud aún usa el búfer? [Pausa la reproducción justo después de `close`](examples/branching/README.md#inspect-the-remaining-source) y usa `koto trace -edit` para comparar tres formas de terminar el programa. Solo una libera el búfer y devuelve el valor recibido.

### De un mensaje a un método de Go

Un jugador puede leer el veredicto mientras el entorno de E/S aún utiliza el búfer del emisor. Por eso el [emisor](examples/framed/send.koto) cierra la salida y libera el búfer en dos pasos distintos.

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

`Framed.TrySend` devuelve un recibo al aceptar la trama. Cerrar la salida impide nuevos envíos. El anfitrión conserva el recibo hasta que el entorno de ejecución deja de usar el búfer.

Cuando una goroutine recibe `iox.ErrWouldBlock`, la [dirección guardada indica qué debe reintentar](examples/framed/README.md#what-to-retry). Al reanudar la ejecución en la dirección 2, intenta devolver el búfer sin volver a enviar el veredicto.

| Dirección | Motivo de la espera | Operación que se reintenta |
| ---: | --- | --- |
| 0 | La trama anterior todavía ocupa el único espacio disponible para registrar una trama. | Enviar el veredicto cuando el anfitrión devuelva el recibo anterior. |
| 2 | Se ha aceptado la trama con el veredicto y su búfer sigue en uso. | Devolver el recibo de esta trama. |

En `["release",0,3]`, `0` identifica el recurso `payload` y `3` es la dirección a la que se avanza al liberarlo. La misma llamada a `Step` que libera el búfer devuelve `true` con `done` activado.

#### Ejecutar el emisor con urex

Para que se aprecie la espera, el [anfitrión de prueba](examples/framed/host.go) representa `true` con 8193 bytes de valor `1`. El último byte ocupa un bloque aparte. Así, la [prueba](examples/framed/send_test.go) puede detenerse después de que el destinatario lea el veredicto y antes de que el entorno de ejecución procese la última notificación de finalización.

En Linux 6.18 o posterior con `io_uring` habilitado, compara el emisor generado y el escrito a mano mediante una conexión TCP local. El detector de carreras necesita un compilador de C. [Compilar y verificar el emisor a partir de su grafo](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramed(ReceiptReuse|Send)$' -v .
```

En `TestFramedReceiptReuse`, el anfitrión devuelve el recibo anterior y el emisor vuelve a intentar el envío en la dirección 0. La nueva trama ocupa el mismo espacio. Una copia del recibo anterior ya no puede liberarlo.

En `TestFramedSend`, el destinatario ya ha leído los 8193 bytes y `Receipt.Return` aún devuelve `ErrWouldBlock`. Otro trabajador retoma la ejecución en la dirección 2 con acceso al propietario original de la E/S. Tras la última notificación de finalización, `Step` devuelve el recibo. El destinatario recibe el veredicto una sola vez y la prueba muestra `records=0, receipts=0`.

[Emisor de tramas TCP](examples/framed/README.md) · [Prueba de traspaso](examples/framed/send_test.go)

### Guardar una llave para la próxima visita

¿Qué ocurre si la partida cambia mientras la respuesta espera a que quede espacio para una trama? Imagina una mazmorra donde cada jugador puede llevar una sola llave. Los miembros del grupo pueden gastarla para entrar durante el horario de acceso. Quien llegue demasiado pronto conserva la llave.

La sala comprueba el permiso de entrada en el momento de la visita. El [programa de la puerta](examples/framed/gate/gate.koto) recuerda si el jugador tiene una llave.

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

`serve` recibe un mensaje `Visit`, envía el valor de `open` y conserva el de `keep` para el siguiente turno. Koto comprueba las dos [leyes](realization/roles.md#check-a-service) para las ocho combinaciones posibles del estado de la llave y los dos campos de la visita. El primer `reduce` da `Turn(false, true)`. El jugador encuentra una llave y la conserva al denegársele la entrada.

El segundo `reduce` da `fn holding(v: Visit): Turn = Turn(v.mayEnter, !v.mayEnter);`. Cuando el jugador ya tiene una llave, la decisión solo depende del permiso de entrada. El participante sigue recibiendo los dos campos de `Visit`.

La [sala](examples/framed/gate/room.go) usa `tempo` para saber si el jugador pertenece al grupo y si está abierto el acceso. Cuando llega el jugador, `NewVisit` en el [bloque de Go](compiler.md#embedding-go) consulta ambas condiciones una sola vez y guarda el resultado en `mayEnter`. La sala envía un único mensaje `Visit` a través de `sess`. `ReceiveBool` devuelve primero `foundKey` y reserva `mayEnter` para la segunda lectura.

`koto compile` reúne las declaraciones de Go y el [método generado](examples/framed/gate/gate_koto.go) en un archivo. El método llama a [`SendBool`](examples/framed/gate/host.go) para responder. El anfitrión usa `takt` para enviar a `urex` la operación suspendida en `kont`. Si el espacio está ocupado, `iox.ErrWouldBlock` deja pendiente la respuesta. Cada reintento conserva la decisión original, aunque ya haya terminado el periodo de acceso.

Al recibir `foundKey`, la puerta vincula el bit a una variable y comprueba su valor antes de solicitar `mayEnter`. El primer comando verifica que en cada visita bastan [dos reducciones internas consecutivas](realization/roles.md#bound-internal-work), por mucho que tarde la E/S.

El segundo comando ejecuta la [prueba de bucle local](examples/framed/README.md#run) en Linux 6.18 o posterior con `io_uring` habilitado y un compilador de C para el detector de carreras de datos.

```sh
koto check -max-silent 2 examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestGate$' -v .
```

La [prueba](examples/framed/gate_test.go) conserva el primer recibo hasta que termina el periodo de acceso durante la segunda visita. El jugador ve la puerta **cerrada, abierta y cerrada**. En la segunda visita gastó la llave que había guardado. Cuando se permite entrar de nuevo, necesita otra. [Compilar el programa de la puerta y comprobar la regla](examples/framed/README.md#carry-a-key-between-visits)

## Generar un servicio en Go y dos clientes

Ahora los dos jugadores se comunican con un servicio en Go. Ada y Bo reclaman el último objeto. La [mesa](examples/framed/testdata/award/table.koto) da prioridad al asiento norte. Con [Ada en el norte y Bo en el sur](examples/framed/testdata/award/round.json), gana Ada aunque la petición de Bo llegue antes.

Usa esa configuración para generar [un servicio en Go que puedas importar](realization/ports.md#run-a-role-inside-a-go-service) y [los dos extremos del lado cliente](realization/ports.md#portable-linked-endpoints). El servicio utiliza `urex.Framed` y el anfitrión de cada cliente se encarga del transporte.

En Linux, ejecuta estos comandos desde la [raíz del repositorio](#desde-el-código-fuente). El módulo temporal de Go usa [las mismas dependencias que el ejemplo de envío de tramas](validation.md#check-the-go-modules). `GOWORK=off` evita que un espacio de trabajo en un directorio superior cambie las versiones elegidas.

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

La mesa envía el mismo resultado a ambos jugadores, «Ganó Ada». ¿Cómo distingue el cliente de Ada la respuesta que le corresponde?

El [informe de enlace](realization/ports.md#bind-a-custom-transport) asigna un número de intercambio a cada mensaje. La mesa envía la respuesta para Ada en la instrucción `3` y su cliente la recibe en la instrucción `1`. Ambas corresponden al intercambio `2`. La respuesta para Bo corresponde al intercambio `3`.

En la misma terminal, simula tres entregas con Node.js 24. En el informe, ambas respuestas tienen un `rank` de `1`, el código de `Won(Ada)`. Solo cambian el remitente o el número de intercambio.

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

La salida es `0 0 1`. Primero llega una respuesta de la mesa destinada a Bo. Después llega desde el asiento sur una respuesta con el número de intercambio de Ada. En ambos casos, el cliente de Ada sigue esperando. Solo avanza cuando la respuesta viene de la mesa y corresponde a su intercambio.

En una partida real, el anfitrión lee el resultado del mensaje, identifica al remitente por la conexión y obtiene el número de intercambio del mensaje o de la solicitud original. En el [ejemplo de los dos jugadores](examples/framed/testdata/award/seats.mjs), cada uno dispone de una conexión para enviar una petición y recibir una respuesta. Ejecuta `node examples/ports/channels.mjs` para ver cómo enviar el número de intercambio junto con el resultado.

### Recuperar una respuesta perdida

La mesa ya ha decidido quién gana cuando se pierde la primera respuesta. El entorno de E/S aún retiene el búfer. Otro trabajador debe entregar la decisión original sin conceder el objeto dos veces.

El anfitrión comunica las llamadas y entregas registradas hasta ese momento. Con esos datos, `koto link` [planifica las operaciones pendientes](realization/ports.md#plan-a-route-change). Si el entorno de ejecución conserva la trama original hasta que ambos jugadores reciben sus respuestas, el anfitrión necesita [al menos dos espacios de búfer](examples/framed/README.md#check-the-cost-of-the-retry). Uno contiene la trama original. El otro sirve para enviar la respuesta a Bo y luego reenviar la de Ada.

El [ejemplo en vivo](examples/framed/README.md#retry-an-award-on-a-new-route) sigue ese orden en un servidor Go con clientes en TypeScript y WebAssembly. Requiere Node.js 24 y la [configuración de E/S para Linux](examples/framed/README.md#run).

```sh
sh examples/framed/award.sh
```

Ambos clientes indican que ha ganado Ada. Si intercambias los asientos, los dos indican que ha ganado Bo. En ambos casos, el responsable original de la E/S devuelve el primer búfer una vez procesada la última notificación de finalización.

Para jugar toda la ronda en Go, ejecuta `sh examples/framed/native.sh`. El script [genera la mesa y los dos jugadores](examples/framed/README.md#generate-the-table-and-both-players) y juega la ronda primero con tramas y después con un flujo de bytes.

En la [partida de 64 jugadores](examples/framed/README.md#change-routes-with-an-award-in-flight), el anfitrión necesita cambiar las rutas cuando ocho jugadores ya saben que Ada ha ganado. Las dos propuestas mantienen a Ada como ganadora, pero solo una respeta los intercambios que ya se han producido. Koto comprueba hasta dónde ha llegado cada intermediario para determinar qué propuesta es válida y qué mensajes quedan por enviar.

## Ejemplos multijugador

Una partida puede continuar con otra ronda, incorporar jugadores o pasar a otro trabajador. Los siguientes ejemplos muestran cómo comprobar esos cambios. Ejecútalos desde la [raíz del repositorio](#desde-el-código-fuente) con la CLI compilada a partir de esas mismas fuentes. [Guía de herramientas](tooling.md) · [Índice de ejemplos](examples/INDEX.md)

| Tarea | Ejemplos |
| --- | --- |
| Continuar una partida | [Jugar una tanda de penaltis](#jugar-una-tanda-de-penaltis) · [Cambiar el programa del delantero](#cambiar-el-programa-de-un-jugador-durante-la-ronda) |
| Cambiar una regla durante la partida | [Elegir otro criterio de desempate](realization/roles.md#change-a-rule-during-a-request) · [Respetar el resultado mientras se envían ambas respuestas](examples/framed/README.md#change-a-tie-breaker-during-play) |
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

Detén la tanda justo después del primer gol. El portero ya ha enviado la dirección de su próxima estirada. ¿La ha recibido el árbitro? Reproduce [los registros de los tres participantes](examples/penalty-kick/README.md#which-messages-are-still-in-flight) con una cola para cada par de emisor y destinatario.

```sh
koto link -repeat -fifo -calls "$series/cut.json" "$series/series.json"
```

En `in_flight` aparece la dirección elegida por el portero (`true`, a la izquierda). Basta un bit por cola para reproducir estos registros. Repite el comando sin `-fifo` para exigir que cada envío y su recepción sean simultáneos. Koto identifica el envío pendiente como `role "keeper" action 3 (send to "referee")`.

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

Ocho jugadores solo pueden empezar la partida si todos están listos. Seis mesas combinan los votos por parejas y el árbitro comunica la decisión a todas las ramas del árbol. La [descripción de la sala](examples/lobby/inferred.json) indica de quién recibe los votos cada mesa y de qué mesas los recibe el [árbitro](examples/lobby/referee/role.koto). Koto deduce los demás interlocutores.

Usa `koto link` para predecir el resultado de la votación. El anfitrión en Go compara cada mensaje y valor de retorno con la predicción (`-expect`) y registra las llamadas que realiza (`-record-calls`).

```sh
room=$(mktemp -d)
koto link examples/lobby/inferred.json > "$room/expected.json"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json \
  -expect "$room/expected.json" -record-calls "$room/calls.json" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

`player7` vota `false`, así que los 15 participantes devuelven `false`. Cada mesa transfiere su programa en ejecución a otra gorutina del mismo proceso. Para comprobar qué ocurrió durante los traspasos, coteja las llamadas registradas con la misma descripción de la sala.

```sh
koto link -calls "$room/calls.json" examples/lobby/inferred.json
```

Lean comprueba quién intercambió cada voto, si cada envío coincidió en el tiempo con la recepción correspondiente y si cada participante cerró su sesión y liberó el búfer de la papeleta. El informe `koto/checked-calls/1` identifica el registro mediante el resumen `calls_sha256`. [Comprobar un segundo registro con el mismo certificado](examples/lobby/README.md#checking-a-recorded-room)

Sustituye `inferred.json` por [unanimous.json](examples/lobby/unanimous.json) en los tres comandos. El resultado cambia a `all_ready=true`. Se siguen intercambiando 28 mensajes y se realizan seis traspasos.

Los mismos participantes pueden intercambiar votos mediante [colas de capacidad limitada](examples/lobby/README.md#bounded-session-transport). Si una cola se llena, la gorutina conserva el envío pendiente y lo reanuda cuando queda espacio. El [anfitrión en Go](examples/lobby/wire/port.go) usa `tempo` para seguir el progreso de la sesión y saber quién tiene la papeleta. Una condición definida con `cove` permite liberar el búfer solo si la sesión se ha cerrado y el búfer sigue a cargo del anfitrión.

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
koto link -timeout 30m -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

Según `execution.roles`, el jugador realiza siete sondeos y la pista, seis. Cada operación admite dos reintentos. En el [registro de llamadas](examples/ports/calls.json), el jugador intenta entregar el búfer. La operación queda pendiente y otro trabajador toma el relevo. En ambos intentos figura `"exchange":1`. Si el anfitrión registra un número de intercambio, Koto [lo contrasta con el plan](realization/ports.md#record-and-replay-calls).

[Reproduce solo los seis primeros eventos del jugador y los dos primeros de la pista](realization/ports.md#which-call-can-commit-next). La pista ya conoce la jugada. El jugador aún debe esperar a que termine la solicitud 7 para entregar el búfer.

Otro trabajador puede tomar el relevo mientras hay solicitudes pendientes. En el [ejemplo del marcador](realization/ports.md#derive-a-handoff-table), `koto trace -updates` genera una tabla para el emisor e identifica las actualizaciones que necesita el nuevo trabajador. El anfitrión elige el [transporte](realization/network.md). Las mismas tablas sirven para una tubería, una cola de sesión de capacidad limitada y una conexión TCP.

Una respuesta enviada antes del traspaso puede llegar después. En el [ejemplo de dos jugadores](examples/ports/handoff.md#follow-replies-after-the-cut), `live.json` indica a qué mensajes puede corresponder cada confirmación de entrega. Ejecuta `koto handoff -monitor monitor.go live.json` para generar un monitor en Go que determina qué respuestas anteriores aún pueden llegar.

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

## Plataformas compatibles

Puedes simular el primer penalti en tu equipo con Go y Lean, sin arrancar un servidor de red. Los ejemplos de clientes web usan Node.js 24 para ejecutar TypeScript y WebAssembly fuera del navegador. Los [ejemplos en Go con conexiones de red](examples/framed/README.md#run) usan `urex` en Linux 6.18 o posterior con `io_uring` habilitado.

## Licencia

[Licencia MIT](LICENSE). © 2026 Robin He y [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
