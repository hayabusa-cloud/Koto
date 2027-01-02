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

Un [penalti](#un-penalti-entre-dos-jugadores) requiere cuatro mensajes. El delantero comunica al árbitro hacia dónde tira, el portero le dice hacia dónde se lanza y el árbitro responde a cada uno. Si falta una respuesta, un jugador se queda esperando. Si las respuestas se contradicen, uno puede ver un gol y el otro una parada en la misma jugada.

En Koto escribes un programa por participante. Cada programa, llamado *extremo* del protocolo, describe los mensajes que intercambia, su orden y los recursos que posee. A `koto check` le basta el programa del árbitro para detectar la respuesta que falta.

La contradicción es más difícil de detectar. Ambas respuestas tienen el tipo correcto, `Bool`. Enlaza los tres programas con `koto link` para ver los cuatro mensajes y [contrastar cada veredicto con el tiro y la estirada](#comparar-los-veredictos) antes de arrancar un servidor.

Los mismos programas sirven para [generar el código del servidor y de los clientes](#generar-el-código-del-servidor-y-del-cliente). El código generado decide el siguiente paso. La aplicación realiza la E/S y comunica cuándo termina cada operación. En el [ejemplo en red](#generar-un-servicio-en-go-y-dos-clientes), un servicio en Go se comunica con clientes en TypeScript y WebAssembly mediante `urex`, el entorno de ejecución de E/S de [code.hybscloud.com](https://code.hybscloud.com/).

[Instalación](#instalación) · [Probar un penalti](#un-penalti-entre-dos-jugadores) · [Trabajar con un agente](#trabajar-con-un-agente-de-programación) · [Conectar un anfitrión](#conectar-un-extremo-del-protocolo-con-su-anfitrión) · [Más ejemplos](#ejemplos-multijugador) · [Especificación](#leer-la-especificación)

## Instalación

Instala Go 1.27 o posterior y [elan](https://lean-lang.org/install/), el gestor de versiones de Lean. Añade a `PATH` el directorio de ejecutables de Go (`GOBIN` o, por defecto, `$(go env GOPATH)/bin`).

Koto usa Lean para verificar los certificados de los programas. La primera verificación puede tardar varios minutos mientras Lean compila la biblioteca de pruebas de Koto. Activa la caché para reutilizar los módulos compilados en las siguientes verificaciones.

```sh
export LAKE_ARTIFACT_CACHE=true
```

### Desde el código fuente

Para seguir este tutorial, usa el compilador y los ejemplos de la misma revisión. Ejecuta estos comandos desde la raíz del [repositorio de Koto](https://github.com/hayabusa-cloud/Koto).

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

Prueba la [jugada de ejemplo](examples/penalty-kick/round.json) antes de escribir código. El delantero tira a la izquierda y el portero se lanza a la derecha. Las dos últimas entradas de `messages` contienen `true`, que indica gol.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

### Solo la herramienta de línea de comandos

Para probar Koto sin clonar el repositorio, instala la versión publicada de la herramienta en un directorio vacío.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
GOWORK=off go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Ejecuta el comando `elan toolchain install` que muestra `koto guide` y después `koto doctor`. Sigue los ejemplos del penalti y de compilación de `koto guide` para usar los comandos de la versión instalada.

## Un penalti entre dos jugadores

El delantero y el portero eligen izquierda (`true`) o derecha (`false`). Si eligen lados distintos, es gol. Ambos deben recibir el mismo veredicto, `true` si hay gol o `false` si hay parada.

### Comprobar un participante

En un directorio nuevo, guarda el [programa del árbitro](examples/penalty-kick/referee.koto) como `referee.koto`.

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

La primera línea es el *tipo de sesión* del árbitro. Lee `?Bool` como «recibir un booleano» y `!Bool` como «enviar un booleano». Tras dos recepciones y dos envíos, `end` permite cerrar la sesión. La línea `let goal = shotLeft != diveLeft;` determina si hay gol.

```sh
koto check -timeout 30m -json referee.koto
```

El [informe](tooling.md#machine-readable-results) indica que el árbitro devuelve un booleano (`result_type` vale `Bool`) y cierra la sesión (`residual.HasSession` vale `false`). Prueba a omitir la primera respuesta. Este comando pasa el programa modificado a Koto por la entrada estándar y deja intacto el archivo.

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

Guarda la alineación en `round.json`. La lista `peers` sigue las cuatro operaciones del árbitro. El delantero envía la primera dirección y recibe la primera respuesta. Cada jugador envía y recibe una sola vez, así que Koto puede [deducir que las dos entradas `null` corresponden al portero](realization/linking.md#which-peers-follow-from-the-declarations).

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

Ambas comprobaciones pasan. El árbitro envía dos booleanos y cada jugador recibe uno. Para encontrar el error, consulta `messages` en el informe de `koto link`. Los dos primeros valores indican el tiro y la estirada. Compara los dos últimos (`value.Bool` de cada `recipient`) con el veredicto que se deduce de esas direcciones.

| Alineación | Tiro / estirada | Resultado esperado | Recibe el delantero | Recibe el portero | Devuelve el árbitro |
| --- | --- | --- | --- | --- | --- |
| `round.json` | Izquierda / derecha | Gol (`true`) | `true` | `true` | `true` |
| `save.json` | Izquierda / izquierda | Parada (`false`) | `false` | `false` | `false` |
| `split.json` | Izquierda / izquierda | Parada (`false`) | `true` | `false` | `false` |

En `split.json`, el valor que devuelve el árbitro en `participants` es correcto, pero la respuesta al delantero es errónea. Si solo compararas las respuestas entre sí, se te escaparía el caso en que ambos reciben «Gol» tras una parada.

La [prueba de puntuación](examples/penalty-kick/round_test.go) usa los programas de `examples/penalty-kick/`. Ejecútala desde la raíz del repositorio para comprobar las dos respuestas y los tres valores devueltos en las cuatro combinaciones.

```sh
GOWORK=off go test -run '^TestPenaltyKick$' -v ./examples/penalty-kick
```

## Generar el código del servidor y del cliente

Para ejecutar estos comandos, [compila Koto desde el código fuente](#desde-el-código-fuente). Si `koto check -h` no muestra `-target`, sigue el ejemplo de compilación de `koto guide` para tu versión.

Vuelve al directorio de trabajo. Compila el árbitro original a Go, el delantero a TypeScript y el portero a WebAssembly. La extensión del archivo de salida determina el destino.

```sh
koto compile -o referee.go referee.koto
koto compile -o striker.ts left.koto
koto compile -o keeper.wasm right.koto

koto check -target referee.go referee.koto
koto check -target striker.ts left.koto
koto check -target keeper.wasm right.koto
go build referee.go
```

`koto check -target` verifica cada archivo y su certificado frente al código fuente. Para [clientes nativos](examples/penalty-kick/README.md#compile-the-striker-for-a-client), usa `.cs` para generar C# o `.hpp` para una cabecera de C++17.

`go build` compila el árbitro como paquete. Tu servidor aporta el bucle de E/S. Si también generas el código de los jugadores en Go, usa un paquete por participante. Los tres definen `KotoOffer` y `KotoNext`.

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

### Esperar el veredicto

La aplicación que ejecuta el programa del delantero es su anfitrión. Empieza en la dirección 0, consulta la siguiente operación con `KotoOffer(pc)` y comunica el resultado con `KotoNext(pc, committed, received)`. En [esta disposición de las instrucciones](realization/endpoint-ir.md#project-to-a-host-driven-target), el delantero espera el veredicto en la dirección 1.

Un cero en `received` puede significar «parada» o «todavía esperando». El bit `committed` distingue ambos casos.

| Recepción | Llamada | Dirección siguiente | Paso siguiente |
| --- | --- | ---: | --- |
| Pendiente | `KotoNext(1, 0, 0)` | 1 | Esperar el veredicto |
| Gol | `KotoNext(1, 1, 1)` | 2 | Cerrar la sesión y devolver `true` |
| Parada | `KotoNext(1, 1, 0)` | 4 | Cerrar la sesión y devolver `false` |

<details>
<summary>Probar los dos clientes con Node.js 24</summary>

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

</details>

## Trabajar con un agente de programación

Reutiliza los programas de los jugadores en un acertijo de dos salas. Cada jugador sigue enviando una elección y esperando una respuesta. Solo la puerta necesita saber qué combinaciones la abren.

Dale al agente [una regla](intake.md#give-a-coding-agent-one-decision), `left.koto` y `right.koto`. Pídele que lea las instrucciones del proyecto y ejecute `koto guide` para consultar el [flujo de trabajo de Koto](AGENTS.md). Si el proyecto aún no tiene un archivo `AGENTS.md`, puedes guardar la guía en él.

```sh
koto guide > AGENTS.md
```

> Cada jugador elige Sol (`left.koto`, `true`) o Luna (`right.koto`, `false`). Abre la primera puerta solo si los símbolos coinciden. Envía la decisión a ambos jugadores y devuélvela. Usa `true` para indicar que se abre.
>
> Escribe `gate.koto` y ejecuta `koto check -json gate.koto`. Prueba las cuatro combinaciones con `koto link`. Contrasta las dos respuestas y los tres valores devueltos con la regla. Corrige en Koto cualquier discrepancia.
>
> Exporta y verifica los grafos con `koto ir` y `koto ir -check`. Compila la puerta a Go y las dos opciones de los jugadores a TypeScript y WebAssembly. Repite los cuatro casos con el código generado.

La segunda puerta se abre cuando los símbolos son distintos. Pide al agente que cambie una línea en una copia del programa de la primera puerta, vuelva a comprobar las cuatro combinaciones y regenere solo el código Go.

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

El [ejemplo de las dos salas](examples/penalty-kick/gate.md) lee el [programa de la primera puerta](examples/penalty-kick/gate.koto) y crea la segunda versión en un directorio temporal. Deja intacto el archivo de ejemplo. Con Node.js 24 y `koto` en `PATH`, ejecuta el script desde la raíz del repositorio.

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

Busca `first sun sun open` y `second sun sun closed`. Los cuatro resultados se invierten. Solo cambia la puerta en Go. Las dos salas usan los mismos clientes de TypeScript y WebAssembly.

## Conectar un extremo del protocolo con su anfitrión

El anfitrión elige el transporte, identifica al interlocutor y lleva la cuenta de las operaciones de E/S pendientes. Koto puede indicar al anfitrión la próxima operación, llamar directamente a métodos de Go existentes o generar un servicio en Go para un protocolo enlazado.

| Punto de partida | Comando | Código generado |
| --- | --- | --- |
| Un extremo del protocolo | `koto compile` | Un programa que el anfitrión ejecuta paso a paso |
| Un anfitrión en Go con métodos de E/S | `koto compile -binding host.json -host .` | Un [método `Step`](#de-un-mensaje-a-un-método-de-go) que llama directamente a esos métodos |
| Un rol `protocol` enlazado | `koto link -protocol -role` | Un [extremo que puede comprobar tanto el remitente como el intercambio](#generar-un-servicio-en-go-y-dos-clientes) |
| Un rol enlazado que usa `urex` | Añade `-transport framed` o `-transport stream` | Un ejecutable en Go por defecto o un paquete importable si añades `-package` |

Ejecuta los demás ejemplos desde la [raíz del repositorio](#desde-el-código-fuente). La [guía del anfitrión](AGENTS.md#install-the-host-runtime) explica cómo instalar las dependencias de Go.

### De un mensaje a un método de Go

¿Cuándo puede el árbitro reutilizar el búfer que contenía el veredicto? Aunque el jugador ya haya leído todos los bytes, el entorno de ejecución puede seguir usando el búfer. Este [emisor](examples/framed/send.koto) separa el cierre de la salida de la liberación del búfer.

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

Cuando `Framed.TrySend` acepta una trama, el anfitrión obtiene un recibo. Una vez que `urex` libera el búfer, el anfitrión devuelve el recibo para dejar libre el espacio de registro. Si `Step` devuelve `iox.ErrWouldBlock`, la [dirección guardada](examples/framed/README.md#what-to-retry) indica al trabajador qué operación sigue pendiente.

| Dirección | Motivo de la espera | Operación que se reintenta |
| ---: | --- | --- |
| 0 | La trama anterior todavía ocupa el único espacio disponible para registrar una trama. | Enviar el veredicto cuando el anfitrión devuelva el recibo anterior. |
| 2 | Se ha aceptado la trama con el veredicto y su búfer sigue en uso. | Devolver el recibo de esta trama. |

La [prueba local](examples/framed/send_test.go) codifica `true` en 8193 bytes para que el último ocupe un bloque aparte. Se detiene cuando el destinatario ha leído la trama y el entorno aún no ha procesado la última notificación de finalización. Otro trabajador retoma la ejecución en la dirección 2 con acceso al propietario original de la E/S. Devuelve el comprobante sin volver a enviar el veredicto.

<details>
<summary>Ejecutar el emisor en Linux y compararlo con la versión escrita a mano en Go</summary>

En Linux 6.18 o posterior con `io_uring` habilitado, compara el emisor generado y el escrito a mano mediante una conexión TCP local. El detector de carreras necesita un compilador de C. [Compilar y verificar el emisor a partir de su grafo](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramed(ReceiptReuse|Send)$' -v .
```

En `TestFramedReceiptReuse`, el anfitrión devuelve el recibo anterior y el emisor vuelve a intentar el envío en la dirección 0. La nueva trama ocupa el mismo espacio. Una copia del recibo anterior ya no puede liberarlo.

</details>

### Guardar una llave para la próxima visita

Una mazmorra abre sus puertas al grupo durante unos segundos. Quien llega con una llave en ese intervalo puede entrar aunque la respuesta se retrase. Quien llega antes conserva la llave para la próxima visita.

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

La [sala](examples/framed/gate/room.go) usa `tempo` para seguir la composición del grupo y el periodo de acceso. Al llegar el jugador, [`NewVisit`](examples/framed/gate/gate.koto) registra en `mayEnter` si puede pasar. La sala envía la visita mediante `sess`. El [anfitrión en Go](examples/framed/gate/host.go) usa `takt` para enviar a `urex` la operación suspendida en `kont`. Si el espacio de envío está ocupado, la misma decisión queda pendiente.

El primer comando comprueba las leyes y el [límite de dos reducciones internas consecutivas](realization/roles.md#bound-internal-work). El segundo ejecuta la [prueba en Linux](examples/framed/README.md#run).

```sh
koto check -max-silent 2 examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestGate$' -v .
```

La [prueba](examples/framed/gate_test.go) conserva el primer recibo hasta que termina el periodo de acceso durante la segunda visita. El jugador ve la puerta **cerrada, abierta y cerrada**. En la segunda visita gastó la llave que había guardado. Cuando se permite entrar de nuevo, necesita otra. [Compilar el programa de la puerta y comprobar la regla](examples/framed/README.md#carry-a-key-between-visits)

## Generar un servicio en Go y dos clientes

Ada y Bo reclaman el último objeto. El [servicio](examples/framed/testdata/award/table.koto) da prioridad al asiento norte, independientemente del orden en que lleguen las solicitudes. Con [Ada al norte y Bo al sur](examples/framed/testdata/award/round.json), ambos clientes deben recibir `Won(Ada)`.

En Linux, genera los tres roles a partir de la misma alineación. El [paquete Go](realization/ports.md#run-a-role-inside-a-go-service) usa `urex.Framed`. Los anfitriones de los clientes TypeScript y WebAssembly [eligen su propio transporte](realization/ports.md#bind-a-custom-transport).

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

Las dos respuestas llevan el mismo valor. Para entregar la correcta, el anfitrión identifica al remitente por la conexión e indica el número de intercambio. El cliente de Ada espera el intercambio 2 de la mesa. El 3 corresponde a Bo.

<details>
<summary>Probar un intercambio incorrecto, un remitente incorrecto y la respuesta esperada</summary>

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

</details>

### Recuperar una respuesta perdida

La mesa ya ha decidido quién gana cuando se pierde la primera respuesta. El entorno de E/S aún retiene el búfer. Otro trabajador debe entregar la decisión original sin conceder el objeto dos veces.

El anfitrión comunica las llamadas y entregas registradas hasta ese momento. Con esos datos, `koto link` [planifica las operaciones pendientes](realization/ports.md#plan-a-route-change). Si el entorno de ejecución conserva la trama original hasta que ambos jugadores reciben sus respuestas, el anfitrión necesita [al menos dos espacios de búfer](examples/framed/README.md#check-the-cost-of-the-retry). Uno contiene la trama original. El otro sirve para enviar la respuesta a Bo y luego reenviar la de Ada.

El [ejemplo en vivo](examples/framed/README.md#retry-an-award-on-a-new-route) sigue ese orden en un servidor Go con clientes en TypeScript y WebAssembly. Requiere Node.js 24 y la [configuración de E/S para Linux](examples/framed/README.md#run).

```sh
sh examples/framed/award.sh
```

Ambos clientes indican que ha ganado Ada. Si intercambias los asientos, los dos indican que ha ganado Bo. En ambos casos, el responsable original de la E/S devuelve el primer búfer una vez procesada la última notificación de finalización.

Para jugar toda la ronda en Go, ejecuta `sh examples/framed/native.sh`. El script [genera la mesa y los dos jugadores](examples/framed/README.md#generate-the-table-and-both-players) y juega la ronda primero con tramas y después con un flujo de bytes.

## Ejemplos multijugador

En la [sala de espera](examples/lobby/README.md#checking-a-recorded-room), ocho jugadores votan si quieren empezar la partida. Seis mesas combinan los votos por pares y un árbitro anuncia el resultado. Reproduce una ronda grabada para comprobar 28 mensajes y seis relevos entre trabajadores con 15 participantes en total.

Los mismos participantes pueden intercambiar votos mediante [colas de capacidad limitada](examples/lobby/README.md#bounded-session-transport). Si una cola se llena, la gorutina conserva el envío pendiente y lo reanuda cuando queda espacio. El [anfitrión en Go](examples/lobby/wire/port.go) usa `tempo` para seguir el progreso de la sesión y saber quién tiene la papeleta. Una condición definida con `cove` permite liberar el búfer solo si la sesión se ha cerrado y el búfer sigue a cargo del anfitrión.

| Pregunta | Ejemplo |
| --- | --- |
| ¿Conoce ya el árbitro la siguiente estirada? | [Inspecciona las colas](examples/penalty-kick/README.md#which-messages-are-still-in-flight) y [calcula la capacidad de cada ruta](realization/linking.md#buffered-delivery). |
| ¿Puede tomar el relevo otro delantero antes de que llegue la respuesta? | [Comprueba si el veredicto en cola permite el cambio](examples/penalty-kick/README.md#switch-with-a-queued-verdict). |
| ¿Qué debe recordar el siguiente trabajador? | [Cuenta los goles de la tanda](realization/roles.md#move-to-the-state-reached-by-this-match) o [reanuda una revisión del marcador](examples/pure.md#keeping-a-review-ready-for-another-move). |
| ¿Se pueden cambiar las reglas una vez concedido el premio? | [Cambia el desempate](examples/framed/README.md#change-a-tie-breaker-during-play) o [modifica las rutas de una partida de 64 jugadores](examples/framed/README.md#change-routes-with-an-award-in-flight) con respuestas en tránsito. |
| ¿Quién puede entrar ahora? | [Conserva el guía de un visitante al cambiar el grupo](realization/discovery.md). |
| ¿Qué puede decidir un jugador por sí solo? | [Elige una salida segura con un bit de información](realization/ports.md#choose-from-one-observation). |
| ¿Qué operaciones siguen pendientes? | [Reproduce ambos lados de un turno](realization/ports.md#check-a-running-game), [examina un búfer prestado](examples/branching/README.md#inspect-the-remaining-source) o [sigue las respuestas tardías](examples/ports/handoff.md#follow-replies-after-the-cut). |

[Todos los ejemplos](examples/INDEX.md) · [Referencia de la CLI](tooling.md#workflow) · [Recorrido de un voto en el entorno de ejecución de Go](rules/runtime/packages.md#follow-one-ballot)

## Leer la especificación

La especificación distingue lo que comprueba Koto de lo que debe garantizar el anfitrión. Para los extremos finitos con secuencias y bifurcaciones, Lean comprueba que el código fuente y el grafo ofrecen las mismas operaciones y devuelven los mismos valores ante las mismas respuestas. En los [roles recurrentes](realization/roles.md#checking-a-cycle), la comparación abarca cualquier secuencia finita de sondeos.

Las [dos versiones del programa de votación](realization/branching.md#when-the-release-order-matters) devuelven al jugador el voto que emitió. Tras recibir `false`, una empieza por liberar el búfer derecho y la otra, el izquierdo. Mientras la operación de E/S siga utilizando el búfer izquierdo, solo la primera versión podrá completar el siguiente paso. [¿Qué pueden observar el jugador y el anfitrión?](realization/finite-contract.md)

El anfitrión planifica la ejecución de los participantes, realiza las operaciones de E/S y lleva la cuenta de los préstamos pendientes. El límite de sondeos depende de los reintentos permitidos. Para garantizar un plazo real también hay que acotar la duración de los sondeos y la espera de cada participante hasta que pueda ejecutarse.

El [intercambio en memoria](examples/compiler/README.md#follow-one-exchange) compara el método `Step` generado en Go con uno escrito a mano. Con la versión de Go probada, los bytes de las instrucciones y las reubicaciones son idénticos. El extremo generado completa las cuatro operaciones sin asignar memoria en el *heap*. [Reproduce la comparación](examples/compiler/README.md#reproduce-cost-checks) con este anfitrión y esta secuencia de sondeos.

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
