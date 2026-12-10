# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-5B5B8A.svg)](lean-toolchain)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | **Español** | [日本語](README.ja.md) | [Français](README.fr.md)

En una plataforma de contenido creado por los usuarios, una creadora le pide a un agente de programación con IA que añada un penalti a un mundo compartido. Si el portero se lanza hacia el lado contrario al tiro, es gol. Para llevar esa regla al juego en red, cada cliente tiene que enviar su elección al árbitro y ambos deben recibir el mismo veredicto.

Koto es un lenguaje de programación de sistemas que permite escribir las reglas de un juego multijugador desde el punto de vista de cada participante. Su programa, llamado *extremo del protocolo*, declara qué mensajes intercambia, en qué orden y qué recursos tiene a su cargo. Un agente puede modificar el árbitro y comprobarlo por separado. Al enlazar los tres roles, la creadora puede examinar la ronda completa antes de elegir un transporte. Koto deduce quién envía cada mensaje y a quién, e indica los candidatos cuando hay más de un interlocutor posible.

Koto compila cada programa a una representación intermedia (IR) verificada. Un servidor en Go puede vincular el extremo generado a `code.hybscloud.com`, el entorno de ejecución de E/S nativo de Koto. A partir de la misma IR, el compilador genera código C# o cabeceras C++17 para clientes de juego y TypeScript o WebAssembly para navegadores.

## Un penalti entre dos jugadores

¿Hacia dónde dispara el delantero? ¿Hacia dónde se lanza el portero? Al árbitro le bastan esas dos respuestas. Cuando las recibe, calcula `goal` una sola vez y comunica el mismo resultado a los dos jugadores. [Código del árbitro](examples/penalty-kick/referee.koto)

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

La primera línea es el contrato local del árbitro. Cada `?Bool` indica que recibe un booleano y cada `!Bool`, que envía uno. Desde la raíz del código fuente, comprueba primero el árbitro y luego enlázalo con el delantero y el portero. [Instalación](#instalación) · [Definición de la ronda](examples/penalty-kick/round.json)

```sh
koto check examples/penalty-kick/referee.koto
koto link examples/penalty-kick/round.json
```

Si el delantero tira a la izquierda y el portero se lanza a la derecha, el enlazador da cuenta de cuatro mensajes.

| Mensaje | Valor | En el campo |
| --- | --- | --- |
| striker → referee | `true` | Tiro a la izquierda |
| keeper → referee | `false` | Estirada a la derecha |
| referee → striker | `true` | Gol |
| referee → keeper | `true` | Gol |

La lista de interlocutores del árbitro es `["striker", null, "striker", null]`. El árbitro recibe primero la elección del delantero y le responde primero a él. Si dejas también vacía la primera entrada, cualquiera de los dos jugadores podría ser el primer emisor. Koto indica ambos candidatos. [Probar una parada y una ronda ambigua](examples/penalty-kick/README.md)

La tabla muestra una ejecución posible de la ronda. Para completar los huecos, Koto empareja cada envío con una recepción del mismo tipo en otro participante y usa cada recepción una sola vez. Lean verifica que todos los emparejamientos completos que respetan las dos conexiones indicadas sitúan al portero en ambos huecos. [Cómo deduce Koto los interlocutores](realization/linking.md#which-peers-follow-from-the-declarations)

Un árbitro con `let goal = true;` también pasa la comprobación de la sesión y produce los cuatro mensajes de la tabla. El error se ve cuando el portero se lanza a la izquierda. En ese caso detiene el tiro y tanto las dos respuestas como los tres valores de retorno deberían ser `false`. Ejecuta la prueba de la regla del gol para las cuatro combinaciones de tiro y estirada. [Prueba de la regla del gol](examples/penalty-kick/round_test.go)

```sh
GOWORK=off go test -count=1 -v ./examples/penalty-kick
```

## Instalación

Necesitas Go 1.27 o posterior y elan. Añade a `PATH` el directorio donde `go install` coloca los ejecutables (`GOBIN`, o `$(go env GOPATH)/bin` por defecto). Para instalar Koto desde el código fuente, ejecuta estos comandos en la raíz del repositorio. Instalan la versión de Lean que fija el proyecto y las dos herramientas de Koto. [Instalar elan](https://lean-lang.org/install/)

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
```

También puedes instalar las herramientas desde un módulo publicado. Ejecuta los siguientes comandos y sigue las instrucciones de la guía para instalar la versión de Lean que corresponde a tu instalación de Koto.

```sh
go install code.hybscloud.com/koto/cmd/koto@latest code.hybscloud.com/koto/cmd/koto-validate@latest
koto guide
```

### Compilar el árbitro a partir de un solo archivo

Guarda el programa del árbitro que aparece más arriba como `referee.koto` en un directorio vacío. La herramienta incluye el código fuente de las pruebas de Lean, así que puedes verificar y compilar el árbitro en ese mismo directorio.

```sh
koto doctor
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -check -o referee.kir referee.koto
koto target -o referee.go referee.kir
go build referee.go
```

`ir -check` verifica el grafo portable `referee.kir` y su certificado `referee.kir.proof.lean` frente al código fuente. Si cambias la regla del gol, la comprobación rechaza el grafo anterior. El paquete Go generado indica al anfitrión qué operación viene a continuación y el anfitrión le entrega la respuesta. [IR portable y llamadas del anfitrión](realization/endpoint-ir.md)

Para jugar la ronda en este directorio, añade los programas de los dos jugadores y el archivo `round.json` siguiendo el ejemplo de `koto guide`. Ejecuta `koto link round.json` para ver los mensajes y el resultado de cada participante. [Enlazar una ronda](AGENTS.md#link-a-round)

Cuando tu servidor Go necesite conectar a los jugadores por TCP, la guía explica cómo añadir `code.hybscloud.com/urex` a su módulo. Ejecuta los demás ejemplos y `koto-validate` desde el árbol de código fuente de la versión correspondiente. [Envío de tramas por TCP](examples/framed/README.md) · [Paquetes del entorno de ejecución](https://code.hybscloud.com/) · [Guía de herramientas](tooling.md)

## Comprobar un programa

Supongamos que un proceso envía `true`, espera una confirmación y después libera un búfer. Este es el [programa completo](examples/compiler/exchange.koto).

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

## Compilar y ejecutar el programa

Para un servidor en Go, `koto compile` enlaza cada operación con un método concreto del anfitrión. El [archivo de enlaces](examples/compiler/host.json) asocia las cuatro operaciones con los métodos del [anfitrión en memoria](examples/compiler/exchange/host.go). Compila el intercambio, verifica el archivo Go generado con el mismo código fuente y el mismo anfitrión y ejecuta el ejemplo.

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

El ejemplo de Go comprueba el resultado `true [1 2 3 4]`. El valor devuelto es `true`. Los cuatro números registran, en orden, el envío, la recepción, el cierre de la sesión y la liberación del búfer. `compile` también escribe un certificado Lean y un archivo JSON con los datos de entrada. [Ejemplo ejecutable en Go](examples/compiler/exchange/exchange_test.go) · [Contrato entre compilador y anfitrión](compiler.md)

Para un cliente web, compila el programa del delantero a WebAssembly. El cliente envía la dirección del tiro y entrega la respuesta del árbitro al programa generado. [Compilar el programa del delantero para cada cliente](examples/penalty-kick/README.md#compile-the-striker-for-a-client)

```sh
koto target -o /tmp/striker.wasm examples/penalty-kick/left.koto
```

## Comprobar una traza de ejecución

En el ejemplo anterior, el anfitrión en memoria completa cada operación de inmediato. El [programa de eco](examples/branching/echo.koto) muestra qué ocurre cuando hay que esperar para recibir un mensaje. El archivo `.koto` contiene el código fuente y el [archivo `.kir`](examples/branching/echo.kir) contiene un grafo de control portátil que Koto puede comprobar por separado. Reproduce sobre ese grafo los [eventos registrados por el anfitrión](examples/branching/trace.json).

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

El primer intento de recepción indica `wouldBlock` y contiene `true` como valor provisional. El siguiente recibe `false` correctamente, de modo que el programa reenvía `false` y devuelve ese mismo valor. El búfer sigue prestado hasta que llega la notificación final de la solicitud correspondiente. En el informe JSON, `source_done` indica si el programa ha terminado y `requests_drained` si han concluido todas las solicitudes de E/S.

En una copia de la traza, cambia `"more": false` por `"more": true` en la última notificación. Al reproducir la copia, Koto rechaza `release payload` porque la solicitud sigue usando el búfer. En un socket real de `urex`, el otro extremo puede haber recibido ya el último byte mientras el emisor aún tiene que conservar el búfer. [Formato de las trazas y comprobación de préstamos](realization/execution.md) · [Envío de tramas por TCP](examples/framed/README.md)

## Conectar una sala multijugador

Ocho jugadores votan si quieren empezar. Seis mesas combinan los votos de dos en dos y el [árbitro](examples/lobby/referee/role.koto) envía la decisión final de vuelta por el árbol. `koto link` deduce los interlocutores que la [descripción de la sala](examples/lobby/inferred.json) deja sin especificar. Ejecuta una sala y compara sus mensajes y valores de retorno con la predicción.

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

Un jugador ha votado `false`, así que todos los participantes devuelven `false`. Cada una de las seis mesas transfiere su extremo en ejecución a otra gorutina de Go. La misma sala admite colas `sess` de capacidad limitada. `kont` y `takt` gestionan las operaciones suspendidas, mientras que `cove` y `tempo` comprueban el estado de la sesión y de la papeleta. [Transportes y relevo entre gorutinas](examples/lobby/README.md)

Para las colas de capacidad limitada, `koto link -fifo` calcula la menor capacidad común que permite terminar el protocolo finito de la sala. Con `-placements` puedes obtener las asignaciones mínimas cuando cada cola admite una capacidad distinta. [Asignación de capacidad a las colas](realization/linking.md#buffered-delivery)

## Cambiar el programa de un jugador durante la ronda

Cuando otra gorutina toma el relevo, el participante sigue ejecutando el mismo programa. Instalar código nuevo plantea otra cuestión. Imagina una versión de entrenamiento del delantero que siempre devuelve `true` a quien la llama. Las dos versiones siguen enviando el mismo tiro y recibiendo el mismo veredicto. Si el delantero ya está en el campo, solo puede cambiar de versión en un punto donde aún vaya a devolver el resultado prometido. Pide a Koto que encuentre esos puntos.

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

El árbitro responde primero al delantero. Si el portero ya ha recibido la confirmación del gol y el delantero sigue esperando, la respuesta ya está en la cola del delantero. Koto puede autorizar el cambio en la dirección 1 y la nueva versión recibe esa misma respuesta. [Probar el cambio con un veredicto en la cola](examples/penalty-kick/README.md#switch-with-a-queued-verdict)

## Leer la especificación

El compilador comprueba secuencias finitas y bifurcaciones que dependen de un valor recibido. Lean comprueba que, ante las mismas respuestas, la representación formal del programa fuente y la máquina generada realizan las mismas operaciones y devuelven los mismos valores. El anfitrión aporta los eventos de E/S reales e identifica los recursos prestados. [Descripción del lenguaje](KOTO.md) · [Cálculo fundamental](kernel.md) · [Notación](notation.md) · [Pruebas e hipótesis](correspondence.md)

`koto target` también admite un grafo verificado con las direcciones de instrucción que hayas elegido. Para una función auxiliar cuya ejecución termina, puede generar llamadas directas a las funciones del anfitrión. [Formatos de destino](realization/endpoint-ir.md) · [Ejemplo de función auxiliar](examples/pure.md#native-calls)

En un punto verificado, un extremo puede reanudar la ejecución en una versión revisada que conserve las operaciones pendientes, el valor de retorno y las obligaciones sobre los recursos. El anfitrión mantiene las operaciones de E/S en curso. Si se conoce la secuencia de eventos de cada flujo de ejecución, Koto también puede determinar hasta dónde debe avanzar cada uno antes de liberar un búfer compartido. [Sustitución en ejecución](realization/endpoint-ir.md#resume-in-another-layout) · [Orden de liberación](realization/retirement.md) · [Comprobación de acuses de recibo](realization/causality.md)

La [arquitectura](architecture.md) describe los contratos generales del sistema y sus [obligaciones de prueba](metatheory/properties.md). El número máximo de sondeos depende del presupuesto de reintentos del anfitrión. Los plazos de ejecución y el coste real requieren evidencia independiente. Ejecuta `koto-validate` desde la raíz del código fuente para repetir las comprobaciones de aceptación. [Límites de sondeo](realization/progress.md) · [Comparación con Go escrito a mano](examples/compiler/README.md#reproduce-cost-checks) · [Validación](validation.md) · [Índice del repositorio](INDEX.md)

## Licencia

[Licencia MIT](LICENSE). © 2026 Robin He, [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
