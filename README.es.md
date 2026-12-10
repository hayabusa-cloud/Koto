# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-5B5B8A.svg)](lean-toolchain)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[English](README.md) | [简体中文](README.zh-CN.md) | **Español** | [日本語](README.ja.md) | [Français](README.fr.md)

Koto es un lenguaje de programación de sistemas para mundos creados por sus usuarios y juegos multijugador. Un agente de programación describe los mensajes que intercambia cada participante y los recursos que tiene a su cargo. Koto comprueba si todos pueden completar juntos una ronda y compila el programa de cada participante para el entorno donde se ejecutará.

La pila de `code.hybscloud.com` es el entorno de ejecución nativo de Koto en el servidor. El compilador genera código Go para el servidor, código C# o cabeceras C++17 para los clientes del juego y TypeScript o WebAssembly para el navegador.

## Un penalti entre dos jugadores

El árbitro espera a que el delantero y el portero elijan un lado. Concede el gol si eligen lados distintos y comunica el resultado a ambos jugadores. [Programa del árbitro](examples/penalty-kick/referee.koto)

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

La sesión se lee de izquierda a derecha. Cada `?Bool` recibe una elección y cada `!Bool` envía el resultado. La jugada indica con quién se comunica el árbitro. Koto deduce con quién habla cada jugador y comprueba los cuatro mensajes. [Definición de la jugada](examples/penalty-kick/round.json)

```sh
koto link examples/penalty-kick/round.json
```

En esta jugada, el delantero tira a la izquierda (`true`) y el portero se lanza a la derecha (`false`). Ambos reciben `true`. Haz que el portero se lance a la izquierda para que pare el tiro. [Prueba los dos resultados](examples/penalty-kick/README.md)

## Instalación

Instala Go 1.27 o posterior y elan. Añade a `PATH` el directorio donde Go instala sus ejecutables (`GOBIN`, o `$(go env GOPATH)/bin` por defecto). Desde la raíz del repositorio, instala la versión de Lean que fija el proyecto y las dos herramientas de Koto. [Instalar elan](https://lean-lang.org/install/)

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto guide
koto doctor
```

Para instalar las herramientas desde el módulo publicado, deja que Go seleccione la última versión. Ejecuta los ejemplos y el validador desde el árbol de código fuente correspondiente.

```sh
go install code.hybscloud.com/koto/cmd/koto@latest code.hybscloud.com/koto/cmd/koto-validate@latest
```

Sigue las instrucciones de `koto guide` para instalar `code.hybscloud.com/urex` en el módulo Go del servidor. El ejemplo de envío de tramas TCP lo usa para la E/S de red. El intercambio que se muestra a continuación se ejecuta en memoria para que puedas probar el protocolo sin abrir un socket. [Envío de tramas TCP](examples/framed/README.md) · [Catálogo de paquetes](https://code.hybscloud.com/) · [Guía de herramientas](tooling.md)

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

## Leer la especificación

El compilador comprueba secuencias finitas y bifurcaciones que dependen de un valor recibido. Lean comprueba que, ante las mismas respuestas, la representación formal del programa fuente y la máquina generada realizan las mismas operaciones y devuelven los mismos valores. El anfitrión aporta los eventos de E/S reales e identifica los recursos prestados. [Descripción del lenguaje](KOTO.md) · [Cálculo fundamental](kernel.md) · [Notación](notation.md) · [Pruebas e hipótesis](correspondence.md)

`koto target` también admite un grafo verificado con las direcciones de instrucción que hayas elegido. Para una función auxiliar cuya ejecución termina, puede generar llamadas directas a las funciones del anfitrión. [Formatos de destino](realization/endpoint-ir.md) · [Ejemplo de función auxiliar](examples/pure.md#native-calls)

En un punto verificado, un extremo puede reanudar la ejecución en una versión revisada que conserve las operaciones pendientes, el valor de retorno y las obligaciones sobre los recursos. El anfitrión mantiene las operaciones de E/S en curso. Si se conoce la secuencia de eventos de cada flujo de ejecución, Koto también puede determinar hasta dónde debe avanzar cada uno antes de liberar un búfer compartido. [Sustitución en ejecución](realization/endpoint-ir.md#resume-in-another-layout) · [Orden de liberación](realization/retirement.md) · [Comprobación de acuses de recibo](realization/causality.md)

La [arquitectura](architecture.md) describe los contratos generales del sistema y sus [obligaciones de prueba](metatheory/properties.md). El número máximo de sondeos depende del presupuesto de reintentos del anfitrión. Los plazos de ejecución y el coste real requieren evidencia independiente. Ejecuta `koto-validate` desde la raíz del código fuente para repetir las comprobaciones de aceptación. [Límites de sondeo](realization/progress.md) · [Comparación con Go escrito a mano](examples/compiler/README.md#reproduce-cost-checks) · [Validación](validation.md) · [Índice del repositorio](INDEX.md)

## Licencia

[Licencia MIT](LICENSE). © 2026 Robin He, [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
