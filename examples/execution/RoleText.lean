import Proof.RoleText

/-! Nominal types matter before the one-bit encoding. Passing a test on a
    Boolean does not permit a wire message with a different declared type. -/
namespace ReaderExample
open Koto.Role

private def server (t : String) := ("role Room {
  type Side = Left | Right;
  type Vote = (which: Side, ready: Bool);
  fn echo(v: Vote): Vote = v;
  fn join(v: Vote): Bool = echo(v).which == Left && v.ready;
  session ?Vote.!Bool.repeat;
  start Wait();
  state Wait() {
    recv Vote as v;
    send join(v) || v.which == Right;
    become Reply(" ++ t ++ ");
  }
  state Reply(s: Side) {
    recv Vote as v;
    send v.which == s;
    become Wait();
  }
}").toUTF8

#guard (Text.read (server "v.which")).isSome
#guard (Text.read (server "v.ready")).isNone

-- The law is checked on both input bits, including when the initial state
-- would otherwise disguise the bad implementation.
private def gate (answer : String) := ("role Gate {
  type Turn = (reply: Bool, next: Bool);
  fn move(s: Bool, x: Bool): Turn = Turn(" ++ answer ++ ", !s);
  serve(false, move) { law echo(s,x,r) = r.reply == x; }
}").toUTF8

#guard (Text.read (gate "x")).isSome
#guard (Text.read (gate "x || s")).isNone

end ReaderExample
