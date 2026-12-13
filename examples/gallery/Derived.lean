import Generated

/-! In each gallery rollout the first five proposed changes are the
    departures. The host indexes the 32 reports in proposal order. -/
namespace Koto.DiscoveryCertificate
open Koto.Discovery

def inputs : List (List Discovery.Event) :=
  (List.range 32).map fun i =>
    (proposed.take 5).zipIdx.filterMap fun (e,j) =>
      if i.testBit j then some e else none

def derived : List Nat := inputs.map (Replies.send replyGroups replyLabels)

#print axioms replyUpper
#print axioms replyMinimum
end Koto.DiscoveryCertificate
