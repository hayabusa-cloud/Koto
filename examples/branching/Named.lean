import EchoCertificate

/-! The echo driver's first receive blocks with a true placeholder.
    It then receives false. Change workers while the send is pending. -/
namespace Koto.Examples.Named

open BranchCertificate (source initial target program represented slots source_exact source_cut)
open BranchExecution (Event)
open LiveRevision (Plan)

private def buffer : Sequence.Resource := ⟨.buffer,0⟩
private def ticket : Lifetime.Key := ⟨7,1⟩
private def loans : Lifetime.Loans := fun _ => [buffer]
private def ok : Branch.Reply := ⟨⟨0,.ok⟩,false⟩

-- Both arms of the relocated image run backwards through the table.
private def moved : Branch.Code :=
  [.receive 8 4, .ret (.bool false), .action (.release buffer) 1,
   .action .close 2, .action (.send (.bool false)) 3, .ret (.bool true),
   .action (.release buffer) 5, .action .close 6, .action (.send (.bool true)) 7]

private theorem image : Branch.Represents moved 0 program :=
  Branch.matchCode_sound (by decide)

private def tail (sent more : Bool) : List Event :=
  [.poll (.send (.bool sent)) ok, .poll .close ok,
   .host (.cqe ticket more), .poll (.release buffer) ok]

private def inputs (code : Branch.Code) : (es : List Event) → Plan code es
  | [] => .stop
  | e :: es => .input e (inputs code es)

private def events (sent more : Bool) : List Event :=
  .host (.admit ticket) :: .poll (.recv .bool) ⟨⟨2,.wouldBlock⟩,true⟩ ::
  .poll (.recv .bool) ok :: .poll (.send (.bool false)) ⟨⟨1,.errMore⟩,true⟩ ::
  tail sent more

private def plan (sent more : Bool) : Plan target (events sent more) :=
  .input _ (.input _ (.input _ (.input _ (.change _
    (LiveRevision.direct (Branch.matchCode_sound represented) image)
    (inputs moved _) (inputs target _)))))

private def settled : Installed.Host := ⟨[],{issued := [ticket], retired := [buffer]}⟩

/-- Neither a well-typed but different send nor a nonterminal completion
    can justify this history. The two failures occur at different sites. -/
theorem accepted_iff (sent more : Bool) :
    (∃ c l, Surface.History loans ⟨source,[],initial⟩ {} (events sent more) c l ∧
      Surface.owner c l = settled) ↔ sent = false ∧ more = false := by
  rw [source_exact (plan sent more)]
  cases sent <;> cases more
  · exact iff_of_true ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  · exact iff_of_false (fun h => nomatch h.2) (fun h => nomatch h.2)
  · exact iff_of_false (fun h => nomatch h.1) (fun h => nomatch h.1)
  · exact iff_of_false (fun h => nomatch h.1) (fun h => nomatch h.1)

/-- The source returns false at the relocated address. Both retries cost
    one dispatch each. The admission and completion cost no worker reads. -/
theorem moved_result :
    ∃ c l, Surface.History loans ⟨source,[],initial⟩ {} (events false false) c l ∧
      Surface.inspect c.program c.env = some (.returned (.bool false)) ∧
      (plan false false).erase.run (EndpointTarget.table target).toArray 0 =
        some ((EndpointTarget.table moved).toArray,1,6) := by
  obtain ⟨c,l,run,_⟩ := (accepted_iff false false).mpr ⟨rfl,rfl⟩
  obtain ⟨dst,played,_,cut,count⟩ := source_cut.forward (plan false false) run
  have movedPC : dst = ⟨moved,1⟩ := Option.some.inj played.symm
  subst dst
  obtain ⟨_,_,sp,same,_,_,rep⟩ := cut
  have last : Branch.Represents moved 1 (.pure (.bool false)) := .pure rfl
  cases EndpointReplacement.unique_residual rep last
  exact ⟨_,_,run,sp.inspect_eq.trans (congrArg some (EndpointBehavior.same_frontier same)),count⟩

end Koto.Examples.Named
