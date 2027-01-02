import SourceReplace

/-! Ground source contractions and compatible closure. -/
namespace Koto.SourceData
variable {Γ Δ Ω : Scope} {e : Term} {a t : Ty} {i : Nat}


inductive Step : Term → Term → Prop where
  | left : Step x y → Step (.pair x z) (.pair y z)
  | right : Value x → Step y z → Step (.pair x y) (.pair x z)
  | fst : Step x y → Step (.fst x) (.fst y)
  | snd : Step x y → Step (.snd x) (.snd y)
  | inl : Step x y → Step (.inl x) (.inl y)
  | inr : Step x y → Step (.inr x) (.inr y)
  | letIn : Step x y → Step (.letIn x z) (.letIn y z)
  | unpack : Step x y → Step (.unpack x z) (.unpack y z)
  | branch : Step x y → Step (.branch x l r) (.branch y l r)
  | casesOf : Step x y → Step (.casesOf x l r) (.casesOf y l r)
  | projL : Value x → Value y → Step (.fst (.pair x y)) x
  | projR : Value x → Value y → Step (.snd (.pair x y)) y
  | one : Value x → Step (.letIn x z) (z.replace x)
  | two : Value x → Value y → Step (.unpack (.pair x y) z) (z.replacePair x y)
  | yes : Step (.branch (.bool true) l r) l
  | no : Step (.branch (.bool false) l r) r
  | takeL : Value x → Step (.casesOf (.inl x) l r) (l.replace x)
  | takeR : Value y → Step (.casesOf (.inr y) l r) (r.replace y)

theorem Step.preserve (k : Step e f) (d : Has Γ e a Δ) : Has Γ f a Δ := by
  induction k generalizing Γ a Δ with
  | left _ ih => cases d with | pair l r => exact .pair (ih l) r
  | right _ _ ih => cases d with | pair l r => exact .pair l (ih r)
  | fst _ ih => cases d with | fst l h => exact .fst (ih l) h
  | snd _ ih => cases d with | snd l h => exact .snd (ih l) h
  | inl _ ih => cases d with | inl l => exact .inl (ih l)
  | inr _ ih => cases d with | inr l => exact .inr (ih l)
  | letIn _ ih => cases d with | letIn l r => exact .letIn (ih l) r
  | unpack _ ih => cases d with | unpack l r => exact .unpack (ih l) r
  | branch _ ih => cases d with | branch g l r => exact .branch (ih g) l r
  | casesOf _ ih => cases d with | casesOf g l r => exact .casesOf (ih g) l r
  | projL _ v =>
    cases d with
    | fst p un =>
      cases p with
      | pair l r =>
        cases v.free r un
        exact l
  | projR v _ =>
    cases d with
    | snd p un =>
      cases p with
      | pair l r =>
        cases v.free l un
        exact r
  | one v => cases d with | letIn x body => exact substitute v x body
  | two vx vy =>
    cases d with
    | unpack p body =>
      cases p with
      | pair l r => exact substitute_pair vx vy l r body
  | yes => cases d with | branch c l _ => cases c; exact l
  | no => cases d with | branch c _ r => cases c; exact r
  | takeL v =>
    cases d with
    | casesOf g l _ => cases g with | inl x => exact substitute v x l
  | takeR v =>
    cases d with
    | casesOf g _ r => cases g with | inr x => exact substitute v x r

/-- An external name is already a value only when it denotes a
    handle. Ordinary inputs must be supplied before reduction. -/
def Opaque (Γ : Scope) := ∀ {i a Δ}, Reads Γ i a Δ → ∃ k, a = .token k

theorem Has.keeps (d : Has Γ e a Δ) (h : Opaque Γ) : Opaque Δ := by
  intro i b Ω r
  obtain ⟨_,_,rest⟩ := d.hide (Split.canonical Δ).flip
  obtain ⟨_,read,_⟩ := r.frame rest.flip
  exact h read

theorem Value.product (v : Value e) (d : Has Γ e (.prod a b) Δ) (op : Opaque Γ) :
    ∃ x y, e = .pair x y ∧ Value x ∧ Value y := by
  cases d with
  | var r => obtain ⟨_,impossible⟩ := op r; cases impossible
  | pair => cases v with | pair l r => exact ⟨_,_,rfl,l,r⟩
  | fst | snd | letIn | unpack | branch | casesOf => cases v

theorem Value.sum (v : Value e) (d : Has Γ e (.sum a b) Δ) (op : Opaque Γ) :
    (∃ x, e = .inl x ∧ Value x) ∨ (∃ y, e = .inr y ∧ Value y) := by
  cases d with
  | var r => obtain ⟨_,impossible⟩ := op r; cases impossible
  | inl => cases v with | inl l => exact .inl ⟨_,rfl,l⟩
  | inr => cases v with | inr r => exact .inr ⟨_,rfl,r⟩
  | fst | snd | letIn | unpack | branch | casesOf => cases v

theorem Value.boolean (v : Value e) (d : Has Γ e .bool Δ) (op : Opaque Γ) :
    ∃ b, e = .bool b := by
  cases d with
  | var r => obtain ⟨_,impossible⟩ := op r; cases impossible
  | bool => exact ⟨_,rfl⟩
  | fst | snd | letIn | unpack | branch | casesOf => cases v

theorem Has.progress (d : Has Γ e a Δ) (h : Opaque Γ) : Value e ∨ ∃ f, Step e f := by
  induction d with
  | var => exact .inl .var
  | unit => exact .inl .unit
  | bool => exact .inl .bool
  | pair x _ l r =>
    rcases l h with v | ⟨_,p⟩
    · rcases r (x.keeps h) with w | ⟨_,q⟩
      · exact .inl (.pair v w)
      · exact .inr ⟨_,.right v q⟩
    · exact .inr ⟨_,.left p⟩
  | inl _ ih =>
    rcases ih h with v | ⟨_,p⟩
    · exact .inl (.inl v)
    · exact .inr ⟨_,.inl p⟩
  | inr _ ih =>
    rcases ih h with v | ⟨_,p⟩
    · exact .inl (.inr v)
    · exact .inr ⟨_,.inr p⟩
  | fst x _ ih =>
    apply Or.inr
    rcases ih h with v | ⟨_,p⟩
    · obtain ⟨_,_,rfl,l,r⟩ := v.product x h
      exact ⟨_,.projL l r⟩
    · exact ⟨_,.fst p⟩
  | snd x _ ih =>
    apply Or.inr
    rcases ih h with v | ⟨_,p⟩
    · obtain ⟨_,_,rfl,l,r⟩ := v.product x h
      exact ⟨_,.projR l r⟩
    · exact ⟨_,.snd p⟩
  | letIn _ _ l _ =>
    apply Or.inr
    rcases l h with v | ⟨_,p⟩
    · exact ⟨_,.one v⟩
    · exact ⟨_,.letIn p⟩
  | unpack x _ l _ =>
    apply Or.inr
    rcases l h with v | ⟨_,p⟩
    · obtain ⟨_,_,rfl,x,y⟩ := v.product x h
      exact ⟨_,.two x y⟩
    · exact ⟨_,.unpack p⟩
  | branch b _ _ g _ _ =>
    apply Or.inr
    rcases g h with v | ⟨_,p⟩
    · obtain ⟨t,rfl⟩ := v.boolean b h
      cases t
      · exact ⟨_,.no⟩
      · exact ⟨_,.yes⟩
    · exact ⟨_,.branch p⟩
  | casesOf b _ _ g _ _ =>
    apply Or.inr
    rcases g h with v | ⟨_,p⟩
    · rcases v.sum b h with ⟨_,rfl,vx⟩ | ⟨_,rfl,vy⟩
      · exact ⟨_,.takeL vx⟩
      · exact ⟨_,.takeR vy⟩
    · exact ⟨_,.casesOf p⟩

#koto_audit Step.preserve
#koto_audit Has.keeps
#koto_audit Value.product
#koto_audit Value.sum
#koto_audit Value.boolean
#koto_audit Has.progress

end Koto.SourceData
