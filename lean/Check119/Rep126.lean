import Check119.Sums
namespace Rep126
open Column119 Common119 Common119.Input Finset
open scoped Classical
variable {K : Type} [Field K] {n t p : ℕ} (P : System K n t p)

def singletons (w : Term n t p) :=
  ∀ r i,w.g r=i.succ → r=i

theorem unique (u : P.Candidate) (surv : P.product u≠0)
    (least : ∀ v : P.Candidate,P.product v≠0 → P.data.weight u.val≤P.data.weight v.val) :
    singletons u.val := by
  have h := (P.product_ne u).mp surv
  have test := Column119.test P.data P.blocks P.realize
  have l := P.data.least_rigid test h
  have good : P.data.delta<P.data.k :=
    (P.data.exists_iff test).mp ⟨_,h⟩
  have live : P.survives (P.data.exactTerm P.data.chosen) :=
    ⟨by rw [exact_delta];exact good,fun j => ⟨P.data.exact_chain _ j,test.at_true _ j⟩⟩
  let v : P.Candidate := ⟨_,live.1,fun j => (live.2 j).1⟩
  rw [l.2 (le_antisymm l.1 (least v ((P.product_ne v).mpr live)))]
  intro r i eq
  change P.data.chosen.g r=i.succ at eq
  unfold chosen at eq
  dsimp at eq
  split at eq
  · exact (Fin.succ_ne_zero i eq.symm).elim
  exact Fin.succ_inj.mp eq

theorem trim (keep : Finset P.Candidate)
    (ok : ∀ u : P.Candidate,singletons u.val → u∈keep) :
    (∀ i : Fin P.bound,(∑ u∈keep,if P.data.weight u.val=i.val then P.product u else 0)=0) ↔
    P.k≤P.globalGcd.natDegree := by
  constructor
  · intro z
    by_contra! bad
    obtain ⟨w,hw,l⟩ := P.selection.2 bad
    let u : P.Candidate := ⟨w,hw.1,fun j => (hw.2 j).1⟩
    have ne := (P.product_ne u).mpr hw
    have mem : u∈keep := ok u (unique P u ne (by
      intro v hv
      rcases l _ ((P.product_ne v).mp hv) with e|e
      · exact le_of_eq (congrArg P.data.weight e.symm)
      exact e.le))
    let i : Fin P.bound := ⟨P.data.weight w,P.data.weight_bound hw⟩
    specialize z i
    rw [sum_eq_single_of_mem u mem] at z
    · exact ne ((if_pos (show P.data.weight u.val=i.val from rfl)).symm.trans z)
    intro v _ neq
    split
    · rename_i eq
      by_contra h
      rcases l _ ((P.product_ne v).mp h) with e|e
      · exact neq (Subtype.ext e)
      exact e.ne eq.symm
    exact rfl
  intro h i
  apply sum_eq_zero
  intro u _
  have z : P.product u=0 := by
    by_contra bad
    exact P.selection.1 h _ ((P.product_ne u).mp bad)
  simp [z]

-- Only a least-index representative may label a positive block.
theorem ordered :
    (∀ i : Fin P.bound,(∑ u∈univ.filter (fun u : P.Candidate =>
      ∀ r j,u.val.g r=j.succ → j≤r),if P.data.weight u.val=i.val then P.product u else 0)=0) ↔
    P.k≤P.globalGcd.natDegree := by
  apply trim P
  intro u h
  exact mem_filter.mpr ⟨mem_univ _,fun r j e => (h r j e).ge⟩
end Rep126
