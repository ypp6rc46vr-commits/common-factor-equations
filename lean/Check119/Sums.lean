import Check119.Selection
import Mathlib.Data.Fintype.Pi

namespace Column119.System
open Polynomial Common119 Common119.Input
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {n t p : ℕ} (P : System K n t p)

def Candidate := {u : Term n t p // total u.q < P.k ∧ ∀ j, P.data.Chain u j}

theorem block_le (a : Shape n p) (j : Fin (n+1)) : inside a.g P.data.e j ≤ total P.e := by
  apply total_mono
  intro r
  change (if a.g r = j then P.e r else 0) ≤ P.e r
  split <;> simp

def code (u : P.Candidate) :
    (Fin n → Fin (n+1)) × (Fin n → Fin (p+1)) ×
    (Fin (n+1) → Fin (total P.e + 1)) × (Fin t → Fin (n+1) → Fin (total P.e + 1)) :=
  (u.val.g, u.val.c, fun j => ⟨u.val.q j,Nat.lt_succ_of_le
    ((u.property.2 j).1.trans (P.block_le _ j))⟩,
    fun i j => ⟨u.val.v i j,Nat.lt_succ_of_le
      (((u.property.2 j).2.1 i).2.trans (P.block_le _ j))⟩)

theorem code_inj : Function.Injective P.code := by
  intro a b eq
  simp only [code,Prod.mk.injEq] at eq
  apply Subtype.ext
  have eqQ : a.val.q = b.val.q := funext fun j => congrArg Fin.val (congrFun eq.2.2.1 j)
  have eqV : a.val.v = b.val.v := funext fun i => funext fun j =>
    congrArg Fin.val (congrFun (congrFun eq.2.2.2 i) j)
  have eqS : a.val.toShape = b.val.toShape := by
    have same : ∀ x y : Shape n p, x.g = y.g → x.c = y.c → x = y := by
      rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h k
      exact (Shape.mk.injEq ..).mpr ⟨h,k⟩
    exact same _ _ eq.1 eq.2.1
  exact (Term.mk.injEq ..).mpr ⟨eqS,eqQ,eqV⟩

instance : Fintype P.Candidate :=
  letI := Finite.of_injective P.code P.code_inj
  Fintype.ofFinite _

def cross (u : P.Candidate) : K :=
  ∏ r : Fin n, ∏ s : Fin n,
    if r < s ∧ u.val.g r ≠ u.val.g s then
      (P.root r - P.root s) ^ (2 * P.e r * P.e s) else 1

theorem cross_ne (u : P.Candidate) : P.cross u ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  apply Finset.prod_ne_zero_iff.mpr
  intro s _
  split
  · next h =>
    exact pow_ne_zero _ (sub_ne_zero.mpr (P.inj.ne h.1.ne))
  · exact one_ne_zero

def localD (u : P.Candidate) (j : Fin (n+1)) :=
  D _ (P.blocks.nz u.val.toShape j) (P.blocks.F u.val.toShape j)
    (idx P.data u.val j) (t+1) (P.realize _ j 0 (by omega)).symm
    (mono P.data u.val j (u.property.2 j))

def product (u : P.Candidate) := P.cross u * ∏ j, P.localD u j

theorem product_ne (u : P.Candidate) : P.product u ≠ 0 ↔ P.survives u.val := by
  rw [product,mul_ne_zero_iff,Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨u.property.1,fun j => ⟨u.property.2 j,_,_,h j (Finset.mem_univ _)⟩⟩
  · intro h
    refine ⟨P.cross_ne u,fun j _ => ?_⟩
    obtain ⟨_,_,live⟩ := (h.2 j).2
    exact live

def bound := P.k + p*(P.k+P.s-1) + total P.b

def equation (i : Fin P.bound) :=
  ∑ u : P.Candidate, if P.data.weight u.val = i.val then P.product u else 0

theorem test_iff : (∀ i : Fin P.bound, P.equation i = 0) ↔
    P.k ≤ P.globalGcd.natDegree := by
  constructor
  · intro zero
    by_contra bad
    obtain ⟨w,hw,uniq⟩ := P.selection.2 (lt_of_not_ge bad)
    let u : P.Candidate := ⟨w,hw.1,fun j => (hw.2 j).1⟩
    let i : Fin P.bound := ⟨P.data.weight w,P.data.weight_bound hw⟩
    apply (P.product_ne u).mpr hw
    have h := zero i
    unfold equation at h
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)] at h
    · exact (if_pos (show P.data.weight u.val = i.val from rfl)).symm.trans h
    · intro v _ hv
      split
      · next he =>
        by_contra ne
        rcases uniq v.val ((P.product_ne v).mp ne) with h | h
        · exact hv (Subtype.ext h)
        · exact h.ne he.symm
      · rfl
  · intro ok i
    apply Finset.sum_eq_zero
    intro u _
    have hc : P.product u = 0 := by
      by_contra ne
      exact P.selection.1 ok _ ((P.product_ne u).mp ne)
    simp [hc]

end
end Column119.System
