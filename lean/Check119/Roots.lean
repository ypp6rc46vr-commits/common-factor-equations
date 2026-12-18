import Check119.Common
import Mathlib.Algebra.Polynomial.Roots

namespace Column119

open Polynomial Common119

variable {K : Type} [Field K] {n : ℕ}

/-- The list of distinct labels may include extra labels of exponent zero. -/
noncomputable def factored (x : Fin n → K) (e : Fin n → ℕ) : K[X] :=
  ∏ r, (X - C (x r)) ^ e r

theorem factor_ne (x : Fin n → K) (e : Fin n → ℕ) : factored x e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (X_sub_C_ne_zero (x r))

theorem total_as_sum (f : Fin n → ℕ) : total f = ∑ r, f r := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Fin.sum_univ_succ, ih]

theorem factor_degree (x : Fin n → K) (e : Fin n → ℕ) :
    (factored x e).natDegree = total e := by
  rw [factored, natDegree_prod _ _ (fun r _ => pow_ne_zero _ (X_sub_C_ne_zero (x r))),
    total_as_sum]
  simp [natDegree_pow]

/-- Removing the factor at r leaves a product nonzero when evaluated at x r. -/
theorem factor_mult (x : Fin n → K) (hx : Function.Injective x) (e : Fin n → ℕ)
    (r : Fin n) : (factored x e).rootMultiplicity (x r) = e r := by
  let f : Fin n → K[X] := fun s => (X - C (x s)) ^ e s
  let P : K[X] := ∏ s ∈ Finset.univ.erase r, f s
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (X_sub_C_ne_zero (x s))
  have hr : ¬P.IsRoot (x r) := by
    rw [IsRoot.def]
    unfold P
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro s hs
    have ne : x r ≠ x s := fun h => (Finset.mem_erase.mp hs).1 (hx h.symm)
    simp only [f, eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr ne)
  have eq : factored x e = P * (X - C (x r)) ^ e r :=
    (Finset.prod_erase_mul Finset.univ f (Finset.mem_univ r)).symm
  rw [eq, rootMultiplicity_mul_X_sub_C_pow hp, rootMultiplicity_eq_zero hr, zero_add]

/-- Count a subfamily of roots. The library uses multiplicity zero for
    the zero polynomial, so the bound needs no nonzero hypothesis. -/
theorem total_mult_le (x : Fin n → K) (hx : Function.Injective x) (P : K[X]) :
    total (fun r => P.rootMultiplicity (x r)) ≤ P.natDegree := by
  classical
  let S := Finset.univ.image x
  rw [total_as_sum]
  calc
    _ = ∑ a ∈ S, P.roots.count a := by
      rw [Finset.sum_image (hx.injOn)]
      simp only [count_roots]
    _ ≤ ∑ a ∈ S ∪ P.roots.toFinset, P.roots.count a :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = P.roots.card := Multiset.sum_count_eq_card (fun a ha =>
      Finset.mem_union_right S (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' P

/-- The degree bound is saturated on each divisor since it is saturated
    on the whole product and both degree and multiplicity are additive. -/
theorem degree_sum (x : Fin n → K) (hx : Function.Injective x) (e : Fin n → ℕ)
    (P : K[X]) (hp : P ∣ factored x e) :
    P.natDegree = total (fun r => P.rootMultiplicity (x r)) := by
  obtain ⟨Q, eq⟩ := hp
  have nz : P * Q ≠ 0 := eq ▸ factor_ne x e
  have deg : total e = P.natDegree + Q.natDegree := by
    rw [← factor_degree x, eq, natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
  have expand : e = fun r => P.rootMultiplicity (x r) + Q.rootMultiplicity (x r) := by
    funext r
    rw [← rootMultiplicity_mul nz, ← eq, factor_mult x hx e r]
  have add : total e = total (fun r => P.rootMultiplicity (x r)) +
      total (fun r => Q.rootMultiplicity (x r)) := by
    rw [expand, total_add]
  have p := total_mult_le x hx P
  have q := total_mult_le x hx Q
  omega

end Column119

#print axioms Column119.factor_ne
#print axioms Column119.factor_degree
#print axioms Column119.factor_mult
#print axioms Column119.total_mult_le
#print axioms Column119.degree_sum
