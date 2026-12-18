import Check119.LocalOrders
import Check119.Roots

namespace Column119.System
open Polynomial Common119 Common119.Input
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {n t p : ℕ} (P : System K n t p)

theorem degree (i : Fin t) : P.ord (P.L i) = P.e ∨ total (P.ord (P.L i)) < P.b i := by
  by_cases h : P.L i = 0
  · left
    funext r
    simp [ord,orderAt,h]
  · right
    have bound := (total_mult_le P.root P.inj (P.L i)).trans_lt ((P.short i).resolve_left h)
    rw [show P.ord (P.L i) = (fun r => (P.L i).rootMultiplicity (P.root r)) by
      funext r; simp [ord,orderAt,h]]
    exact bound

def blocks : Data K n t p where
  H a j := factored P.root (P.blockE a j)
  nz _ _ := factor_ne _ _
  F := P.blockRows

def data := (P.table P.degree).input

theorem count_local (E : Fin n → ℕ) (le : ∀ r, E r ≤ P.e r)
    (F : ℕ → K[X]) (m : ℕ) (a : Fin n → ℕ)
    (matchOrder : ∀ r z, (z ≤ E r ∧ ∀ i < m, z ≤ P.ord (F i) r) ↔ z ≤ a r) :
    (prefGcd (factored P.root E) F m).natDegree = total a := by
  rw [degree_sum P.root P.inj E _ (pref_dvd _ _ _)]
  apply congrArg total
  funext r
  have h := factor_mult P.root P.inj E r
  have eq (z : ℕ) :
      z ≤ (prefGcd (factored P.root E) F m).rootMultiplicity (P.root r) ↔ z ≤ a r := by
    rw [pref_mult _ (factor_ne _ _) _ _ (P.e r) _ _ (h.le.trans (le r)),h]
    exact matchOrder r z
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

theorem realize : Realizes P.data P.blocks := by
  intro a j i hi
  have le (r) : P.blockE a j r ≤ P.e r := by unfold blockE; split <;> simp
  cases i with
  | zero => exact factor_degree P.root (P.blockE a j)
  | succ i =>
    rw [idx]
    split
    · next h =>
      exact P.count_local (P.blockE a j) le (P.blockRows a j) (i+1) _
        (fun r => P.block_pref P.degree a j r ⟨i,h⟩)
    · next h =>
      have : i = t := by omega
      subst i
      exact P.count_local (P.blockE a j) le (P.blockRows a j) (t+1) _
        (fun r => P.block_final P.degree a j r)

def globalGcd := prefGcd (factored P.root P.e) P.allRows (t+(p+1))

theorem delta_degree : P.globalGcd.natDegree = P.data.delta := by
  rw [data,Orders.delta_eq]
  exact P.count_local P.e (fun _ => le_rfl) P.allRows _ _ (P.global_orders P.degree)

theorem divisor_iff (Q : K[X]) :
    Q ∣ P.globalGcd ↔ Q ∣ factored P.root P.e ∧ (∀ i, Q ∣ P.L i) ∧ (∀ c, Q ∣ P.last c) := by
  rw [globalGcd,dvd_pref_iff]
  constructor
  · rintro ⟨h,H⟩
    refine ⟨h,fun i => ?_,fun c => ?_⟩
    · simpa [allRows,i.isLt] using H i.val (by omega)
    · simpa [allRows,c.isLt] using H (t+c.val) (by omega)
  · rintro ⟨h,H,C⟩
    refine ⟨h,fun i hi => ?_⟩
    by_cases lt : i < t
    · simpa [allRows,lt] using H ⟨i,lt⟩
    · have h' : i-t < p+1 := by omega
      simpa [allRows,lt,h'] using C ⟨i-t,h'⟩

def survives (u : Term n t p) := P.data.Live (nonzeroTerm P.data P.blocks) u

/-- The selection conclusion on equal-root blocks, with no determinant or
degree oracle. The modulus is supplied by its distinct roots and multiplicities. -/
theorem selection :
    (P.k ≤ P.globalGcd.natDegree → ∀ u, ¬ P.survives u) ∧
    (P.globalGcd.natDegree < P.k →
      ∃ w, P.survives w ∧ ∀ u, P.survives u →
        u = w ∨ P.data.weight w < P.data.weight u) := by
  rw [P.delta_degree]
  exact determinant_selection _ _ P.realize

end
end Column119.System
