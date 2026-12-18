import Check119.Test

namespace Column119
open Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K]

/-- For the zero row, e replaces infinite order in minima bounded by e.
    Orders of nonzero rows are left unchanged. -/
def orderAt (e : ℕ) (x : K) (P : K[X]) :=
  if P = 0 then e else P.rootMultiplicity x

theorem dvd_pref_iff (H : K[X]) (F : ℕ → K[X]) (m : ℕ) (A : K[X]) :
    A ∣ prefGcd H F m ↔ A ∣ H ∧ ∀ i < m, A ∣ F i := by
  induction m with
  | zero => simp [prefGcd]
  | succ m ih =>
    rw [prefGcd, dvd_gcd_iff, ih]
    constructor
    · rintro ⟨⟨hH,hs⟩,hm⟩
      refine ⟨hH, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
      · rw [h]; exact hm
      · exact hs i h
    · rintro ⟨hH,hs⟩
      exact ⟨⟨hH,fun i hi => hs i (Nat.lt_succ_of_lt hi)⟩,hs m (Nat.lt_succ_self _)⟩

theorem pref_dvd (H : K[X]) (F : ℕ → K[X]) (m : ℕ) : prefGcd H F m ∣ H :=
  ((dvd_pref_iff H F m _).mp dvd_rfl).1

theorem pref_mult (H : K[X]) (hH : H ≠ 0) (F : ℕ → K[X]) (x : K)
    (e m z : ℕ) (hb : H.rootMultiplicity x ≤ e) :
    z ≤ (prefGcd H F m).rootMultiplicity x ↔
      z ≤ H.rootMultiplicity x ∧ ∀ i < m, z ≤ orderAt e x (F i) := by
  have hp := ne_zero_of_dvd_ne_zero hH (pref_dvd H F m)
  rw [le_rootMultiplicity_iff hp, dvd_pref_iff, ← le_rootMultiplicity_iff hH]
  constructor
  · rintro ⟨h,hs⟩
    refine ⟨h, ?_⟩
    intro i hi
    unfold orderAt
    split
    · exact h.trans hb
    · exact (le_rootMultiplicity_iff ‹F i ≠ 0›).mpr (hs i hi)
  · rintro ⟨h,hs⟩
    refine ⟨h, ?_⟩
    intro i hi
    by_cases hFi : F i = 0
    · rw [hFi]; exact dvd_zero _
    · apply (le_rootMultiplicity_iff hFi).mp
      simpa only [orderAt, if_neg hFi] using hs i hi

end
end Column119

#print axioms Column119.dvd_pref_iff
#print axioms Column119.pref_dvd
#print axioms Column119.pref_mult
