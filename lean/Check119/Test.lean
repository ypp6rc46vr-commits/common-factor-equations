import Check119.Indices
import Check119.Det

namespace Column119
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type} [Field K] (H : K[X]) (hH : H ≠ 0)
    (F : ℕ → K[X]) (v : ℕ → ℕ)

def steps : ℕ → List (K[X] × ℕ)
  | 0 => []
  | i+1 => (F i,v i - v (i+1)) :: steps i

def prefGcd : ℕ → K[X]
  | 0 => H
  | i+1 => GCDMonoid.gcd (prefGcd i) (F i)

theorem degree_at (i : ℕ) : divisor H (steps F v i) = prefGcd H F i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [steps,divisor,prefGcd,ih]

theorem slots (m : ℕ) (hz : v 0 = H.natDegree) (hm : ∀ i < m, v (i+1) ≤ v i) :
    Square H (steps F v m) (v m) := by
  induction m with
  | zero => simp [Square,steps,cols,hz]
  | succ i ih =>
    have h := ih (fun j hj => hm j (by omega))
    unfold Square at h ⊢
    rw [steps,cols,List.length_append,shifts,List.length_ofFn]
    have := hm i (by omega)
    omega

theorem square_columns (m : ℕ) (hz : v 0 = H.natDegree) (hm : ∀ i < m, v (i+1) ≤ v i) :
    (paperCols H ((1,v m)::steps F v m)).length = H.natDegree := by
  rw [(paperCols_perm H _).length_eq,cols,List.length_append,shifts,List.length_ofFn,Nat.add_comm]
  exact slots H F v m hz hm

def D (m : ℕ) (hz : v 0 = H.natDegree) (hm : ∀ i < m, v (i+1) ≤ v i) : K :=
  detCols H hH _ (square_columns H F v m hz hm)

theorem early_li (m : ℕ) (li : LI H (cols H (steps F v m))) (i : ℕ) (hi : i ≤ m) :
    LI H (cols H (steps F v i)) := by
  induction m with
  | zero => simpa [show i = 0 by omega] using li
  | succ m ih =>
    by_cases e : i = m+1
    · rw [e]; exact li
    rw [steps,cols] at li
    exact ih (tail_li H _ _ li) (by omega)

theorem column_lower (m : ℕ) (hz : v 0 = H.natDegree) (hm : ∀ i < m, v (i+1) ≤ v i)
    (live : D H hH F v m hz hm ≠ 0) :
    ∀ i ≤ m, (prefGcd H F i).natDegree ≤ v i := by
  have li := (paperCols_ne_iff H hH _ (square_columns H F v m hz hm)).mp live
  rw [cols] at li
  intro i hi
  have h := width_bound H hH _ (early_li H F v m (tail_li H _ _ li) i hi)
  have hs := slots H F v i hz (fun j hj => hm j (by omega))
  unfold Square at hs
  rw [degree_at] at h
  omega

theorem column_true (m : ℕ) (hz : v 0 = H.natDegree) (hm : ∀ i < m, v (i+1) ≤ v i)
    (eq : ∀ i ≤ m, (prefGcd H F i).natDegree = v i) :
    D H hH F v m hz hm ≠ 0 := by
  apply (paperCols_ne_iff H hH _ (square_columns H F v m hz hm)).mpr
  apply independent_true H hH _ _ (slots H F v m hz hm)
  apply (true_iff H hH _).mpr
  suffices ∀ i ≤ m, Exact H (steps F v i) from this m le_rfl
  intro i
  induction i with
  | zero => intro _; exact True.intro
  | succ i ih =>
    intro hi
    rw [steps,Exact]
    refine ⟨ih (by omega),?_⟩
    change _ = (divisor H (steps F v i)).natDegree - (divisor H (steps F v (i+1))).natDegree
    rw [degree_at,degree_at,eq _ hi,eq _ (by omega)]

end
end Column119
