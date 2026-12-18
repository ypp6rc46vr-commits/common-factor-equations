import Check119.Prefix
import Check119.Columns

namespace Column119
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type} [Field K] (H : K[X])

/-- The number of columns before the residue powers is n−q.
Rows in l include the final additional row, and are stored newest first. -/
def Square (l : List (K[X] × ℕ)) (q : ℕ) : Prop :=
  (cols H l).length + q = H.natDegree

def TrueIndices (l : List (K[X] × ℕ)) : Prop :=
  ∀ newer older, l = newer ++ older →
    (cols H older).length + (divisor H older).natDegree = H.natDegree

theorem true_iff (hH : H ≠ 0) (l : List (K[X] × ℕ)) :
    TrueIndices H l ↔ Exact H l := by
  induction l with
  | nil => simp [TrueIndices,Exact,List.append_eq_nil_iff,cols,divisor]
  | cons fw l ih =>
    obtain ⟨F,w⟩ := fw
    constructor
    · intro eq
      have prev : TrueIndices H l := by
        intro newer older h
        exact eq ((F,w)::newer) older (by rw [h,List.cons_append])
      have e := eq [] ((F,w)::l) rfl
      have p := prev [] l rfl
      rw [cols,List.length_append,shifts,List.length_ofFn] at e
      exact ⟨ih.mp prev,by omega⟩
    · intro he newer older h
      cases newer with
      | nil =>
        rw [List.nil_append] at h
        subst older
        exact exact_width H hH _ he
      | cons head tail =>
        rw [List.cons_append,List.cons.injEq] at h
        exact ih.mpr he.1 tail older h.2

theorem exact_final (hH : H ≠ 0) (l : List (K[X] × ℕ)) (q : ℕ)
    (sq : Square H l q) (eq : TrueIndices H l) :
    Exact H ((1,q)::l) := by
  have hq := eq [] l rfl
  have hone : (divisor H ((1,q)::l)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by
      simpa using natDegree_le_of_dvd
        (show divisor H ((1,q)::l) ∣ 1 from gcd_dvd_right _ _) one_ne_zero)
  unfold Square at sq
  rw [Exact,hone]
  exact ⟨(true_iff H hH l).mp eq,by omega⟩

theorem independent_true (hH : H ≠ 0) (l : List (K[X] × ℕ)) (q : ℕ)
    (sq : Square H l q) (eq : TrueIndices H l) :
    LI H (cols H ((1,q)::l)) :=
  exact_li H hH _ (exact_final H hH l q sq eq)

theorem necessary (hH : H ≠ 0) (l : List (K[X] × ℕ)) (q : ℕ)
    (sq : Square H l q) (li : LI H (cols H ((1,q)::l))) :
    (divisor H l).natDegree ≤ q ∧
    ∀ newer older, l = newer ++ older →
      (divisor H older).natDegree ≤ H.natDegree - (cols H older).length := by
  rw [cols] at li
  have hi := tail_li H _ _ li
  constructor
  · have := width_bound H hH l hi
    unfold Square at sq
    omega
  · intro newer older h
    subst l
    have := prefix_bound H hH newer older hi
    omega

end
end Column119
