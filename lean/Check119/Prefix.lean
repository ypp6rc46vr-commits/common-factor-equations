import Check119.ColumnDef
import Mathlib.LinearAlgebra.Matrix.Rank

namespace Column119
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type} [Field K] (H : K[X])

theorem divisor_modulus (l : List (K[X] × ℕ)) : divisor H l ∣ H := by
  induction l with
  | nil => exact dvd_refl H
  | cons fw _ ih =>
    rcases fw with ⟨F,w⟩
    exact dvd_trans (gcd_dvd_left _ _) ih

theorem get_repr (l : List (K[X] × ℕ)) :
    ∀ z ∈ cols H l, ∃ p : K[X], AdjoinRoot.mk H p = z ∧ divisor H l ∣ p := by
  induction l with
  | nil => simp [cols]
  | cons fw l ih =>
    obtain ⟨F,w⟩ := fw
    intro z hz
    rw [cols,List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact ⟨_,rfl,dvd_mul_of_dvd_right (gcd_dvd_right _ _) _⟩
    · obtain ⟨p,hp,hg⟩ := ih z hz
      exact ⟨p,hp,dvd_trans (gcd_dvd_left _ _) hg⟩

theorem reduce_mk (D : K[X]) (hD : D ∣ H) (P : K[X]) :
    AdjoinRoot.algHomOfDvd H D hD (AdjoinRoot.mk H P) = AdjoinRoot.mk D P := by
  rw [AdjoinRoot.algHomOfDvd,AdjoinRoot.liftHom_mk,AdjoinRoot.aeval_eq]

theorem width_bound (hH : H ≠ 0) (l : List (K[X] × ℕ)) (li : LI H (cols H l)) :
    (cols H l).length + (divisor H l).natDegree ≤ H.natDegree := by
  let D := divisor H l
  have hD : D ∣ H := divisor_modulus H l
  have nz : D ≠ 0 := ne_zero_of_dvd_ne_zero hH hD
  let T := (AdjoinRoot.algHomOfDvd H D hD).toLinearMap
  have surj : Function.Surjective T := by
    intro z
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
    exact ⟨AdjoinRoot.mk H p,reduce_mk H D hD p⟩
  have ker (i : Fin (cols H l).length) : (cols H l).get i ∈ LinearMap.ker T := by
    obtain ⟨p,hp,hg⟩ := get_repr H l _ (List.get_mem _ i)
    rw [← hp,LinearMap.mem_ker]
    exact (reduce_mk H D hD p).trans (AdjoinRoot.mk_eq_zero.mpr hg)
  let v : Fin (cols H l).length → LinearMap.ker T :=
    fun i => ⟨(cols H l).get i,ker i⟩
  have lv : LinearIndependent K v := LinearIndependent.of_comp (LinearMap.ker T).subtype li
  letI : Module.Finite K (AdjoinRoot H) := Module.Finite.of_basis (AdjoinRoot.powerBasis hH).basis
  have line := lv.fintype_card_le_finrank
  rw [Fintype.card_fin] at line
  have dim := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,
      (AdjoinRoot.powerBasis nz).finrank,(AdjoinRoot.powerBasis hH).finrank,
      AdjoinRoot.powerBasis_dim,AdjoinRoot.powerBasis_dim] at dim
  change (cols H l).length + D.natDegree ≤ H.natDegree
  omega

theorem tail_li (a b : List (AdjoinRoot H)) (h : LI H (a ++ b)) : LI H b := by
  let f : Fin b.length → Fin (a ++ b).length :=
    fun i => ⟨a.length + i.val,by simp⟩
  have hinj : Function.Injective f := by
    intro i j e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have eq : (a ++ b).get ∘ f = b.get := by
    funext i
    simp [f,List.get_eq_getElem,List.getElem_append_right]
  unfold LI at *
  rw [← eq]
  exact h.comp f hinj

theorem prefix_bound (hH : H ≠ 0) (new old : List (K[X] × ℕ))
    (li : LI H (cols H (new ++ old))) :
    (cols H old).length + (divisor H old).natDegree ≤ H.natDegree := by
  induction new with
  | nil => exact width_bound H hH old li
  | cons fw new ih =>
    obtain ⟨F,w⟩ := fw
    rw [List.cons_append,cols] at li
    exact ih (tail_li H _ _ li)

theorem exact_width (hH : H ≠ 0) (l : List (K[X] × ℕ)) (he : Exact H l) :
    (cols H l).length + (divisor H l).natDegree = H.natDegree := by
  induction l with
  | nil => simp [cols,divisor]
  | cons fw l ih =>
    obtain ⟨F,w⟩ := fw
    rw [Exact] at he
    have eq := ih he.1
    have h : divisor H ((F,w)::l) ∣ divisor H l := gcd_dvd_left _ _
    have le := natDegree_le_of_dvd h (ne_zero_of_dvd_ne_zero hH (divisor_modulus H l))
    rw [cols,List.length_append,shifts,List.length_ofFn]
    have := he.2
    omega

end
end Column119
