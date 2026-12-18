import Check119.ColumnDef
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Column119
open Polynomial Module

noncomputable section

variable {K : Type} [Field K] (H : K[X]) (hH : H ≠ 0)
    (l : List (AdjoinRoot H)) (hl : l.length = H.natDegree)

/-- Reindex the ordinary residue-class power basis by column slots.
    The reindexing preserves each numerical exponent. -/
def ascending : Basis (Fin l.length) K (AdjoinRoot H) :=
  (AdjoinRoot.powerBasis hH).basis.reindex (finCongr hl.symm)

theorem ascending_apply (i : Fin l.length) :
    ascending H hH l hl i = AdjoinRoot.root H ^ i.val := by
  rw [ascending, Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

/-- Columns are the supplied list, in order. Row i is the coefficient of X^i. -/
def matrixCols : Matrix (Fin l.length) (Fin l.length) K :=
  (ascending H hH l hl).toMatrix l.get

theorem matrixCols_apply (i j : Fin l.length) :
    matrixCols H hH l hl i j = (ascending H hH l hl).repr (l.get j) i :=
  Basis.toMatrix_apply _ _ _ _

def detCols : K := (matrixCols H hH l hl).det

theorem detCols_ne_iff : detCols H hH l hl ≠ 0 ↔ LI H l := by
  let e := ascending H hH l hl
  letI : FiniteDimensional K (AdjoinRoot H) := Module.Finite.of_basis e
  change e.det l.get ≠ 0 ↔ LinearIndependent K l.get
  rw [← isUnit_iff_ne_zero, ← e.is_basis_iff_det]
  exact ⟨And.left, fun h => ⟨h, h.span_eq_top_of_card_eq_finrank'
    (Module.finrank_eq_card_basis e).symm⟩⟩

theorem detCols_nil (h : ([] : List (AdjoinRoot H)).length = H.natDegree) :
    detCols H hH [] h = 1 :=
  Matrix.det_fin_zero


/-- A permutation has no effect on the linear-independence test. -/
private theorem transfer {l r : List (AdjoinRoot H)} (p : l.Perm r)
    (h : LI H l) : LI H r := by
  unfold LI at h ⊢
  have copies : ∀ i, ∃ j, r.get j = l.get i :=
    fun i => List.mem_iff_get.mp (p.mem_iff.mp (List.get_mem l i))
  choose f hf using copies
  have inj : Function.Injective f := by
    intro i j e
    exact h.injective ((hf i).symm.trans ((congrArg r.get e).trans (hf j)))
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, by simp [p.length_eq]⟩
  let e := Equiv.ofBijective f bij
  have eq : r.get ∘ e = l.get := funext hf
  apply (linearIndependent_equiv e).mp
  rw [eq]
  exact h

theorem li_perm {l r : List (AdjoinRoot H)} (p : l.Perm r) :
    LI H l ↔ LI H r :=
  ⟨transfer H p, transfer H p.symm⟩

/-- Input is the same newest-first block list as in cols. Here the output
    columns follow the paper's order, oldest block first, shifts increasing. -/
def paperCols : List (K[X] × ℕ) → List (AdjoinRoot H)
  | [] => []
  | (F,w) :: rest => paperCols rest ++ shifts H F w

theorem paperCols_perm (rows : List (K[X] × ℕ)) :
    (paperCols H rows).Perm (cols H rows) := by
  induction rows with
  | nil => exact .refl _
  | cons row rest ih =>
    obtain ⟨F,w⟩ := row
    rw [paperCols, cols]
    exact List.perm_append_comm.trans ((List.Perm.refl _).append ih)

/-- Nonvanishing in paper order iff LI in reverse block order.
    No equality of determinant signs is claimed. -/
theorem paperCols_ne_iff (rows : List (K[X] × ℕ))
    (hs : (paperCols H rows).length = H.natDegree) :
    detCols H hH (paperCols H rows) hs ≠ 0 ↔ LI H (cols H rows) :=
  (detCols_ne_iff H hH _ hs).trans (li_perm H (paperCols_perm H rows))

end
end Column119

#print axioms Column119.ascending_apply
#print axioms Column119.matrixCols_apply
#print axioms Column119.detCols_ne_iff
#print axioms Column119.detCols_nil
#print axioms Column119.paperCols_ne_iff
