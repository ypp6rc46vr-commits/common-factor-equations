import Check119.Common
import Check119.Test

namespace Column119
open Polynomial Common119 Common119.Input
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {n t p : ℕ} (x : Input n t p)

def idx (u : Term n t p) (j : Fin (n+1)) : ℕ → ℕ
  | 0 => inside u.g x.e j
  | i+1 => if hi : i < t then u.v ⟨i,hi⟩ j else u.q j

theorem mono (u : Term n t p) (j : Fin (n+1)) (h : x.Chain u j) :
    ∀ i < t+1, idx x u j (i+1) ≤ idx x u j i := by
  intro i hi
  cases i with
  | zero =>
    rw [idx,idx]
    split
    · exact (h.2.1 _).2
    · exact h.1
  | succ i =>
    rw [idx,idx,dif_pos (show i < t by omega)]
    split
    · exact h.2.2 _ _ (by simp)
    · exact (h.2.1 _).1

structure Data (K : Type) [Field K] (n t p : ℕ) where
  H : Shape n p → Fin (n+1) → K[X]
  nz : ∀ a j, H a j ≠ 0
  F : Shape n p → Fin (n+1) → ℕ → K[X]

variable (R : Data K n t p)

def Realizes : Prop :=
  ∀ a j i, i ≤ t+1 →
    (prefGcd (R.H a j) (R.F a j) i).natDegree = idx x (x.exactTerm a) j i

def nonzeroTerm (u : Term n t p) (j : Fin (n+1)) : Prop :=
  ∃ (hz : idx x u j 0 = (R.H u.toShape j).natDegree)
    (hm : ∀ i < t+1, idx x u j (i+1) ≤ idx x u j i),
    D _ (R.nz u.toShape j) (R.F u.toShape j) (idx x u j) (t+1) hz hm ≠ 0

theorem test (real : Realizes x R) : x.ColumnTest (nonzeroTerm x R) where
  lower := by
    rintro u j _ ⟨hz,hm,live⟩
    have lo := column_lower _ (R.nz _ _) _ _ _ hz hm live
    constructor
    · have h := lo (t+1) le_rfl
      rw [real _ _ _ le_rfl,idx,idx,dif_neg (lt_irrefl t),dif_neg (lt_irrefl t)] at h
      exact h
    · intro i
      have h := lo (i.val+1) (by omega)
      rw [real _ _ _ (by omega),idx,idx,dif_pos i.isLt,dif_pos i.isLt] at h
      exact h
  at_true := by
    intro a j
    have hz : idx x (x.exactTerm a) j 0 = (R.H a j).natDegree := (real a j 0 (by omega)).symm
    have hm := mono x _ _ (x.exact_chain a j)
    exact ⟨hz,hm,column_true _ (R.nz a j) _ _ _ hz hm (real a j)⟩

theorem determinant_selection (real : Realizes x R) :
    (x.k ≤ x.delta → ∀ u, ¬ x.Live (nonzeroTerm x R) u) ∧
    (x.delta < x.k →
      ∃ w, x.Live (nonzeroTerm x R) w ∧ ∀ u, x.Live (nonzeroTerm x R) u →
        u = w ∨ x.weight w < x.weight u) :=
  x.selection (test x R real)
end
end Column119
