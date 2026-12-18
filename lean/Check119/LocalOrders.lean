import Check119.Bridge
import Check119.Mult

namespace Column119
open Polynomial Common119 Common119.Input
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {n t p : ℕ}

structure System (K : Type) [Field K] (n t p : ℕ) where
  root : Fin n → K
  inj : Function.Injective root
  e : Fin n → ℕ
  positive : ∀ r, 0 < e r
  L : Fin t → K[X]
  last : Fin (p+1) → K[X]
  b : Fin t → ℕ
  sorted : ∀ i j, i ≤ j → b i ≤ b j
  short : ∀ i, L i = 0 ∨ (L i).natDegree < b i
  s : ℕ
  k : ℕ
  enough : n ≤ s

namespace System
variable (P : System K n t p)

def ord (F : K[X]) (r : Fin n) := orderAt (P.e r) (P.root r) F

def blockRows (a : Shape n p) (j : Fin (n+1)) (i : ℕ) :=
  if h : i < t then P.L ⟨i,h⟩ else P.last (Fin.cases 0 a.c j)

def allRows (i : ℕ) :=
  if h : i < t then P.L ⟨i,h⟩ else
    if h' : i-t < p+1 then P.last ⟨i-t,h'⟩ else 0

theorem label_eq (a : Shape n p) (j : Fin (n+1)) (r : Fin n) (h : a.g r = j) :
    Fin.cases (motive := fun _ => Fin (p+1)) 0 a.c j = a.c r := by
  cases j using Fin.cases with
  | zero =>
    simpa using (Fin.ext ((a.pool r).mp h)).symm
  | succ i => exact (a.rep r i h).2

def blockE (a : Shape n p) (j : Fin (n+1)) (r : Fin n) :=
  if a.g r = j then P.e r else 0

def table (degree : ∀ i, P.ord (P.L i) = P.e ∨ total (P.ord (P.L i)) < P.b i) :
    Orders n t p where
  e := P.e
  b := P.b
  row i := P.ord (P.L i)
  last c := P.ord (P.last c)
  k := P.k
  s := P.s
  sorted := P.sorted
  roots := P.enough
  rowDegree := degree

variable (deg : ∀ i, P.ord (P.L i) = P.e ∨ total (P.ord (P.L i)) < P.b i)

theorem block_pref (a : Shape n p) (j : Fin (n+1)) (r : Fin n) (i : Fin t) (z : ℕ) :
    (z ≤ P.blockE a j r ∧ ∀ h < i.val+1, z ≤ P.ord (P.blockRows a j h) r) ↔
    z ≤ (if a.g r = j then (P.table deg).pref i r else 0) := by
  unfold blockE
  by_cases e : a.g r = j
  · rw [if_pos e,if_pos e,Orders.le_pref]
    constructor
    · rintro ⟨he,H⟩
      refine ⟨he,fun l hl => ?_⟩
      have h := H l.val (by omega)
      simpa [blockRows,l.isLt,table] using h
    · rintro ⟨he,H⟩
      refine ⟨he,fun h hl => ?_⟩
      have lt : h < t := by omega
      simpa [blockRows,lt,table] using H ⟨h,lt⟩ (by change h ≤ i.val; omega)
  · rw [if_neg e,if_neg e]
    exact ⟨And.left,fun h => ⟨h, fun _ _ => h.trans (Nat.zero_le _)⟩⟩

theorem block_final (a : Shape n p) (j : Fin (n+1)) (r : Fin n) (z : ℕ) :
    (z ≤ P.blockE a j r ∧ ∀ h < t+1, z ≤ P.ord (P.blockRows a j h) r) ↔
    z ≤ (if a.g r = j then (P.table deg).nu r (a.c r) else 0) := by
  unfold blockE
  by_cases e : a.g r = j
  · rw [if_pos e,if_pos e,Orders.le_nu]
    constructor
    · rintro ⟨he,H⟩
      refine ⟨⟨he,?_⟩,fun l => ?_⟩
      · simpa [blockRows,table,label_eq a j r e] using H t (by omega)
      · simpa [blockRows,table,l.isLt] using H l.val (by omega)
    · rintro ⟨⟨he,hc⟩,H⟩
      refine ⟨he,fun h hl => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with eq | lt
      · subst h
        simpa [blockRows,table,label_eq a j r e] using hc
      · simpa [blockRows,table,lt] using H ⟨h,lt⟩
  · rw [if_neg e,if_neg e]
    exact ⟨And.left,fun h => ⟨h, fun _ _ => h.trans (Nat.zero_le _)⟩⟩

theorem global_orders (r : Fin n) (z : ℕ) :
    (z ≤ P.e r ∧ ∀ h < t+(p+1), z ≤ P.ord (P.allRows h) r) ↔
      z ≤ (P.table deg).gcdOrder r := by
  rw [Orders.gcdOrder,le_meetRows,le_meetRows]
  constructor
  · rintro ⟨he,H⟩
    refine ⟨⟨he,fun l => ?_⟩,fun c => ?_⟩
    · simpa [allRows,table,l.isLt] using H l.val (by omega)
    · simpa [allRows,table,c.isLt] using H (t+c.val) (by omega)
  · rintro ⟨⟨he,H⟩,C⟩
    refine ⟨he,fun h hh => ?_⟩
    by_cases lt : h < t
    · simpa [allRows,table,lt] using H ⟨h,lt⟩
    · have h' : h-t < p+1 := by omega
      simpa [allRows,table,lt,h'] using C ⟨h-t,h'⟩

end System
end
end Column119
