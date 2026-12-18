import Std

/-!
Selection in math_109/review.tex §§3–4, after equal roots are kept together.
No field assumptions enter this part. Determinant facts are explicit in ColumnTest.
-/
namespace Common119

variable {n t p : Nat}

def total : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m+1, f => f 0 + total (m := m) (fun i => f i.succ)

theorem total_mono {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem total_exact {f g : Fin n → Nat}
    (h : ∀ i, f i ≤ g i) (he : total f = total g) (i : Fin n) : f i = g i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have h0 := h 0
    have ht : ∀ j : Fin n, f j.succ ≤ g j.succ := fun j => h _
    have ht' := total_mono ht
    rw [total, total] at he
    cases i using Fin.cases with
    | zero => omega
    | succ j => exact ih ht (by omega) j

theorem total_add (f g : Fin n → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem total_scale (a : Nat) (f : Fin n → Nat) :
    total (fun i => a * f i) = a * total f := by
  induction n with
  | zero => exact (Nat.mul_zero _).symm
  | succ n ih =>
    simp only [total, Nat.mul_add, ih]

theorem total_const (a : Nat) : total (fun _ : Fin n => a) = a*n := by
  induction n with
  | zero => exact (Nat.mul_zero _).symm
  | succ n ih => rw [total, Nat.mul_succ, ih, Nat.add_comm]

theorem total_unique (r : Fin n) (a : Nat) :
    total (fun i => if r = i then a else 0) = a := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    cases r using Fin.cases with
    | zero => simp only [total, if_true, Ne.symm (Fin.succ_ne_zero _),
        if_false, total_const, Nat.zero_mul, Nat.add_zero]
    | succ j => rw [total]; simpa [Fin.succ_ne_zero] using ih j

theorem total_swap {m : Nat} (f : Fin n → Fin m → Nat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction n with
  | zero => simp only [total, total_const, Nat.zero_mul]
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => f i.succ), total_add]

def inside (g : Fin n → Fin (n+1)) (w : Fin n → Nat) (j : Fin (n+1)) :=
  total (fun r => if g r = j then w r else 0)

theorem inside_total (g : Fin n → Fin (n+1)) (w : Fin n → Nat) :
    total (inside g w) = total w := by
  unfold inside
  rw [total_swap (fun j r => if g r = j then w r else 0)]
  simp only [total_unique]

theorem inside_mono {g : Fin n → Fin (n+1)} {v w : Fin n → Nat}
    (h : ∀ i, v i ≤ w i) (j : Fin (n+1)) : inside g v j ≤ inside g w j := by
  apply total_mono
  intro r
  split
  · exact h r
  · exact Nat.le_refl _

theorem minimum (f : Fin (p+1) → Nat) : ∃ c, ∀ a, f c ≤ f a := by
  induction p with
  | zero =>
    exact ⟨0, fun a => by have : a = 0 := by omega
                          rw [this]; exact Nat.le_refl _⟩
  | succ p ih =>
    obtain ⟨c,h⟩ := ih (fun a => f a.succ)
    by_cases hc : f 0 ≤ f c.succ
    · refine ⟨0, ?_⟩
      intro a
      cases a using Fin.cases with
      | zero => exact Nat.le_refl _
      | succ j => exact Nat.le_trans hc (h j)
    · refine ⟨c.succ, ?_⟩
      intro a
      cases a using Fin.cases with
      | zero => exact Nat.le_of_not_ge hc
      | succ j => exact h j

/-- Distinct roots r, prefix rows i, and scores a = 0 (B) through p.
    All orders may be truncated at e. A zero row has order e at each r. -/
structure Input (n t p : Nat) where
  e : Fin n → Nat
  b : Fin t → Nat
  row : Fin t → Fin n → Nat
  pref : Fin t → Fin n → Nat
  nu : Fin n → Fin (p+1) → Nat
  s : Nat
  k : Nat
  roots : n ≤ s
  sorted : ∀ i j, i ≤ j → b i ≤ b j
  rowDegree : ∀ j, row j = e ∨ total (row j) < b j
  pref_le : ∀ i r, pref i r ≤ e r
  pref_row : ∀ i j, j ≤ i → ∀ r, pref i r ≤ row j r
  pref_full : ∀ i, (∀ j, j ≤ i → row j = e) → pref i = e
  pref_mono : ∀ i j, i ≤ j → ∀ r, pref j r ≤ pref i r
  final_le : ∀ r a, nu r a ≤ e r
  final_pref : ∀ i r a, nu r a ≤ pref i r

namespace Input

variable (x : Input n t p)

theorem dichotomy (i : Fin t) : total (x.pref i) < x.b i ∨ total (x.pref i) = total x.e := by
  by_cases h : ∀ j, j ≤ i → x.row j = x.e
  · exact Or.inr (congrArg total (x.pref_full i h))
  · apply Or.inl
    apply Classical.byContradiction
    intro bad
    apply h
    intro j hj
    rcases x.rowDegree j with eq|lt
    · exact eq
    · have h₁ := x.sorted j i hj
      have h₂ := total_mono (x.pref_row i j hj)
      omega

def cost (r : Fin n) (a : Fin (p+1)) := (p+1) * x.nu r a + (p - a.val)
noncomputable def best (r : Fin n) := Classical.choose (minimum (x.cost r))

theorem best_ineq (r : Fin n) (a : Fin (p+1)) :
    (p+1)*x.nu r (x.best r) + a.val ≤ (p+1)*x.nu r a + (x.best r).val := by
  have h : x.cost r (x.best r) ≤ x.cost r a := Classical.choose_spec (minimum (x.cost r)) a
  unfold cost at h
  omega

theorem best_min (r : Fin n) (a : Fin (p+1)) : x.nu r (x.best r) ≤ x.nu r a := by
  have h := x.best_ineq r a
  apply Classical.byContradiction
  intro bad
  have hh := Nat.mul_le_mul_left (p+1) (show x.nu r a + 1 ≤ x.nu r (x.best r) by omega)
  rw [Nat.mul_succ] at hh
  omega

theorem best_unique (r : Fin n) (a : Fin (p+1))
    (he : (p+1)*x.nu r (x.best r) + a.val = (p+1)*x.nu r a + (x.best r).val) :
    a = x.best r := by
  have lo := x.best_min r a
  by_cases h : x.nu r (x.best r) = x.nu r a
  · rw [h] at he; omega
  · have hh := Nat.mul_le_mul_left (p+1) (show x.nu r (x.best r) + 1 ≤ x.nu r a by omega)
    rw [Nat.mul_succ] at hh
    omega

noncomputable def delta := total (fun r => x.nu r (x.best r))

/-- g = 0 pools B. A group represented by r has number r.succ.
    No restriction on which root in each block represents it. -/
structure Shape (n p : Nat) where
  g : Fin n → Fin (n+1)
  c : Fin n → Fin (p+1)
  pool : ∀ r, g r = 0 ↔ (c r).val = 0
  rep : ∀ r i, g r = i.succ → g i = i.succ ∧ c i = c r

noncomputable def chosen : Shape n p where
  g r := if (x.best r).val = 0 then 0 else r.succ
  c := x.best
  pool r := by split <;> simp_all [Fin.succ_ne_zero]
  rep r i h := by
    split at h
    · exact (Fin.succ_ne_zero i h.symm).elim
    · have : r = i := Fin.succ_inj.mp h
      subst i
      simp_all

structure Term (n t p : Nat) extends Shape n p where
  q : Fin (n+1) → Nat
  v : Fin t → Fin (n+1) → Nat

def exactTerm (a : Shape n p) : Term n t p where
  toShape := a
  q := inside a.g (fun r => x.nu r (a.c r))
  v i := inside a.g (x.pref i)

def Chain (u : Term n t p) (j : Fin (n+1)) : Prop :=
  u.q j ≤ inside u.g x.e j ∧
  (∀ i, u.q j ≤ u.v i j ∧ u.v i j ≤ inside u.g x.e j) ∧
  (∀ i l, i ≤ l → u.v l j ≤ u.v i j)

theorem exact_chain (a : Shape n p) (j) : x.Chain (x.exactTerm a) j := by
  refine ⟨inside_mono (fun r => x.final_le r (a.c r)) _, ?_, ?_⟩
  · intro i
    exact ⟨inside_mono (fun r => x.final_pref i r (a.c r)) _, inside_mono (x.pref_le i) _⟩
  · intro i l h
    exact inside_mono (x.pref_mono i l h) _

/-- The only input from determinants. D u j says block j has nonzero
    determinant (including the empty determinant). -/
structure ColumnTest (D : Term n t p → Fin (n+1) → Prop) : Prop where
  lower : ∀ u j, x.Chain u j → D u j →
    (x.exactTerm u.toShape).q j ≤ u.q j ∧
    ∀ i, (x.exactTerm u.toShape).v i j ≤ u.v i j
  at_true : ∀ a j, D (x.exactTerm a) j

variable {D : Term n t p → Fin (n+1) → Prop}

def Live (D : Term n t p → Fin (n+1) → Prop) (u : Term n t p) : Prop :=
  total u.q < x.k ∧ ∀ j, x.Chain u j ∧ D u j

theorem exact_q (a : Shape n p) :
    total (x.exactTerm a).q = total (fun r => x.nu r (a.c r)) := inside_total _ _

theorem exact_v (a : Shape n p) (i) :
    total ((x.exactTerm a).v i) = total (x.pref i) := inside_total _ _

theorem exact_delta : total (x.exactTerm x.chosen).q = x.delta := x.exact_q _

theorem exists_iff (test : x.ColumnTest D) : (∃ u, x.Live D u) ↔ x.delta < x.k := by
  constructor
  · rintro ⟨u,h,ok⟩
    have lo := total_mono (fun j => (test.lower u j (ok j).1 (ok j).2).1)
    rw [x.exact_q] at lo
    exact Nat.lt_of_le_of_lt (Nat.le_trans (total_mono (fun r => x.best_min r (u.c r))) lo) h
  · intro h
    exact ⟨_, x.exact_delta.symm ▸ h, fun j => ⟨x.exact_chain _ j, test.at_true _ j⟩⟩

def paid (a : Shape n p) (r : Fin n) : Nat :=
  if a.g r = r.succ then (a.c r).val else 0

theorem paid_le (a : Shape n p) (r : Fin n) : paid a r ≤ (a.c r).val := by
  unfold paid
  split <;> omega

theorem paid_chosen (r : Fin n) : paid x.chosen r = (x.best r).val := by
  unfold paid chosen
  by_cases h : (x.best r).val = 0 <;> simp [h]

theorem shape_unique (a : Shape n p) (hc : ∀ r, a.c r = x.best r)
    (hp : ∀ r, paid a r = (a.c r).val) : a = x.chosen := by
  have hg : a.g = x.chosen.g := by
    funext r
    change a.g r = if (x.best r).val = 0 then 0 else r.succ
    rw [← hc]
    split
    · exact (a.pool r).mpr ‹_›
    · have hr := hp r
      unfold paid at hr
      split at hr
      · assumption
      · omega
  have hlabel : a.c = x.chosen.c := funext hc
  cases a
  simp_all [chosen]

def caps (u : Term n t p) (i : Fin t) := min (total (u.v i)) (x.b i)
def floorCap (i : Fin t) := min (total (x.pref i)) (x.b i)

theorem exact_caps (a : Shape n p) :
    x.caps (x.exactTerm a) = x.floorCap := by
  funext i
  simp only [caps, floorCap, exact_v]

theorem caps_rigid (test : x.ColumnTest D) {u} (h : x.Live D u) :
    total x.floorCap ≤ total (x.caps u) ∧
    (total x.floorCap = total (x.caps u) → u.v = (x.exactTerm u.toShape).v) := by
  have order (i j) := (test.lower u j (h.2 j).1 (h.2 j).2).2 i
  have lo (i) : total (x.pref i) ≤ total (u.v i) := by
    rw [← x.exact_v u.toShape i]
    exact total_mono (order i)
  have cap (i) : x.floorCap i ≤ x.caps u i := by
    have := lo i
    unfold floorCap caps
    omega
  refine ⟨total_mono cap, ?_⟩
  intro eq
  funext i j
  refine (total_exact (order i) ?_ j).symm
  rw [exact_v]
  have hi := total_mono (fun l => ((h.2 l).1.2.1 i).2)
  rw [inside_total] at hi
  have hcap := total_exact cap eq i
  unfold floorCap caps at hcap
  have := lo i
  rcases x.dichotomy i with lt|full <;> omega

def weight (u : Term n t p) :=
  p*x.s + (p+1) * total u.q - total (paid u.toShape) + total (x.caps u)

theorem discount_bound (a : Shape n p) : total (paid a) ≤ p*x.s := by
  have lo : total (paid a) ≤ total (fun _ : Fin n => p) :=
    total_mono (fun r => Nat.le_trans (paid_le a r) (Nat.le_of_lt_succ (a.c r).isLt))
  rw [total_const] at lo
  exact Nat.le_trans lo (Nat.mul_le_mul_left p x.roots)

theorem weight_bound {u} (h : x.Live D u) :
    x.weight u < x.k + p*(x.k+x.s-1) + total x.b := by
  have cap : total (x.caps u) ≤ total x.b :=
    total_mono (fun i => Nat.min_le_right _ _)
  have hk := h.1
  have hn := Nat.mul_le_mul_left p (show x.s + total u.q ≤ x.k+x.s-1 by omega)
  rw [Nat.mul_add] at hn
  unfold weight
  rw [Nat.succ_mul]
  omega

theorem scores_rigid (a : Shape n p) :
    (p+1)*x.delta + total (paid a) ≤
      (p+1)*total (x.exactTerm a).q + total (paid x.chosen) ∧
    ((p+1)*x.delta + total (paid a) =
      (p+1)*total (x.exactTerm a).q + total (paid x.chosen) → a = x.chosen) := by
  rw [exact_q]
  unfold delta
  rw [← total_scale, ← total_scale, ← total_add, ← total_add]
  have h (r) : (p+1)*x.nu r (x.best r) + paid a r ≤
      (p+1)*x.nu r (a.c r) + paid x.chosen r := by
    rw [paid_chosen]
    exact Nat.le_trans (Nat.add_le_add_left (paid_le a r) _) (x.best_ineq r (a.c r))
  refine ⟨total_mono h, ?_⟩
  intro he
  have same (r) : (p+1)*x.nu r (x.best r) + (a.c r).val =
      (p+1)*x.nu r (a.c r) + (x.best r).val ∧ paid a r = (a.c r).val := by
    have e := total_exact h he r
    rw [paid_chosen] at e
    have := paid_le a r
    have := x.best_ineq r (a.c r)
    omega
  exact x.shape_unique a (fun r => x.best_unique _ _ (same r).1) (fun r => (same r).2)

theorem least_rigid (test : x.ColumnTest D) {u} (h : x.Live D u) :
    x.weight (x.exactTerm x.chosen) ≤ x.weight u ∧
    (x.weight (x.exactTerm x.chosen) = x.weight u → u = x.exactTerm x.chosen) := by
  have bound (j) := (test.lower u j (h.2 j).1 (h.2 j).2).1
  have scaled := Nat.mul_le_mul_left (p+1) (total_mono bound)
  obtain ⟨price, price_eq⟩ := x.scores_rigid u.toShape
  obtain ⟨cap, cap_eq⟩ := x.caps_rigid test h
  have price_lb := x.discount_bound u.toShape
  have chosen_lb := x.discount_bound x.chosen
  unfold weight
  rw [exact_delta, exact_caps]
  change p*x.s + (p+1)*x.delta - total (paid x.chosen) + total x.floorCap ≤ _ ∧
    (p*x.s + (p+1)*x.delta - total (paid x.chosen) + total x.floorCap = _ → _)
  refine ⟨by omega, ?_⟩
  intro he
  have hs := price_eq (by omega)
  have hv := cap_eq (by omega)
  have hq : u.q = (x.exactTerm u.toShape).q := by
    have mul := Nat.le_of_mul_le_mul_left (show (p+1)*total u.q ≤
      (p+1)*total (x.exactTerm u.toShape).q by omega) (Nat.succ_pos p)
    have e := Nat.le_antisymm (total_mono bound) mul
    exact funext (fun j => (total_exact bound e j).symm)
  rw [← hs]
  cases u
  simp_all [exactTerm]

/-- Selection lemma, conditional only on the explicit arithmetic and
    determinant interface above. The unique witness is the constructed term. -/
theorem selection (test : x.ColumnTest D) :
    (x.k ≤ x.delta → ∀ u, ¬ x.Live D u) ∧
    (x.delta < x.k →
      ∃ w, x.Live D w ∧ ∀ u, x.Live D u → u = w ∨ x.weight w < x.weight u) := by
  constructor
  · exact fun hk u hu => Nat.not_lt.mpr hk ((x.exists_iff test).mp ⟨u, hu⟩)
  · intro hk
    refine ⟨x.exactTerm x.chosen, ⟨by rw [exact_delta]; exact hk,
      fun j => ⟨x.exact_chain _ j, test.at_true _ j⟩⟩, ?_⟩
    intro u hu
    obtain ⟨lo, rigid⟩ := x.least_rigid test hu
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · exact Or.inl (rigid eq)
    · exact Or.inr lt

end Input
end Common119

#print axioms Common119.Input.selection
#print axioms Common119.Input.weight_bound

namespace Common119
variable {n t p : Nat}

/-- Minimum including the explicit bound m, also when there are no rows. -/
def meetRows (m : Nat) : {l : Nat} → (Fin l → Nat) → Nat
  | 0, _ => m
  | l+1, f => min (f 0) (meetRows m (l := l) (fun i => f i.succ))

theorem le_meetRows (m z : Nat) (f : Fin t → Nat) :
    z ≤ meetRows m f ↔ z ≤ m ∧ ∀ i, z ≤ f i := by
  induction t with
  | zero =>
    exact ⟨fun h => ⟨h, fun i => Fin.elim0 i⟩, fun h => h.1⟩
  | succ t ih =>
    rw [meetRows, Nat.le_min, ih]
    constructor
    · rintro ⟨h0, hm, h⟩
      refine ⟨hm, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact h j
    · exact fun h => ⟨h.2 _, h.1, fun i => h.2 i.succ⟩

/-- Primitive input, with all orders truncated at the root multiplicity.
    No prefix gcd, selected label or degree of final gcd is supplied. -/
structure Orders (n t p : Nat) where
  e : Fin n → Nat
  b : Fin t → Nat
  row : Fin t → Fin n → Nat
  last : Fin (p+1) → Fin n → Nat
  s : Nat
  k : Nat
  roots : n ≤ s
  sorted : ∀ i j, i ≤ j → b i ≤ b j
  rowDegree : ∀ j, row j = e ∨ total (row j) < b j

namespace Orders
variable (a : Orders n t p)

def pref (i : Fin t) (r : Fin n) :=
  meetRows (a.e r) (fun j => if j ≤ i then a.row j r else a.e r)

def nu (r : Fin n) (c : Fin (p+1)) :=
  meetRows (min (a.e r) (a.last c r)) (fun j => a.row j r)

theorem le_pref (i r z) :
    z ≤ a.pref i r ↔ z ≤ a.e r ∧ ∀ j, j ≤ i → z ≤ a.row j r := by
  rw [pref, le_meetRows]
  constructor
  · exact fun h => ⟨h.1, fun j hj => by simpa [hj] using h.2 j⟩
  · rintro ⟨h,hr⟩
    refine ⟨h, ?_⟩
    intro j
    split
    · exact hr j ‹_›
    · exact h

theorem le_nu (r c z) :
    z ≤ a.nu r c ↔ (z ≤ a.e r ∧ z ≤ a.last c r) ∧ ∀ j, z ≤ a.row j r := by
  rw [nu, le_meetRows, Nat.le_min]

def input : Input n t p where
  e := a.e
  b := a.b
  row := a.row
  pref := a.pref
  nu := a.nu
  s := a.s
  k := a.k
  roots := a.roots
  sorted := a.sorted
  rowDegree := a.rowDegree
  pref_le i r := ((a.le_pref i r _).mp (Nat.le_refl _)).1
  pref_row i j h r := ((a.le_pref i r _).mp (Nat.le_refl _)).2 j h
  pref_full i h := by
    funext r
    apply Nat.le_antisymm ((a.le_pref i r _).mp (Nat.le_refl _)).1
    apply (a.le_pref i r _).mpr
    exact ⟨Nat.le_refl _, fun j hj => by rw [h j hj]; exact Nat.le_refl _⟩
  pref_mono i j h r := by
    obtain ⟨he,hl⟩ := (a.le_pref j r _).mp (Nat.le_refl _)
    exact (a.le_pref i r _).mpr ⟨he, fun l hli => hl l (Fin.le_trans hli h)⟩
  final_le r c := ((a.le_nu r c _).mp (Nat.le_refl _)).1.1
  final_pref i r c := by
    obtain ⟨⟨he,_⟩,hl⟩ := (a.le_nu r c _).mp (Nat.le_refl _)
    exact (a.le_pref i r _).mpr ⟨he, fun j _ => hl j⟩

def gcdOrder (r : Fin n) :=
  meetRows (meetRows (a.e r) (fun j => a.row j r)) (fun c => a.last c r)

theorem gcd_order (r) : a.nu r (a.input.best r) = a.gcdOrder r := by
  apply Nat.le_antisymm
  · rw [gcdOrder, le_meetRows, le_meetRows]
    obtain ⟨⟨he,_⟩,hl⟩ := (a.le_nu r (a.input.best r) _).mp (Nat.le_refl _)
    exact ⟨⟨he,hl⟩, fun c => ((a.le_nu r c _).mp (a.input.best_min r c)).1.2⟩
  · have h := Nat.le_refl (a.gcdOrder r)
    rw [gcdOrder, le_meetRows, le_meetRows] at h
    exact (a.le_nu _ _ _).mpr ⟨⟨h.1.1,h.2 _⟩, h.1.2⟩

theorem delta_eq : a.input.delta = total a.gcdOrder :=
  congrArg total (funext a.gcd_order)

theorem selection {D} (test : a.input.ColumnTest D) :
    (a.k ≤ total a.gcdOrder → ∀ u, ¬ a.input.Live D u) ∧
    (total a.gcdOrder < a.k →
      ∃ w, a.input.Live D w ∧ ∀ u, a.input.Live D u →
        u = w ∨ a.input.weight w < a.input.weight u) := by
  rw [← a.delta_eq]
  exact a.input.selection test

end Orders
end Common119

#print axioms Common119.Orders.selection

namespace Common119.Input

variable {n t p m : Nat}

/-- A usual enumeration of m nonempty A blocks plus block 0 (possibly empty B).
    The labels of two positive blocks need not be distinct. -/
structure Blocks (n p m : Nat) where
  loc : Fin n → Fin (m+1)
  label : Fin (m+1) → Fin (p+1)
  covers : ∀ i : Fin m, ∃ r, loc r = i.succ
  is_B : ∀ i, (label i).val = 0 ↔ i = 0

namespace Blocks

variable (b : Blocks n p m)

noncomputable def reprRoot (i : Fin m) : Fin n := Classical.choose (b.covers i)

theorem at_repr (i) : b.loc (b.reprRoot i) = i.succ := Classical.choose_spec (b.covers i)

noncomputable def slot : Fin (m+1) → Fin (n+1) :=
  Fin.cases 0 (fun i => (b.reprRoot i).succ)

def decode : Fin (n+1) → Fin (m+1) := Fin.cases 0 b.loc

theorem left_inverse (i) : b.decode (b.slot i) = i := by
  cases i using Fin.cases with
  | zero => simp [slot, decode]
  | succ j => simp [slot, decode, at_repr]

theorem same_block (i j) : b.slot i = b.slot j ↔ i = j := by
  constructor
  · exact fun h => by simpa only [left_inverse] using congrArg b.decode h
  · exact congrArg _

theorem slot_zero : b.slot 0 = 0 := by simp [slot]

noncomputable def shape : Shape n p where
  g r := b.slot (b.loc r)
  c r := b.label (b.loc r)
  pool r := by rw [is_B, ← b.slot_zero, same_block]
  rep r i h := by
    have he : b.loc r = b.loc i := by
      have eq := congrArg b.decode h
      rw [left_inverse] at eq
      simpa [decode] using eq
    rw [he] at h ⊢
    exact ⟨h,rfl⟩

noncomputable def pad (f : Fin (m+1) → Nat) (j : Fin (n+1)) :=
  if b.slot (b.decode j) = j then f (b.decode j) else 0

theorem pad_at (f i) : b.pad f (b.slot i) = f i := by simp [pad, left_inverse]

theorem total_pad (f) : total (b.pad f) = total f := by
  have expand : b.pad f = fun j => total (fun i => if b.slot i = j then f i else 0) := by
    funext j
    by_cases h : b.slot (b.decode j) = j
    · have eq : (fun i => if b.slot i = j then f i else 0) =
          fun i => if b.decode j = i then f (b.decode j) else 0 := by
        funext i
        by_cases hi : b.decode j = i
        · subst i; simp [h]
        · have hne : b.slot i ≠ j := by
            intro he
            apply hi
            rw [← he, left_inverse]
          simp [hi, hne]
      rw [eq, total_unique, pad, if_pos h]
    · have eq : (fun i => if b.slot i = j then f i else 0) =
          fun _ : Fin (m+1) => 0 := by
        funext i
        split
        · rename_i he
          rw [← he, left_inverse] at h
          exact (h rfl).elim
        · rfl
      rw [eq, total_const, Nat.zero_mul, pad, if_neg h]
  rw [expand, total_swap (fun j i => if b.slot i = j then f i else 0)]
  simp only [total_unique]

theorem discount : total (paid b.shape) = total (fun i => (b.label i).val) := by
  have hp : (fun j : Fin (n+1) => Fin.cases (motive := fun _ => Nat) 0 (paid b.shape) j) =
      b.pad (fun i => (b.label i).val) := by
    funext j
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cases_zero, ← b.slot_zero, pad_at]
      exact ((b.is_B 0).mpr rfl).symm
    | succ i => simp [pad, decode, paid, shape]
  have he := congrArg total hp
  rw [b.total_pad, total] at he
  simpa only [Fin.cases_zero, Fin.cases_succ, Nat.zero_add] using he

noncomputable def pack (q : Fin (m+1) → Nat) (v : Fin t → Fin (m+1) → Nat) :
    Term n t p := ⟨b.shape, b.pad q, fun i => b.pad (v i)⟩

theorem weight_eq (x : Input n t p) (q v) :
    x.weight (b.pack q v) =
      p*x.s + (p+1)*total q - total (fun j => (b.label j).val) +
        total (fun i => min (total (v i)) (x.b i)) := by
  unfold weight caps
  simp only [pack, total_pad, discount]

end Blocks
end Common119.Input
#print axioms Common119.Input.Blocks.weight_eq

namespace Common119.Input
variable {n t p m : Nat} (x : Input n t p)

/-- Compare even with terms that happen to have zero determinant, provided
    they satisfy every necessary column inequality. -/
def bounds (u : Term n t p) (j : Fin (n+1)) :=
  (x.exactTerm u.toShape).q j ≤ u.q j ∧
    ∀ i, (x.exactTerm u.toShape).v i j ≤ u.v i j

theorem bounds_test : x.ColumnTest x.bounds where
  lower _ _ _ h := h
  at_true _ _ := ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

theorem eligible_selection (a : Orders n t p) :
    (a.k ≤ total a.gcdOrder → ∀ u, ¬ a.input.Live a.input.bounds u) ∧
    (total a.gcdOrder < a.k → a.input.Live a.input.bounds (a.input.exactTerm a.input.chosen) ∧
      ∀ u, a.input.Live a.input.bounds u →
        u = a.input.exactTerm a.input.chosen ∨
        a.input.weight (a.input.exactTerm a.input.chosen) < a.input.weight u) := by
  refine ⟨(a.selection a.input.bounds_test).1, ?_⟩
  intro h
  rw [← a.delta_eq] at h
  refine ⟨⟨by rw [exact_delta]; exact h, fun j =>
    ⟨a.input.exact_chain _ j, a.input.bounds_test.at_true _ j⟩⟩, ?_⟩
  intro u hu
  obtain ⟨lo, rigid⟩ := a.input.least_rigid a.input.bounds_test hu
  exact (Nat.eq_or_lt_of_le lo).imp rigid id

namespace Blocks
variable (b : Blocks n p m)

def mass (w : Fin n → Nat) (i : Fin (m+1)) :=
  total (fun r => if b.loc r = i then w r else 0)

theorem inside_slot (w i) : inside b.shape.g w (b.slot i) = b.mass w i := by
  simp only [inside, shape, mass, same_block]

theorem inside_unused (w j) (h : b.slot (b.decode j) ≠ j) :
    inside b.shape.g w j = 0 := by
  have eq : (fun r => if b.shape.g r = j then w r else 0) = fun _ : Fin n => 0 := by
    funext r
    split
    · rename_i he
      change b.slot (b.loc r) = j at he
      rw [← he, left_inverse] at h
      exact (h rfl).elim
    · rfl
  rw [inside, eq, total_const, Nat.zero_mul]

/-- Ordinary block-indexed inequalities, including the chain and α < k. -/
def admissible (q : Fin (m+1) → Nat) (v : Fin t → Fin (m+1) → Nat) :=
  total q < x.k ∧ ∀ j,
    (q j ≤ b.mass x.e j ∧
      (∀ i, q j ≤ v i j ∧ v i j ≤ b.mass x.e j) ∧
      (∀ i l, i ≤ l → v l j ≤ v i j)) ∧
    (b.mass (fun r => x.nu r (b.label (b.loc r))) j ≤ q j ∧
      ∀ i, b.mass (x.pref i) j ≤ v i j)

theorem pack_iff (q v) :
    x.Live x.bounds (b.pack q v) ↔ admissible x b q v := by
  have hslot (i) :
      (x.Chain (b.pack q v) (b.slot i) ∧ x.bounds (b.pack q v) (b.slot i)) ↔
      ((q i ≤ b.mass x.e i ∧
        (∀ l, q i ≤ v l i ∧ v l i ≤ b.mass x.e i) ∧
        (∀ j l, j ≤ l → v l i ≤ v j i)) ∧
      (b.mass (fun r => x.nu r (b.label (b.loc r))) i ≤ q i ∧
        ∀ l, b.mass (x.pref l) i ≤ v l i)) := by
    simp only [Chain, bounds, pack, exactTerm, pad_at, inside_slot]
    exact Iff.rfl
  unfold Live admissible
  have hq : total (b.pack q v).q = total q := b.total_pad _
  rw [hq]
  constructor
  · exact fun h => ⟨h.1, fun i => (hslot i).mp (h.2 _)⟩
  · rintro ⟨hq', h⟩
    refine ⟨hq', ?_⟩
    intro j
    by_cases hj : b.slot (b.decode j) = j
    · exact hj ▸ (hslot (b.decode j)).mpr (h _)
    · simp only [Chain, bounds, pack, exactTerm, pad, if_neg hj, b.inside_unused _ j hj]
      simp

theorem gap (q v) (h : admissible x b q v) :
    b.pack q v = x.exactTerm x.chosen ∨
      x.weight (x.exactTerm x.chosen) <
        p*x.s + (p+1)*total q - total (fun j => (b.label j).val) +
          total (fun i => min (total (v i)) (x.b i)) := by
  rw [← b.weight_eq x q v]
  obtain ⟨lo,rigid⟩ := x.least_rigid x.bounds_test ((pack_iff x b _ _).mpr h)
  exact (Nat.eq_or_lt_of_le lo).imp rigid id

end Blocks
end Common119.Input

#print axioms Common119.Input.eligible_selection
#print axioms Common119.Input.Blocks.gap
