import Check119.ColumnDef

namespace Column119
open Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K]

/-- Linear independence of the first w shifts of F modulo the previous gcd D.
    A relation polynomial P satisfies D | gcd(D,F) P, impossible for nonzero P
    of degree less than the gcd degree drop. -/
theorem block_li (D F : K[X]) (hD : D ≠ 0) (w : ℕ)
    (hw : w = D.natDegree - (GCDMonoid.gcd D F).natDegree) :
    LinearIndependent K (fun j : Fin w => AdjoinRoot.mk D (X ^ j.val * F)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : K[X] := ∑ i : Fin w, C (c i) * X ^ i.val
  have hdiv : D ∣ F * P := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [mul_comm, show P = _ from rfl, Finset.sum_mul, map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hc
    intro i _
    rw [AdjoinRoot.smul_mk, ← C_mul', mul_assoc]
  have hP : P = 0 := by
    by_contra hp
    have hsmall : P.natDegree < w := by
      have h : P.degree < w := degree_sum_fin_lt c
      rw [degree_eq_natDegree hp] at h
      exact WithBot.coe_lt_coe.mp h
    have hG : GCDMonoid.gcd D F ≠ 0 := by
      intro he
      have h := gcd_dvd_left D F
      rw [he, zero_dvd_iff] at h
      exact hD h
    have hlarge := natDegree_le_of_dvd (dvd_gcd_mul_of_dvd_mul hdiv) (mul_ne_zero hG hp)
    rw [natDegree_mul hG hp] at hlarge
    omega
  intro i
  have hh := congrArg (fun R : K[X] => R.coeff i.val) hP
  simpa [P, finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using hh

private theorem prepend (H D : K[X]) (l : List (AdjoinRoot H))
    (φ : AdjoinRoot H →ₐ[K] AdjoinRoot D) (hl : LI H l)
    (hz : ∀ x ∈ l, φ x = 0) {w : ℕ} (x : Fin w → AdjoinRoot H)
    (hx : LinearIndependent K (φ ∘ x)) :
    LI H (List.ofFn x ++ l) := by
  let e := finCongr (show w + l.length = (List.ofFn x ++ l).length by simp)
  have left (i : Fin w) : (List.ofFn x ++ l).get (e (i.castAdd l.length)) = x i := by
    rw [List.get_eq_getElem, List.getElem_append_left (by simp [e])]
    simp [e]
  have right (j : Fin l.length) : (List.ofFn x ++ l).get (e (j.natAdd w)) = l.get j := by
    rw [List.get_eq_getElem, List.getElem_append_right (by simp [e])]
    simp [e]
  unfold LI at hl ⊢
  apply (linearIndependent_equiv e).mp
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_add] at hc
  simp only [Function.comp_apply, left, right] at hc
  have hc' : ∀ i : Fin w, c (i.castAdd l.length) = 0 := by
    apply (Fintype.linearIndependent_iff.mp hx (fun i => c (i.castAdd l.length)))
    have hh := congrArg φ hc
    simpa only [map_add, map_sum, map_smul, map_zero, Function.comp_apply,
      hz _ (List.get_mem _ _), smul_zero, Finset.sum_const_zero, add_zero] using hh
  simp only [hc', zero_smul, Finset.sum_const_zero, zero_add] at hc
  exact Fin.addCases hc' (Fintype.linearIndependent_iff.mp hl (fun j => c (j.natAdd w)) hc)

/-- The previous gcd divides H and every earlier shift representative. -/
private theorem previous (H : K[X]) (l : List (K[X] × ℕ)) :
    divisor H l ∣ H ∧
      ∀ x ∈ cols H l, ∃ P : K[X], AdjoinRoot.mk H P = x ∧ divisor H l ∣ P := by
  induction l with
  | nil => simp [divisor, cols]
  | cons row rest ih =>
    rcases row with ⟨F,w⟩
    rw [divisor, cols]
    have hG := gcd_dvd_left (divisor H rest) F
    refine ⟨hG.trans ih.1, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hnew | hold
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hnew
      exact ⟨_, rfl, dvd_mul_of_dvd_right (gcd_dvd_right _ _) _⟩
    · obtain ⟨P,hP,hdiv⟩ := ih.2 x hold
      exact ⟨P,hP,hG.trans hdiv⟩

/-- At all true degree drops, the consecutive shifts are linearly independent
    over K in K[X]/(H). Appending the row F=1 gives the final powers in §3.
    Zero rows are allowed, as are zero drops and constant nonzero H. -/
theorem exact_li (H : K[X]) (hH : H ≠ 0) (l : List (K[X] × ℕ))
    (he : Exact H l) : LI H (cols H l) := by
  induction l with
  | nil =>
    rw [cols, LI, Fintype.linearIndependent_iff]
    exact fun _ _ i => Fin.elim0 i
  | cons row rest ih =>
    rcases row with ⟨F,w⟩
    rw [Exact, divisor] at he
    obtain ⟨hprev,hw⟩ := he
    let D := divisor H rest
    obtain ⟨hDH,hold⟩ := previous H rest
    have hD : D ≠ 0 := by
      intro hd
      exact hH (zero_dvd_iff.mp (hd ▸ (show D ∣ H from hDH)))
    have hroot : aeval (AdjoinRoot.root D) H = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hDH
    let φ := AdjoinRoot.liftHom H (AdjoinRoot.root D) hroot
    have hφ (P : K[X]) : φ (AdjoinRoot.mk H P) = AdjoinRoot.mk D P := by
      rw [show φ = _ from rfl, AdjoinRoot.liftHom_mk, AdjoinRoot.aeval_eq]
    rw [cols, shifts]
    refine prepend H D _ φ (ih hprev) ?_ _ ?_
    · intro x hx
      obtain ⟨P,rfl,hP⟩ := hold x hx
      rw [hφ, AdjoinRoot.mk_eq_zero]
      exact hP
    · simp only [Function.comp_def, hφ]
      exact block_li D F hD w hw

end
end Column119

#print axioms Column119.block_li
#print axioms Column119.exact_li
