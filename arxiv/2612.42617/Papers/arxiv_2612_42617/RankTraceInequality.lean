/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.GoodEventVariance
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Rank and trace for functions of bounded variation (Lemma E.8) -/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

private noncomputable def eigenCoords {A : Covariance p} (hA : A.IsHermitian) :
    (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
  (hA.eigenvectorUnitary.val)ᵀ.mulVecLin

private theorem eigenCoords_forms {A : Covariance p} (hA : A.IsHermitian) (v : Fin p → ℝ) :
    let u := eigenCoords hA v
    v ⬝ᵥ v = ∑ i, (u i)^2 ∧
    v ⬝ᵥ (A *ᵥ v) = ∑ i, hA.eigenvalues i * (u i)^2 := by
  intro u
  let U : Covariance p := hA.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    apply mul_eq_one_comm.mp
    simpa only [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_star_mul_self hA.eigenvectorUnitary)
  have hs : A = U * diagonal hA.eigenvalues * Uᵀ := by
    simpa only [U, RCLike.ofReal_real_eq_id, Function.id_comp, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  have hu (w : Fin p → ℝ) : w ⬝ᵥ u = v ⬝ᵥ (U *ᵥ w) :=
    dotProduct_transpose_mulVec U w v
  have hv : U *ᵥ u = v := by
    change U *ᵥ (Uᵀ *ᵥ v) = v
    rw [mulVec_mulVec, hU, one_mulVec]
  constructor
  · simpa only [hv, dotProduct, sq] using (hu u).symm
  · have he : A *ᵥ v = U *ᵥ (diagonal hA.eigenvalues *ᵥ u) := by
      change A *ᵥ v = U *ᵥ (diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ v))
      rw [mulVec_mulVec, mulVec_mulVec, ← hs]
    rw [he, ← hu]
    simp only [dotProduct, mulVec_diagonal, sq, mul_assoc]

/-- Restrict to the low coordinates of A, the high coordinates of B and the image of M.
If all three vanish, a nonzero vector would have Rayleigh quotient both at least t and
strictly below t. The auxiliary matrix M will be A − B in both orders. -/
private theorem count_le_count_add_rank {A B M : Covariance p}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hM : ∀ v, M *ᵥ v = 0 → A *ᵥ v = B *ᵥ v) (t : ℝ) :
    eigenvalueCountAt hA.eigenvalues t ≤ eigenvalueCountAt hB.eigenvalues t + M.rank := by
  let L := Finset.univ.filter (fun i => ¬ t ≤ hA.eigenvalues i)
  let H := Finset.univ.filter (fun i => t ≤ hB.eigenvalues i)
  let low := (LinearMap.funLeft ℝ ℝ (fun i : L => i.val)).comp (eigenCoords hA)
  let high := (LinearMap.funLeft ℝ ℝ (fun i : H => i.val)).comp (eigenCoords hB)
  let T := low.prod (high.prod M.mulVecLin.rangeRestrict)
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro v hv
    have hlow : low v = 0 := congrArg Prod.fst hv
    have hhigh : high v = 0 := congrArg (fun z => z.2.1) hv
    have hzero : M *ᵥ v = 0 := congrArg (fun z => z.2.2.val) hv
    let a := eigenCoords hA v
    let b := eigenCoords hB v
    have h₁ : t * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
      rw [(eigenCoords_forms hA v).1, (eigenCoords_forms hA v).2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : t ≤ hA.eigenvalues i
      · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
      · have hz : a i = 0 := congrFun hlow ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        simp [show eigenCoords hA v i = 0 from hz]
    by_contra hne
    have h₂ : v ⬝ᵥ (B *ᵥ v) < t * (v ⬝ᵥ v) := by
      have hsome : ∃ i, b i ≠ 0 := by
        by_contra! hz
        apply hne
        apply dotProduct_self_eq_zero.mp
        rw [(eigenCoords_forms hB v).1]
        simp [show ∀ i, eigenCoords hB v i = 0 from hz]
      have ho (i : Fin p) (hi : t ≤ hB.eigenvalues i) : b i = 0 :=
        congrFun hhigh ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      rw [(eigenCoords_forms hB v).1, (eigenCoords_forms hB v).2, Finset.mul_sum]
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hi : t ≤ hB.eigenvalues i
        · simp [show eigenCoords hB v i = 0 from ho i hi]
        · exact mul_le_mul_of_nonneg_right (le_of_not_ge hi) (sq_nonneg _)
      · obtain ⟨i, hi⟩ := hsome
        exact ⟨i, Finset.mem_univ i,
          mul_lt_mul_of_pos_right (lt_of_not_ge (fun h => hi (ho i h))) (sq_pos_of_ne_zero hi)⟩
    rw [hM v hzero] at h₁
    exact h₂.not_ge h₁
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hdim
  have hcard : eigenvalueCountAt hA.eigenvalues t + L.card = p := by
    simpa only [eigenvalueCountAt, L, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => t ≤ hA.eigenvalues i))
  rw [← M.finrank_range_mulVecLin]
  change eigenvalueCountAt hA.eigenvalues t ≤ H.card + Module.finrank ℝ M.mulVecLin.range
  omega

/-- The closed upper counts retain ties. No ordering or distinctness of eigenvalues
is required, and the matrices can have different nullities. -/
theorem eigenvalueCountAt_rank_bound {A B : Covariance p}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    |(eigenvalueCountAt hA.eigenvalues t : ℝ) - eigenvalueCountAt hB.eigenvalues t| ≤
      ((A - B).rank : ℝ) := by
  have h (v : Fin p → ℝ) (hv : (A - B) *ᵥ v = 0) : A *ᵥ v = B *ᵥ v := by
    rwa [sub_mulVec, sub_eq_zero] at hv
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast count_le_count_add_rank hA hB h t
  · rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast count_le_count_add_rank hB hA (fun v hv => (h v hv).symm) t

/-- Moving the lower endpoint to the next spectral point changes exactly the terms
below that point. Values equal to the point stay in the closed upper count. -/
private theorem spectral_sum_step (g : ℝ → ℝ) (d : Fin p → ℝ) {t x : ℝ} (htx : t ≤ x)
    (hgap : ∀ i, t < d i → x ≤ d i) :
    (∑ i, g (max t (d i))) = (∑ i, g (max x (d i))) +
      (p - (eigenvalueCountAt d x : ℝ)) * (g t - g x) := by
  have h (i : Fin p) : g (max t (d i)) = g (max x (d i)) + (g t - g x) -
      (if x ≤ d i then g t - g x else 0) := by
    by_cases hi : x ≤ d i
    · rw [max_eq_right hi, max_eq_right (htx.trans hi), ite_eq_left hi]
      ring
    · have hle : d i ≤ t := le_of_not_gt (fun hgt => hi (hgap i hgt))
      rw [max_eq_left hle, max_eq_left (hle.trans htx), ite_eq_right hi]
      ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    eigenvalueCountAt]
  ring

private theorem variation_step {g : ℝ → ℝ} {t x : ℝ} (htx : t ≤ x)
    (hg : BoundedVariationOn g (Set.Ici t)) :
    |g t - g x| + (eVariationOn g (Set.Ici x)).toReal ≤
      (eVariationOn g (Set.Ici t)).toReal := by
  have h₁ := hg.mono (show Set.Icc t x ⊆ Set.Ici t from Set.Icc_subset_Ici_self)
  have h₂ := hg.mono (Set.Ici_subset_Ici.mpr htx)
  have hdist := h₁.dist_le (Set.left_mem_Icc.mpr htx) (Set.right_mem_Icc.mpr htx)
  rw [Real.dist_eq] at hdist
  refine (add_le_add hdist (le_refl (eVariationOn g (Set.Ici x)).toReal)).trans ?_
  rw [← ENNReal.toReal_add h₁ h₂]
  apply ENNReal.toReal_mono hg
  refine (eVariationOn.add_le_union g (s := Set.Icc t x) (t := Set.Ici x)
    (fun _ ha _ hb => ha.2.trans hb)).trans (eVariationOn.mono g ?_)
  rintro y (hy | hy)
  · exact hy.1
  · exact htx.trans hy

/-- Finite summation by parts, peeling off one distinct point at a time. The same
argument works for a discontinuous function or a function supported on one point. -/
private theorem spectral_sum_variation_aux (a b : Fin p → ℝ) (g : ℝ → ℝ)
    {R : ℝ} (hR : 0 ≤ R)
    (hcount : ∀ x, |(eigenvalueCountAt a x : ℝ) - eigenvalueCountAt b x| ≤ R)
    (s : Finset ℝ) (t : ℝ) (hg : BoundedVariationOn g (Set.Ici t))
    (hs : ∀ y ∈ s, t ≤ y)
    (ha : ∀ i, t < a i → a i ∈ s) (hb : ∀ i, t < b i → b i ∈ s) :
    |(∑ i, g (max t (a i))) - ∑ i, g (max t (b i))| ≤
      R * (eVariationOn g (Set.Ici t)).toReal := by
  induction s using Finset.induction_on_min generalizing t with
  | empty =>
    have la (i) := le_of_not_gt (fun h => Finset.notMem_empty (a i) (ha i h))
    have lb (i) := le_of_not_gt (fun h => Finset.notMem_empty (b i) (hb i h))
    simp only [max_eq_left (la _), max_eq_left (lb _), sub_self, abs_zero]
    exact mul_nonneg hR ENNReal.toReal_nonneg
  | insert x s hmin ih =>
    have htx := hs x (Finset.mem_insert_self _ _)
    have hstep (d : Fin p → ℝ) (hd : ∀ i, t < d i → d i ∈ insert x s) :
        (∀ i, t < d i → x ≤ d i) ∧ (∀ i, x < d i → d i ∈ s) := by
      constructor
      · intro i hi
        rcases Finset.mem_insert.mp (hd i hi) with e | h
        · exact e.ge
        · exact (hmin _ h).le
      · intro i hi
        exact (Finset.mem_insert.mp (hd i (htx.trans_lt hi))).resolve_left hi.ne'
    have hnext := ih x (hg.mono (Set.Ici_subset_Ici.mpr htx)) (fun z hz => (hmin z hz).le)
      (hstep a ha).2 (hstep b hb).2
    rw [spectral_sum_step g a htx (hstep a ha).1, spectral_sum_step g b htx (hstep b hb).1,
      show ∀ u v α β : ℝ, u + (p - α) * (g t - g x) - (v + (p - β) * (g t - g x)) =
        (u - v) - (α - β) * (g t - g x) from fun _ _ _ _ => by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add hnext (mul_le_mul_of_nonneg_right (hcount x) (abs_nonneg _))).trans ?_
    rw [add_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (variation_step htx hg) hR

/-- A uniform difference bound on closed upper counts controls every function of
bounded variation on the nonnegative half line, with the same constant. -/
theorem spectral_sum_variation_bound (a b : Fin p → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {R : ℝ} (hR : 0 ≤ R)
    (hcount : ∀ x, |(eigenvalueCountAt a x : ℝ) - eigenvalueCountAt b x| ≤ R)
    {g : ℝ → ℝ} (hg : BoundedVariationOn g (Set.Ici 0)) :
    |(∑ i, g (a i)) - ∑ i, g (b i)| ≤ R * (eVariationOn g (Set.Ici 0)).toReal := by
  let s := Finset.univ.image a ∪ Finset.univ.image b
  have hs : ∀ y ∈ s, 0 ≤ y := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ha i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hb i
  have h := spectral_sum_variation_aux a b g hR hcount s 0 hg hs
    (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    (fun i _ => Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i)))
  simpa only [max_eq_right (ha _), max_eq_right (hb _)] using h

/-- Lemma E.8. Only values on [0, ∞) enter the functional calculus or the variation.
The bound holds for every choice of the actual value at a discontinuity. -/
theorem rank_trace_inequality {A B : Covariance p} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {g : ℝ → ℝ} (hg : BoundedVariationOn g (Set.Ici 0)) :
    |(cfc g A).trace - (cfc g B).trace| ≤
      (A - B).rank * (eVariationOn g (Set.Ici 0)).toReal := by
  rw [trace_matrixCFC hA.isHermitian, trace_matrixCFC hB.isHermitian]
  exact spectral_sum_variation_bound _ _ hA.eigenvalues_nonneg hB.eigenvalues_nonneg
    (Nat.cast_nonneg _) (eigenvalueCountAt_rank_bound hA.isHermitian hB.isHermitian) hg

/-- A strict bound on the weak block excludes all its eigenvalues from the closed
cutoff, even if the full matrix has eigenvalues exactly at that cutoff. -/
theorem eigenvalueCountAt_le_rank_of_norm_lt {A B : Covariance p}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {t : ℝ} (ht : ‖B‖ < t) :
    eigenvalueCountAt hA.eigenvalues t ≤ (A - B).rank := by
  have hlt (i : Fin p) : hB.eigenvalues i < t := by
    have he := IsometricContinuousFunctionalCalculus.norm_spectrum_le B
      (hB.eigenvalues_mem_spectrum_real i) hB.isSelfAdjoint
    rw [Real.norm_eq_abs] at he
    exact ((le_abs_self _).trans he).trans_lt ht
  have hz : eigenvalueCountAt hB.eigenvalues t = 0 := by
    simp [eigenvalueCountAt, fun i => (hlt i).not_ge]
  have h := eigenvalueCountAt_rank_bound hA hB t
  rw [hz, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact_mod_cast h

/-- Direct estimate in the variance proof with B the weak Gram matrix. The pointwise
envelope gives q/r per retained eigenvalue, without a separate variation estimate. -/
theorem tikhonovVariance_trace_le_rank (q : ℕ) {r t : ℝ} (hr : 0 < r)
    {A B : Covariance p} (hA : A.PosSemidef) (hB : B.PosSemidef) (ht : ‖B‖ < t) :
    (cfc (tikhonovVariance q r t) A).trace ≤ (A - B).rank * ((q : ℝ) / r) := by
  exact (tikhonovVariance_trace_le_count q hr t hA).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (eigenvalueCountAt_le_rank_of_norm_lt hA.isHermitian hB.isHermitian ht)) (by positivity))

/-- Swapping rectangular factors preserves the sum if g(0) = 0. The characteristic
polynomial identity keeps all multiplicities, and accounts for the extra zeros. -/
theorem trace_cfc_mul_swap {n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Matrix (Fin p) (Fin n) ℝ) (hXY : (X * Y).IsHermitian)
    (hYX : (Y * X).IsHermitian) {g : ℝ → ℝ} (hg : g 0 = 0) :
    (cfc g (X * Y)).trace = (cfc g (Y * X)).trace := by
  have h := congrArg Polynomial.roots (Matrix.charpoly_mul_comm' X Y)
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (X * Y).charpoly_monic.ne_zero),
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (Y * X).charpoly_monic.ne_zero),
      Polynomial.roots_X_pow, Polynomial.roots_X_pow, hXY.roots_charpoly_eq_eigenvalues,
      hYX.roots_charpoly_eq_eigenvalues] at h
  have he := congrArg (fun s : Multiset ℝ => (s.map g).sum) h
  rw [trace_matrixCFC hXY, trace_matrixCFC hYX]
  have hz (k : ℕ) : (Multiset.map g (k • ({0} : Multiset ℝ))).sum = 0 := by
    induction k with
    | zero => simp
    | succ k ih => simp only [succ_nsmul, Multiset.map_add, Multiset.sum_add, ih,
        Multiset.map_singleton, Multiset.sum_singleton, hg, add_zero]
  simpa only [Multiset.map_add, Multiset.sum_add, hz, zero_add, Multiset.map_map,
    RCLike.ofReal_real_eq_id, Function.comp_def, id_eq, Finset.sum_eq_multiset_sum] using he

/-- The deterministic Gram matrix step in Appendix E. A weak block strictly below t
and k remaining columns give a trace bound kq/r for the sample covariance. -/
theorem thresholded_gram_trace_le {n m k : ℕ} (q : ℕ) {r t : ℝ} (hr : 0 < r)
    (X : Matrix (Fin n) (Fin p) ℝ) (T : Matrix (Fin n) (Fin m) ℝ)
    (H : Matrix (Fin n) (Fin k) ℝ) (hsplit : X * Xᵀ = T * Tᵀ + H * Hᵀ)
    (ht : ‖(n : ℝ)⁻¹ • (T * Tᵀ)‖ < t) :
    (cfc (tikhonovVariance q r t) ((n : ℝ)⁻¹ • (Xᵀ * X))).trace ≤ k * ((q : ℝ) / r) := by
  let a := (n : ℝ)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have hX : (a • (X * Xᵀ)).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_self_mul_conjTranspose X).smul ha
  have hT : (a • (T * Tᵀ)).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_self_mul_conjTranspose T).smul ha
  have he : (cfc (tikhonovVariance q r t) (a • (Xᵀ * X))).trace =
      (cfc (tikhonovVariance q r t) (a • (X * Xᵀ))).trace := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    apply trace_cfc_mul_swap
    · rw [Matrix.smul_mul]
      apply PosSemidef.isHermitian
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_conjTranspose_mul_self X).smul ha
    · rw [Matrix.mul_smul]
      exact hX.isHermitian
    · simp [tikhonovVariance]
  have hR : (a • (X * Xᵀ) - a • (T * Tᵀ)).rank ≤ k := by
    rw [hsplit, smul_add, add_sub_cancel_left, ← Matrix.smul_mul]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin k))
  rw [he]
  exact (tikhonovVariance_trace_le_rank q hr hX hT ht).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) (by positivity))

end Papers.arxiv_2612_42617
