module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry M. Polyakov, "Spectral asymptotics
   for two-term even-order differential operators with homogeneous delay", arXiv:2606.21263v1,
   https://arxiv.org/abs/2606.21263. Original paper copyright (c) 2026 Dmitry M. Polyakov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21263.SpectralAsymptotics

/-!
# Section 7 (Appendix), Part 1: Truncated Transformers $J_l, \Gamma_l$ and Admissibility

This module formalizes the first half of Section 7 (Appendix, lines 862–894) of
`arXiv:2606.21263v1`:

1. Finite-rank spectral projections $\mathcal{P}_{(l)} = \sum_{m < l} \mathcal{P}_m$
   (`truncatedRieszProj`): orthogonality, self-adjointness, idempotence, norm bound
   $\|\mathcal{P}_{(l)}\| \le 1$, and resolution of the identity on $L^2(0, 1)$.
2. Block compression $\mathcal{X} \mapsto \mathcal{P}_{(l)}\mathcal{X}\mathcal{P}_{(l)}$ and
   truncated transformers
   $$J_l\mathcal{X} = J(\mathcal{X} - \mathcal{P}_{(l)}\mathcal{X}\mathcal{P}_{(l)}) +
     \mathcal{P}_{(l)}\mathcal{X}\mathcal{P}_{(l)}, \qquad
     \Gamma_l\mathcal{X} = \Gamma(\mathcal{X} - \mathcal{P}_{(l)}\mathcal{X}\mathcal{P}_{(l)}),$$
   with matrix representations, operator norm bounds $\|J_l\| = 1$ and
   $\|\Gamma_l\| \le 2 / \tilde{\gamma}_l$ (Eq. (7.1)), and column-wise mode decay.
3. Admissibility of the triple $(B(L^2(0, 1)), J_l, \Gamma_l)$ (`isAdmissibleTriple_truncated`).
-/

public section

namespace Papers.arxiv_2606_21263

open MeasureTheory Set Filter Topology Complex ContinuousLinearMap
open scoped ENNReal NNReal Real InnerProductSpace

/-! ### Section 1: Finite-Rank Spectral Projection $\mathcal{P}_{(l)}$ (`truncatedRieszProj`) -/

/-- Fourier coefficients of $\mathcal{P}_{(l)} x$ in the eigenbasis $\{e_m\}$. -/
theorem inner_modeEigenLp_truncatedRieszProj (bc : BoundaryType) (l : ℕ)
    (x : L2UnitInterval) (m : ℕ) :
    ⟪modeEigenLp bc m, truncatedRieszProj bc l x⟫_ℂ =
      if m < l then ⟪modeEigenLp bc m, x⟫_ℂ else 0 := by
  rw [truncatedRieszProj_apply, inner_sum]
  by_cases hm : m < l
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · rw [rieszProj_apply, inner_smul_right, inner_modeEigenLp_self, mul_one]
    · intro j _ hjm
      rw [rieszProj_apply, inner_smul_right, inner_modeEigenLp_of_ne bc hjm.symm, mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr hm)).elim
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : m ≠ j := by
      have hjl : j < l := Finset.mem_range.mp hj
      omega
    rw [rieszProj_apply, inner_smul_right, inner_modeEigenLp_of_ne bc hjm, mul_zero]

/-- Action of $\mathcal{P}_{(l)}$ on the $m$-th eigenmode $e_m$. -/
theorem truncatedRieszProj_modeEigenLp (bc : BoundaryType) (l m : ℕ) :
    truncatedRieszProj bc l (modeEigenLp bc m) =
      if m < l then modeEigenLp bc m else 0 := by
  rw [truncatedRieszProj_apply]
  by_cases hm : m < l
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · exact rieszProj_modeEigenLp_self bc m
    · intro j _ hjm
      exact rieszProj_modeEigenLp_of_ne bc hjm
    · intro hmem
      exact (hmem (Finset.mem_range.mpr hm)).elim
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j ≠ m := by
      have hjl : j < l := Finset.mem_range.mp hj
      omega
    exact rieszProj_modeEigenLp_of_ne bc hjm

theorem truncatedRieszProj_modeEigenLp_of_lt (bc : BoundaryType) {l m : ℕ} (hm : m < l) :
    truncatedRieszProj bc l (modeEigenLp bc m) = modeEigenLp bc m := by
  simp only [truncatedRieszProj_modeEigenLp, hm, ↓reduceIte]

theorem truncatedRieszProj_modeEigenLp_of_le (bc : BoundaryType) {l m : ℕ} (hm : l ≤ m) :
    truncatedRieszProj bc l (modeEigenLp bc m) = 0 := by
  have hnot : ¬ m < l := not_lt.mpr hm
  simp only [truncatedRieszProj_modeEigenLp, hnot, ↓reduceIte]

theorem inner_rieszProj_left (bc : BoundaryType) (m : ℕ) (x y : L2UnitInterval) :
    ⟪rieszProj bc m x, y⟫_ℂ = ⟪x, rieszProj bc m y⟫_ℂ := by
  rw [rieszProj_apply, rieszProj_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm x (modeEigenLp bc m), mul_comm]

theorem inner_truncatedRieszProj_left (bc : BoundaryType) (l : ℕ) (x y : L2UnitInterval) :
    ⟪truncatedRieszProj bc l x, y⟫_ℂ = ⟪x, truncatedRieszProj bc l y⟫_ℂ := by
  rw [truncatedRieszProj_apply, truncatedRieszProj_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun m _ ↦ inner_rieszProj_left bc m x y

@[simp] theorem truncatedRieszProj_comp_self (bc : BoundaryType) (l : ℕ) :
    (truncatedRieszProj bc l).comp (truncatedRieszProj bc l) = truncatedRieszProj bc l := by
  refine ContinuousLinearMap.ext fun x ↦ (eigenHilbertBasis bc).repr.injective ?_
  ext m
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply, ContinuousLinearMap.comp_apply,
    inner_modeEigenLp_truncatedRieszProj, inner_modeEigenLp_truncatedRieszProj]
  split_ifs <;> rfl

theorem truncatedRieszProj_comp_rieszProj_of_le (bc : BoundaryType) {l n : ℕ} (hn : l ≤ n) :
    (truncatedRieszProj bc l).comp (rieszProj bc n) = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, rieszProj_apply, map_smul,
    truncatedRieszProj_modeEigenLp_of_le bc hn, smul_zero, zero_apply]

theorem rieszProj_comp_truncatedRieszProj_of_le (bc : BoundaryType) {l n : ℕ} (hn : l ≤ n) :
    (rieszProj bc n).comp (truncatedRieszProj bc l) = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hnot : ¬ n < l := not_lt.mpr hn
  simp only [ContinuousLinearMap.comp_apply, rieszProj_apply,
    inner_modeEigenLp_truncatedRieszProj, hnot, ↓reduceIte, zero_smul, zero_apply]

private lemma toReal_two_app : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma rpow_two_toReal_app (x : ℝ) : x ^ (2 : ℝ≥0∞).toReal = x ^ 2 := by
  rw [toReal_two_app, Real.rpow_two]

private lemma sum_norm_sq_inner_modeEigenLp_le_app (bc : BoundaryType) (u : L2UnitInterval)
    (s : Finset ℕ) :
    ∑ i ∈ s, ‖⟪modeEigenLp bc i, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) ((eigenHilbertBasis bc).repr u) s
  simp only [rpow_two_toReal_app, LinearIsometryEquiv.norm_map, eigenHilbertBasis_repr_apply] at h
  exact h

theorem norm_truncatedRieszProj_apply_sq_le_sum (bc : BoundaryType) (l : ℕ)
    (u : L2UnitInterval) :
    ‖truncatedRieszProj bc l u‖ ^ 2 ≤
      ∑ m ∈ Finset.range l, ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 := by
  let C := Real.sqrt (∑ m ∈ Finset.range l, ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2)
  have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range l, ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  have hnorm : ‖truncatedRieszProj bc l u‖ ≤ C := by
    rw [← (eigenHilbertBasis bc).repr.norm_map]
    refine lp.norm_le_of_forall_sum_le (by norm_num) hC_nonneg fun s ↦ ?_
    simp only [rpow_two_toReal_app, eigenHilbertBasis_repr_apply,
      inner_modeEigenLp_truncatedRieszProj]
    rw [Real.sq_sqrt hsum_nonneg]
    have hite : ∑ m ∈ s, ‖if m < l then ⟪modeEigenLp bc m, u⟫_ℂ else 0‖ ^ 2 =
        ∑ m ∈ s with m < l, ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    rw [hite]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ sq_nonneg _)
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  calc ‖truncatedRieszProj bc l u‖ ^ 2
      ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ∑ m ∈ Finset.range l, ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 := Real.sq_sqrt hsum_nonneg

theorem norm_truncatedRieszProj_le (bc : BoundaryType) (l : ℕ) :
    ‖truncatedRieszProj bc l‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  have hsq : ‖truncatedRieszProj bc l u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (norm_truncatedRieszProj_apply_sq_le_sum bc l u).trans
      (sum_norm_sq_inner_modeEigenLp_le_app bc u (Finset.range l))
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg u) (by linarith)

/-- Section 7 lines 944–947 (resolution of the identity by $\mathcal{P}_{(l)}$ and
$\{\mathcal{P}_n\}_{n \ge l}$): for any nonzero vector $x_0 \ne 0$, at least one of
$\mathcal{P}_{(l)} x_0$ or $\mathcal{P}_n x_0$ ($n \ge l$) is nonzero. -/
theorem exists_projection_ne_zero_of_ne_zero (bc : BoundaryType) (l : ℕ)
    {x₀ : L2UnitInterval} (hx₀ : x₀ ≠ 0) :
    truncatedRieszProj bc l x₀ ≠ 0 ∨ ∃ n ≥ l, rieszProj bc n x₀ ≠ 0 := by
  by_contra h
  push Not at h
  apply hx₀
  refine (eigenHilbertBasis bc).repr.injective ?_
  ext m
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, eigenHilbertBasis_repr_apply]
  by_cases hm : m < l
  · have h0 := congrArg (fun v ↦ ⟪modeEigenLp bc m, v⟫_ℂ) h.1
    rw [inner_zero_right, inner_modeEigenLp_truncatedRieszProj] at h0
    simpa only [hm, ↓reduceIte] using h0
  · have hle : l ≤ m := not_lt.mp hm
    have h0 := congrArg (fun v ↦ ⟪modeEigenLp bc m, v⟫_ℂ) (h.2 m hle)
    rw [inner_zero_right, rieszProj_apply, inner_smul_right, inner_modeEigenLp_self, mul_one] at h0
    exact h0

/-! ### Section 2: Block Compression and Truncated Transformers $J_l, \Gamma_l$ (Lines 871–889) -/

private lemma norm_blockProjOp_le (bc : BoundaryType) (l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    ‖(truncatedRieszProj bc l).comp (X.comp (truncatedRieszProj bc l))‖ ≤ 1 * ‖X‖ := by
  rw [one_mul]
  calc ‖(truncatedRieszProj bc l).comp (X.comp (truncatedRieszProj bc l))‖
      ≤ ‖truncatedRieszProj bc l‖ * ‖X.comp (truncatedRieszProj bc l)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖X‖ * ‖truncatedRieszProj bc l‖) :=
        mul_le_mul (norm_truncatedRieszProj_le bc l)
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖X‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_truncatedRieszProj_le bc l) (norm_nonneg X))
          zero_le_one
    _ = ‖X‖ := by ring

/-- The finite-rank block compression transformer
$\mathcal{X} \mapsto \mathcal{P}_{(l)}\mathcal{X}\mathcal{P}_{(l)}$ on $B(L^2(0, 1))$. -/
noncomputable def blockProjTransform (bc : BoundaryType) (l : ℕ) :
    (L2UnitInterval →L[ℂ] L2UnitInterval) →L[ℂ] (L2UnitInterval →L[ℂ] L2UnitInterval) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ (truncatedRieszProj bc l).comp (X.comp (truncatedRieszProj bc l))
      map_add' := fun X₁ X₂ ↦ by ext u; simp
      map_smul' := fun c X ↦ by ext u; simp }
    1 (norm_blockProjOp_le bc l)

@[simp] theorem blockProjTransform_apply (bc : BoundaryType) (l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) :
    blockProjTransform bc l X u =
      truncatedRieszProj bc l (X (truncatedRieszProj bc l u)) := by rfl

theorem inner_modeEigenLp_blockProjTransform_apply (bc : BoundaryType) (l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (m : ℕ) :
    ⟪modeEigenLp bc m, blockProjTransform bc l X u⟫_ℂ =
      if m < l then ⟪modeEigenLp bc m, X (truncatedRieszProj bc l u)⟫_ℂ else 0 := by
  rw [blockProjTransform_apply, inner_modeEigenLp_truncatedRieszProj]

theorem inner_modeEigenLp_blockProjTransform (bc : BoundaryType) (l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (m n : ℕ) :
    ⟪modeEigenLp bc m, blockProjTransform bc l X (modeEigenLp bc n)⟫_ℂ =
      if m < l ∧ n < l then ⟪modeEigenLp bc m, X (modeEigenLp bc n)⟫_ℂ else 0 := by
  rw [inner_modeEigenLp_blockProjTransform_apply, truncatedRieszProj_modeEigenLp]
  by_cases hm : m < l <;> by_cases hn : n < l <;> simp [hm, hn]

/-- The truncated diagonal-plus-block projection transformer
$J_l\mathcal{X} = J(\mathcal{X} - \mathcal{P}_{(l)}\mathcal{X}\mathcal{P}_{(l)}) +
\mathcal{P}_{(l)}\mathcal{X}\mathcal{P}_{(l)}$ (Section 7, line 874). -/
noncomputable def truncatedDiagTransform (bc : BoundaryType) (l : ℕ) :
    (L2UnitInterval →L[ℂ] L2UnitInterval) →L[ℂ] (L2UnitInterval →L[ℂ] L2UnitInterval) :=
  (diagTransform bc).comp (ContinuousLinearMap.id ℂ _ - blockProjTransform bc l) +
    blockProjTransform bc l

theorem truncatedDiagTransform_def (bc : BoundaryType) (l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    truncatedDiagTransform bc l X =
      diagTransform bc (X - blockProjTransform bc l X) + blockProjTransform bc l X := by rfl

/-- The truncated Friedrichs transformer
$\Gamma_l\mathcal{X} = \Gamma(\mathcal{X} - \mathcal{P}_{(l)}\mathcal{X}\mathcal{P}_{(l)})$
(Section 7, line 876). -/
noncomputable def truncatedFriedrichsTransform (bc : BoundaryType) (k l : ℕ) :
    (L2UnitInterval →L[ℂ] L2UnitInterval) →L[ℂ] (L2UnitInterval →L[ℂ] L2UnitInterval) :=
  (friedrichsTransform bc k).comp (ContinuousLinearMap.id ℂ _ - blockProjTransform bc l)

theorem truncatedFriedrichsTransform_def (bc : BoundaryType) (k l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    truncatedFriedrichsTransform bc k l X =
      friedrichsTransform bc k (X - blockProjTransform bc l X) := by rfl

theorem inner_modeEigenLp_truncatedDiagTransform_apply (bc : BoundaryType) (l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (m : ℕ) :
    ⟪modeEigenLp bc m, truncatedDiagTransform bc l X u⟫_ℂ =
      if m < l then ⟪modeEigenLp bc m, X (truncatedRieszProj bc l u)⟫_ℂ
      else ⟪modeEigenLp bc m, X (modeEigenLp bc m)⟫_ℂ * ⟪modeEigenLp bc m, u⟫_ℂ := by
  rw [truncatedDiagTransform_def, add_apply, inner_add_right,
    inner_modeEigenLp_diagTransform_apply, sub_apply, inner_sub_right,
    inner_modeEigenLp_blockProjTransform, inner_modeEigenLp_blockProjTransform_apply]
  by_cases hm : m < l <;> simp [hm]

theorem inner_modeEigenLp_truncatedDiagTransform (bc : BoundaryType) (l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (m n : ℕ) :
    ⟪modeEigenLp bc m, truncatedDiagTransform bc l X (modeEigenLp bc n)⟫_ℂ =
      if (m < l ∧ n < l) ∨ m = n then ⟪modeEigenLp bc m, X (modeEigenLp bc n)⟫_ℂ else 0 := by
  rw [inner_modeEigenLp_truncatedDiagTransform_apply, truncatedRieszProj_modeEigenLp]
  by_cases hm : m < l
  · by_cases hn : n < l
    · simp [hm, hn]
    · have hmn : m ≠ n := by omega
      simp [hm, hn, hmn]
  · by_cases hmn : m = n
    · subst hmn
      simp only [hm, false_and, false_or, ↓reduceIte, inner_modeEigenLp_self, mul_one]
    · simp [hm, hmn, inner_modeEigenLp_of_ne bc hmn]

theorem truncatedDiagTransform_modeEigenLp_of_le (bc : BoundaryType) {l n : ℕ} (hn : l ≤ n)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    truncatedDiagTransform bc l X (modeEigenLp bc n) =
      ⟪modeEigenLp bc n, X (modeEigenLp bc n)⟫_ℂ • modeEigenLp bc n := by
  refine (eigenHilbertBasis bc).repr.injective ?_
  ext m
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_truncatedDiagTransform, inner_smul_right]
  have hnot_n : ¬ n < l := not_lt.mpr hn
  by_cases hmn : m = n
  · subst hmn
    simp only [hnot_n, and_false, false_or, ↓reduceIte, inner_modeEigenLp_self, mul_one]
  · simp [hnot_n, hmn, inner_modeEigenLp_of_ne bc hmn]

theorem inner_modeEigenLp_truncatedFriedrichsTransform (bc : BoundaryType) (k l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (m n : ℕ) :
    ⟪modeEigenLp bc m, truncatedFriedrichsTransform bc k l X (modeEigenLp bc n)⟫_ℂ =
      if m = n ∨ (m < l ∧ n < l) then 0
      else ⟪modeEigenLp bc m, X (modeEigenLp bc n)⟫_ℂ /
        ((modeEigenvalue bc k m : ℂ) - (modeEigenvalue bc k n : ℂ)) := by
  rw [truncatedFriedrichsTransform_def, inner_modeEigenLp_friedrichsTransform, sub_apply,
    inner_sub_right, inner_modeEigenLp_blockProjTransform]
  by_cases hmn : m = n
  · simp [hmn]
  · by_cases hblk : m < l ∧ n < l <;> simp [hmn, hblk]

theorem truncatedFriedrichsTransform_modeEigenLp_of_le (bc : BoundaryType) (k : ℕ)
    {l n : ℕ} (hn : l ≤ n) (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    truncatedFriedrichsTransform bc k l X (modeEigenLp bc n) =
      friedrichsTransform bc k X (modeEigenLp bc n) := by
  refine (eigenHilbertBasis bc).repr.injective ?_
  ext m
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_truncatedFriedrichsTransform, inner_modeEigenLp_friedrichsTransform]
  have hnot_n : ¬ n < l := not_lt.mpr hn
  simp [hnot_n]

@[simp] theorem blockProjTransform_truncatedDiagTransform (bc : BoundaryType) (l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    blockProjTransform bc l (truncatedDiagTransform bc l X) = blockProjTransform bc l X := by
  refine ContinuousLinearMap.ext fun u ↦ (eigenHilbertBasis bc).repr.injective ?_
  ext m
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_blockProjTransform_apply, inner_modeEigenLp_blockProjTransform_apply]
  by_cases hm : m < l
  · simp only [hm, ↓reduceIte, inner_modeEigenLp_truncatedDiagTransform_apply]
    have h1 : truncatedRieszProj bc l (truncatedRieszProj bc l u) = truncatedRieszProj bc l u :=
      congrFun (congrArg DFunLike.coe (truncatedRieszProj_comp_self bc l)) u
    rw [h1]
  · simp [hm]

@[simp] theorem blockProjTransform_truncatedFriedrichsTransform (bc : BoundaryType) (k l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    blockProjTransform bc l (truncatedFriedrichsTransform bc k l X) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ (eigenHilbertBasis bc).repr.injective ?_
  ext m
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply, zero_apply, inner_zero_right,
    inner_modeEigenLp_blockProjTransform_apply]
  by_cases hm : m < l
  · simp only [hm, ↓reduceIte, truncatedRieszProj_apply, map_sum, inner_sum]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnl : n < l := Finset.mem_range.mp hn
    have hcond : m = n ∨ (m < l ∧ n < l) := Or.inr ⟨hm, hnl⟩
    simp only [rieszProj_apply, map_smul, inner_smul_right,
      inner_modeEigenLp_truncatedFriedrichsTransform, hcond, ↓reduceIte, mul_zero]
  · simp [hm]

/-! ### Section 3: Operator Norm Estimates for $J_l$ and $\Gamma_l$ (Eq. `(7.1)`) -/

theorem norm_truncatedDiagTransform_apply_vec_le (bc : BoundaryType) (l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) :
    ‖truncatedDiagTransform bc l X u‖ ≤ ‖X‖ * ‖u‖ := by
  rw [← (eigenHilbertBasis bc).repr.norm_map]
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦ ?_
  simp only [rpow_two_toReal_app, eigenHilbertBasis_repr_apply]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun m ↦ m < l)]
  have hs1 : ∑ m ∈ s with m < l, ‖⟪modeEigenLp bc m, truncatedDiagTransform bc l X u⟫_ℂ‖ ^ 2 ≤
      ‖X‖ ^ 2 * ∑ m ∈ Finset.range l, ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 := by
    have heq : ∑ m ∈ s with m < l,
          ‖⟪modeEigenLp bc m, truncatedDiagTransform bc l X u⟫_ℂ‖ ^ 2 =
        ∑ m ∈ s with m < l, ‖⟪modeEigenLp bc m, X (truncatedRieszProj bc l u)⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hlt : m < l := (Finset.mem_filter.mp hm).2
      simp only [inner_modeEigenLp_truncatedDiagTransform_apply, hlt, ↓reduceIte]
    rw [heq]
    calc ∑ m ∈ s with m < l, ‖⟪modeEigenLp bc m, X (truncatedRieszProj bc l u)⟫_ℂ‖ ^ 2
        ≤ ‖X (truncatedRieszProj bc l u)‖ ^ 2 :=
          sum_norm_sq_inner_modeEigenLp_le_app bc (X (truncatedRieszProj bc l u)) _
      _ ≤ (‖X‖ * ‖truncatedRieszProj bc l u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) 2
      _ = ‖X‖ ^ 2 * ‖truncatedRieszProj bc l u‖ ^ 2 := mul_pow _ _ 2
      _ ≤ ‖X‖ ^ 2 * ∑ m ∈ Finset.range l, ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (norm_truncatedRieszProj_apply_sq_le_sum bc l u) (sq_nonneg _)
  have hs2 : ∑ m ∈ s with ¬ m < l, ‖⟪modeEigenLp bc m, truncatedDiagTransform bc l X u⟫_ℂ‖ ^ 2 ≤
      ‖X‖ ^ 2 * ∑ m ∈ s with ¬ m < l, ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hnot : ¬ m < l := (Finset.mem_filter.mp hm).2
    simp only [inner_modeEigenLp_truncatedDiagTransform_apply, hnot, ↓reduceIte, norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    calc ‖⟪modeEigenLp bc m, X (modeEigenLp bc m)⟫_ℂ‖
        ≤ ‖modeEigenLp bc m‖ * ‖X (modeEigenLp bc m)‖ := norm_inner_le_norm _ _
      _ = ‖X (modeEigenLp bc m)‖ := by rw [norm_modeEigenLp, one_mul]
      _ ≤ ‖X‖ * ‖modeEigenLp bc m‖ := X.le_opNorm _
      _ = ‖X‖ := by rw [norm_modeEigenLp, mul_one]
  have hdisj : Disjoint (Finset.range l) (s.filter (fun m ↦ ¬ m < l)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact (Finset.mem_filter.mp hm2).2 (Finset.mem_range.mp hm1)
  calc (∑ m ∈ s with m < l, ‖⟪modeEigenLp bc m, truncatedDiagTransform bc l X u⟫_ℂ‖ ^ 2) +
        ∑ m ∈ s with ¬ m < l, ‖⟪modeEigenLp bc m, truncatedDiagTransform bc l X u⟫_ℂ‖ ^ 2
      ≤ ‖X‖ ^ 2 * (∑ m ∈ Finset.range l, ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2) +
          ‖X‖ ^ 2 * ∑ m ∈ s with ¬ m < l, ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 := add_le_add hs1 hs2
    _ = ‖X‖ ^ 2 * ∑ m ∈ Finset.range l ∪ s.filter (fun m ↦ ¬ m < l),
          ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 := by
        rw [← mul_add, Finset.sum_union hdisj]
    _ ≤ ‖X‖ ^ 2 * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_norm_sq_inner_modeEigenLp_le_app bc u _) (sq_nonneg _)
    _ = (‖X‖ * ‖u‖) ^ 2 := (mul_pow _ _ 2).symm

theorem norm_truncatedDiagTransform_le (bc : BoundaryType) (l : ℕ) :
    ‖truncatedDiagTransform bc l‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X)
    (norm_truncatedDiagTransform_apply_vec_le bc l X)

@[simp] theorem truncatedDiagTransform_rieszProj_self (bc : BoundaryType) (l m : ℕ) :
    truncatedDiagTransform bc l (rieszProj bc m) = rieszProj bc m := by
  refine ContinuousLinearMap.ext fun u ↦ (eigenHilbertBasis bc).repr.injective ?_
  ext j
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_truncatedDiagTransform_apply, rieszProj_apply, inner_smul_right]
  by_cases hj : j < l
  · simp only [hj, ↓reduceIte, rieszProj_apply, inner_smul_right,
      inner_modeEigenLp_truncatedRieszProj]
    by_cases hjm : j = m
    · subst hjm
      simp [hj]
    · simp [inner_modeEigenLp_of_ne bc hjm]
  · simp only [hj, ↓reduceIte, rieszProj_apply, inner_smul_right]
    by_cases hjm : j = m
    · subst hjm
      simp only [inner_modeEigenLp_self, mul_one, one_mul]
    · simp [inner_modeEigenLp_of_ne bc hjm]

/-- Section 7 lines 887–888: $\|J_l\|_{B(B(L^2(0, 1)))} = 1$. -/
theorem norm_truncatedDiagTransform_eq_one (bc : BoundaryType) (l : ℕ) :
    ‖truncatedDiagTransform bc l‖ = 1 := by
  refine le_antisymm (norm_truncatedDiagTransform_le bc l) ?_
  have h1 : (1 : ℝ) ≤ ‖truncatedDiagTransform bc l (rieszProj bc 0)‖ := by
    rw [truncatedDiagTransform_rieszProj_self]
    have hle := (rieszProj bc 0).le_opNorm (modeEigenLp bc 0)
    rwa [rieszProj_modeEigenLp_self, norm_modeEigenLp, mul_one] at hle
  have hproj : ‖rieszProj bc 0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [rieszProj_apply, norm_smul, norm_modeEigenLp, mul_one, one_mul]
    calc ‖⟪modeEigenLp bc 0, x⟫_ℂ‖
        ≤ ‖modeEigenLp bc 0‖ * ‖x‖ := norm_inner_le_norm _ _
      _ = ‖x‖ := by rw [norm_modeEigenLp, one_mul]
  calc (1 : ℝ)
      ≤ ‖truncatedDiagTransform bc l (rieszProj bc 0)‖ := h1
    _ ≤ ‖truncatedDiagTransform bc l‖ * ‖rieszProj bc 0‖ :=
        (truncatedDiagTransform bc l).le_opNorm _
    _ ≤ ‖truncatedDiagTransform bc l‖ * 1 :=
        mul_le_mul_of_nonneg_left hproj (norm_nonneg _)
    _ = ‖truncatedDiagTransform bc l‖ := mul_one _

/-- Tail spectral gap scale $\tilde{\gamma}_l$ bounding $\|\Gamma_l\| \le 2 / \tilde{\gamma}_l$:
equal to $\mathrm{basisMinGap}(bc, k)$ for $l = 0$ and
$\pi^{2k} (\mathrm{idx}(l))^{2k - 1} \le \gamma_l$ for $l \ge 1$. -/
noncomputable def tailSpectralBound (bc : BoundaryType) (k l : ℕ) : ℝ :=
  if l = 0 then basisMinGap bc k
  else Real.pi ^ (2 * k) * (modeNatIndex bc l : ℝ) ^ (2 * k - 1)

theorem tailSpectralBound_zero (bc : BoundaryType) (k : ℕ) :
    tailSpectralBound bc k 0 = basisMinGap bc k := by rfl

theorem tailSpectralBound_of_pos (bc : BoundaryType) (k : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    tailSpectralBound bc k l =
      Real.pi ^ (2 * k) * (modeNatIndex bc l : ℝ) ^ (2 * k - 1) := by
  have hne : l ≠ 0 := by omega
  simp [tailSpectralBound, hne]

theorem modeNatIndex_ge_self (bc : BoundaryType) (n : ℕ) : n ≤ modeNatIndex bc n := by
  cases bc with
  | dirichlet => rw [modeNatIndex_dirichlet]; omega
  | neumann => rw [modeNatIndex_neumann]

private lemma modeNatIndex_sub_eq (bc : BoundaryType) (m j : ℕ) :
    (modeNatIndex bc m : ℝ) - (modeNatIndex bc j : ℝ) = (m : ℝ) - (j : ℝ) := by
  cases bc with
  | dirichlet =>
    rw [modeNatIndex_dirichlet, modeNatIndex_dirichlet]
    push_cast
    ring
  | neumann =>
    rw [modeNatIndex_neumann, modeNatIndex_neumann]

private lemma modeNatIndex_mono (bc : BoundaryType) {a b : ℕ} (hab : a ≤ b) :
    modeNatIndex bc a ≤ modeNatIndex bc b := by
  cases bc with
  | dirichlet =>
    rw [modeNatIndex_dirichlet, modeNatIndex_dirichlet]
    omega
  | neumann =>
    rw [modeNatIndex_neumann, modeNatIndex_neumann]
    exact hab

theorem tailSpectralBound_pos (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (l : ℕ) :
    0 < tailSpectralBound bc k l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact basisMinGap_pos bc hk
  · rw [tailSpectralBound_of_pos bc k hl]
    have hidx : 1 ≤ modeNatIndex bc l := (Nat.succ_le_of_lt hl).trans (modeNatIndex_ge_self bc l)
    have hidx_pos : (0 : ℝ) < (modeNatIndex bc l : ℝ) := by exact_mod_cast hidx
    positivity

private lemma sub_mul_pow_pred_le_pow_sub_pow {d : ℕ} (hd : 1 ≤ d) {a b : ℕ} (hba : b ≤ a) :
    ((a : ℝ) - (b : ℝ)) * (a : ℝ) ^ (d - 1) ≤ (a : ℝ) ^ d - (b : ℝ) ^ d := by
  have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
  have hle : (b : ℝ) ^ (d - 1) ≤ (a : ℝ) ^ (d - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg b) (by exact_mod_cast hba) (d - 1)
  have hmul : (b : ℝ) * (b : ℝ) ^ (d - 1) ≤ (b : ℝ) * (a : ℝ) ^ (d - 1) :=
    mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg b)
  calc ((a : ℝ) - (b : ℝ)) * (a : ℝ) ^ (d - 1)
      = (a : ℝ) * (a : ℝ) ^ (d - 1) - (b : ℝ) * (a : ℝ) ^ (d - 1) := by ring
    _ ≤ (a : ℝ) * (a : ℝ) ^ (d - 1) - (b : ℝ) * (b : ℝ) ^ (d - 1) := by linarith
    _ = (a : ℝ) ^ d - (b : ℝ) ^ d := by
        conv_rhs => rw [hd_eq, pow_succ', pow_succ']

private lemma abs_sub_mul_tailSpectralBound_le_abs_modeEigenvalue_sub
    (bc : BoundaryType) {k : ℕ} (hk : 0 < k) {l m j : ℕ}
    (hblk : ¬ (m < l ∧ j < l)) :
    |(m : ℝ) - (j : ℝ)| * tailSpectralBound bc k l ≤
      |modeEigenvalue bc k m - modeEigenvalue bc k j| := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [tailSpectralBound_zero]
    exact abs_sub_mul_basisMinGap_le_abs_modeEigenvalue_sub bc hk m j
  · rw [tailSpectralBound_of_pos bc k hl]
    have h1 : ∀ a b : ℕ, b ≤ a → l ≤ a →
        ((a : ℝ) - (b : ℝ)) * (Real.pi ^ (2 * k) * (modeNatIndex bc l : ℝ) ^ (2 * k - 1)) ≤
          modeEigenvalue bc k a - modeEigenvalue bc k b := fun a b hba hla ↦ by
      rw [modeEigenvalue_def, modeEigenvalue_def,
        unperturbedEigenvalue_eq_pi_pow_mul_nat_pow,
        unperturbedEigenvalue_eq_pi_pow_mul_nat_pow, ← mul_sub]
      have hidx_ba : modeNatIndex bc b ≤ modeNatIndex bc a := modeNatIndex_mono bc hba
      have hidx_la : modeNatIndex bc l ≤ modeNatIndex bc a := modeNatIndex_mono bc hla
      have hpow_la : (modeNatIndex bc l : ℝ) ^ (2 * k - 1) ≤
          (modeNatIndex bc a : ℝ) ^ (2 * k - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hidx_la) _
      have hsub_ge : (0 : ℝ) ≤ (a : ℝ) - (b : ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast hba)
      calc ((a : ℝ) - (b : ℝ)) * (Real.pi ^ (2 * k) * (modeNatIndex bc l : ℝ) ^ (2 * k - 1))
          = Real.pi ^ (2 * k) * (((a : ℝ) - (b : ℝ)) * (modeNatIndex bc l : ℝ) ^ (2 * k - 1)) := by
            ring
        _ ≤ Real.pi ^ (2 * k) *
              (((a : ℝ) - (b : ℝ)) * (modeNatIndex bc a : ℝ) ^ (2 * k - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_la hsub_ge) (by positivity)
        _ = Real.pi ^ (2 * k) * (((modeNatIndex bc a : ℝ) - (modeNatIndex bc b : ℝ)) *
              (modeNatIndex bc a : ℝ) ^ (2 * k - 1)) := by
            rw [modeNatIndex_sub_eq]
        _ ≤ Real.pi ^ (2 * k) *
              ((modeNatIndex bc a : ℝ) ^ (2 * k) - (modeNatIndex bc b : ℝ) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left
              (sub_mul_pow_pred_le_pow_sub_pow (by omega) hidx_ba) (by positivity)
    rcases le_total j m with hjm | hmj
    · have hlm : l ≤ m := by omega
      have hstep := h1 m j hjm hlm
      have hnonneg : (0 : ℝ) ≤ (m : ℝ) - (j : ℝ) := sub_nonneg.mpr (by exact_mod_cast hjm)
      have hprod_nonneg : 0 ≤ ((m : ℝ) - (j : ℝ)) *
          (Real.pi ^ (2 * k) * (modeNatIndex bc l : ℝ) ^ (2 * k - 1)) :=
        mul_nonneg hnonneg (by positivity)
      rw [abs_of_nonneg hnonneg, abs_of_nonneg (hprod_nonneg.trans hstep)]
      exact hstep
    · have hlj : l ≤ j := by omega
      have hstep := h1 j m hmj hlj
      have hnonneg : (0 : ℝ) ≤ (j : ℝ) - (m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hmj)
      have hprod_nonneg : 0 ≤ ((j : ℝ) - (m : ℝ)) *
          (Real.pi ^ (2 * k) * (modeNatIndex bc l : ℝ) ^ (2 * k - 1)) :=
        mul_nonneg hnonneg (by positivity)
      rw [abs_sub_comm (m : ℝ) (j : ℝ), abs_sub_comm (modeEigenvalue bc k m),
        abs_of_nonneg hnonneg, abs_of_nonneg (hprod_nonneg.trans hstep)]
      exact hstep

private noncomputable def invSqSumApp (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1) ^ 2

private lemma invSqSumApp_le_two (N : ℕ) : invSqSumApp N ≤ 2 := by
  have hterm : ∀ i : ℕ, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤
      (2 : ℝ) / ((i : ℝ) + 1) - (2 : ℝ) / ((i : ℝ) + 2) := fun i ↦ by
    have h1 : 0 < (i : ℝ) + 1 := by positivity
    have h2 : 0 < (i : ℝ) + 2 := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos h1 h2)]
    nlinarith
  have htele := Finset.sum_range_sub' (fun i : ℕ ↦ (2 : ℝ) / ((i : ℝ) + 1)) N
  have hcongr : ∑ i ∈ Finset.range N, ((2 : ℝ) / ((i : ℝ) + 1) - (2 : ℝ) / ((i : ℝ) + 2)) =
      ∑ i ∈ Finset.range N, ((2 : ℝ) / ((i : ℝ) + 1) - (2 : ℝ) / (((i + 1 : ℕ) : ℝ) + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hpos : 0 ≤ (2 : ℝ) / ((N : ℝ) + 1) := by positivity
  have h0 : (2 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 2 := by norm_num
  calc invSqSumApp N
      ≤ ∑ i ∈ Finset.range N, ((2 : ℝ) / ((i : ℝ) + 1) - (2 : ℝ) / ((i : ℝ) + 2)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (2 : ℝ) / (((0 : ℕ) : ℝ) + 1) - (2 : ℝ) / ((N : ℝ) + 1) := by rw [hcongr, htele]
    _ ≤ 2 := by linarith

private noncomputable def offDiagInvSqApp (j m : ℕ) : ℝ :=
  if m = j then 0 else 1 / ((m : ℝ) - (j : ℝ)) ^ 2

private lemma offDiagInvSqApp_nonneg (j m : ℕ) : 0 ≤ offDiagInvSqApp j m := by
  unfold offDiagInvSqApp
  split_ifs <;> positivity

private lemma sum_offDiagInvSqApp_range_self (j : ℕ) :
    ∑ m ∈ Finset.range j, offDiagInvSqApp j m = invSqSumApp j := by
  rw [invSqSumApp, ← Finset.sum_range_reflect (fun i ↦ (1 : ℝ) / ((i : ℝ) + 1) ^ 2) j]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hlt : m < j := Finset.mem_range.mp hm
  simp only [offDiagInvSqApp, hlt.ne, ↓reduceIte]
  have hsub : ((j - 1 - m : ℕ) : ℝ) + 1 = (j : ℝ) - (m : ℝ) := by
    have h1 : j - 1 - m + 1 = j - m := by omega
    exact_mod_cast (congrArg (Nat.cast : ℕ → ℝ) h1).trans (Nat.cast_sub hlt.le)
  rw [hsub, ← neg_sq, neg_sub]

private lemma sum_offDiagInvSqApp_range_add (j N : ℕ) :
    ∑ m ∈ Finset.range (j + 1 + N), offDiagInvSqApp j m =
      (∑ m ∈ Finset.range j, offDiagInvSqApp j m) + invSqSumApp N := by
  induction N with
  | zero =>
    simp [offDiagInvSqApp, invSqSumApp, Finset.sum_range_succ]
  | succ N ih =>
    have hinv : invSqSumApp (N + 1) = invSqSumApp N + (1 : ℝ) / ((N : ℝ) + 1) ^ 2 :=
      Finset.sum_range_succ _ N
    rw [Nat.add_succ, Finset.sum_range_succ, ih, hinv, ← add_assoc]
    congr 1
    have hne : j + 1 + N ≠ j := by omega
    simp only [offDiagInvSqApp, hne, ↓reduceIte]
    have hsub : ((j + 1 + N : ℕ) : ℝ) - (j : ℝ) = (N : ℝ) + 1 := by
      push_cast
      ring
    rw [hsub]

private lemma sum_offDiagInvSqApp_le_four (j : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, offDiagInvSqApp j m ≤ 4 := by
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.range (j + 1 + N) := fun m hm ↦ by
    rw [Finset.mem_range]
    have hle : m ≤ s.sup id := Finset.le_sup (f := id) hm
    omega
  calc ∑ m ∈ s, offDiagInvSqApp j m
      ≤ ∑ m ∈ Finset.range (j + 1 + N), offDiagInvSqApp j m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ offDiagInvSqApp_nonneg j m
    _ = invSqSumApp j + invSqSumApp N := by
        rw [sum_offDiagInvSqApp_range_add, sum_offDiagInvSqApp_range_self]
    _ ≤ 2 + 2 := add_le_add (invSqSumApp_le_two j) (invSqSumApp_le_two N)
    _ = 4 := by norm_num

private noncomputable def truncatedAuxCoeff (bc : BoundaryType) (k l m : ℕ)
    (u : L2UnitInterval) (j : ℕ) : ℂ :=
  if m = j ∨ (m < l ∧ j < l) then 0
  else ⟪modeEigenLp bc j, u⟫_ℂ / ((modeEigenvalue bc k m : ℂ) - (modeEigenvalue bc k j : ℂ))

private lemma norm_modeEigenvalue_sub_eq_app (bc : BoundaryType) (k m j : ℕ) :
    ‖(modeEigenvalue bc k m : ℂ) - (modeEigenvalue bc k j : ℂ)‖ =
      |modeEigenvalue bc k m - modeEigenvalue bc k j| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_sq_truncatedAuxCoeff_le_offDiagInvSq (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (l m : ℕ) (u : L2UnitInterval) (j : ℕ) :
    ‖truncatedAuxCoeff bc k l m u j‖ ^ 2 ≤
      (tailSpectralBound bc k l)⁻¹ ^ 2 * offDiagInvSqApp j m * ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by
  unfold truncatedAuxCoeff offDiagInvSqApp
  by_cases hcond : m = j ∨ (m < l ∧ j < l)
  · simp only [hcond, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    by_cases hmj : m = j <;> simp only [hmj, ↓reduceIte] <;> positivity
  · have hmj : m ≠ j := fun h ↦ hcond (Or.inl h)
    have hnot_blk : ¬ (m < l ∧ j < l) := fun h ↦ hcond (Or.inr h)
    simp only [hmj, hnot_blk, or_self, ↓reduceIte, norm_div, norm_modeEigenvalue_sub_eq_app]
    have hgap_pos : 0 < tailSpectralBound bc k l := tailSpectralBound_pos bc hk l
    have hdiff_pos : 0 < |(m : ℝ) - (j : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hmj))
    have hsep := abs_sub_mul_tailSpectralBound_le_abs_modeEigenvalue_sub bc hk hnot_blk
    have hinv : |modeEigenvalue bc k m - modeEigenvalue bc k j|⁻¹ ≤
        (|(m : ℝ) - (j : ℝ)| * tailSpectralBound bc k l)⁻¹ :=
      inv_anti₀ (mul_pos hdiff_pos hgap_pos) hsep
    have hinv_sq : (|modeEigenvalue bc k m - modeEigenvalue bc k j|⁻¹) ^ 2 ≤
        (tailSpectralBound bc k l)⁻¹ ^ 2 * (1 / ((m : ℝ) - (j : ℝ)) ^ 2) := by
      calc (|modeEigenvalue bc k m - modeEigenvalue bc k j|⁻¹) ^ 2
          ≤ ((|(m : ℝ) - (j : ℝ)| * tailSpectralBound bc k l)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hinv 2
        _ = (tailSpectralBound bc k l)⁻¹ ^ 2 * (1 / |(m : ℝ) - (j : ℝ)| ^ 2) := by
            rw [mul_inv, mul_pow]
            ring
        _ = (tailSpectralBound bc k l)⁻¹ ^ 2 * (1 / ((m : ℝ) - (j : ℝ)) ^ 2) := by
            rw [sq_abs]
    calc (‖⟪modeEigenLp bc j, u⟫_ℂ‖ / |modeEigenvalue bc k m - modeEigenvalue bc k j|) ^ 2
        = (|modeEigenvalue bc k m - modeEigenvalue bc k j|⁻¹) ^ 2 *
            ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by
          rw [div_eq_inv_mul, mul_pow]
      _ ≤ (tailSpectralBound bc k l)⁻¹ ^ 2 * (1 / ((m : ℝ) - (j : ℝ)) ^ 2) *
            ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)

private lemma sum_norm_sq_truncatedAuxCoeff_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (l m : ℕ) (u : L2UnitInterval) (s : Finset ℕ) :
    ∑ j ∈ s, ‖truncatedAuxCoeff bc k l m u j‖ ^ 2 ≤
      ((tailSpectralBound bc k l)⁻¹ * ‖u‖) ^ 2 := by
  calc ∑ j ∈ s, ‖truncatedAuxCoeff bc k l m u j‖ ^ 2
      ≤ ∑ j ∈ s,
          ((tailSpectralBound bc k l)⁻¹ ^ 2 * offDiagInvSqApp j m *
            ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ norm_sq_truncatedAuxCoeff_le_offDiagInvSq bc hk l m u j
    _ ≤ ∑ j ∈ s, ((tailSpectralBound bc k l)⁻¹ ^ 2 * 1 * ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          (sq_nonneg _)
        unfold offDiagInvSqApp
        split_ifs with hmj
        · exact zero_le_one
        · have hge : (1 : ℝ) ≤ ((m : ℝ) - (j : ℝ)) ^ 2 := by
            have h1 : (1 : ℝ) ≤ |(m : ℝ) - (j : ℝ)| := by
              have hne : (m : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by omega)
              have habs : (1 : ℤ) ≤ |(m : ℤ) - (j : ℤ)| := Int.one_le_abs hne
              exact_mod_cast habs
            calc (1 : ℝ) = 1 ^ 2 := by norm_num
              _ ≤ |(m : ℝ) - (j : ℝ)| ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
              _ = ((m : ℝ) - (j : ℝ)) ^ 2 := sq_abs _
          exact div_le_self zero_le_one hge
    _ = ((tailSpectralBound bc k l)⁻¹) ^ 2 * ∑ j ∈ s, ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by
        simp_rw [mul_one, ← Finset.mul_sum]
    _ ≤ ((tailSpectralBound bc k l)⁻¹) ^ 2 * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_norm_sq_inner_modeEigenLp_le_app bc u s) (sq_nonneg _)
    _ = ((tailSpectralBound bc k l)⁻¹ * ‖u‖) ^ 2 := (mul_pow _ _ 2).symm

private lemma memℓp_truncatedAuxCoeff (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (l m : ℕ)
    (u : L2UnitInterval) : Memℓp (truncatedAuxCoeff bc k l m u) 2 :=
  memℓp_gen' (C := ((tailSpectralBound bc k l)⁻¹ * ‖u‖) ^ 2) fun s ↦ by
    simpa only [rpow_two_toReal_app] using sum_norm_sq_truncatedAuxCoeff_le bc hk l m u s

private noncomputable def truncatedAuxVec (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (l m : ℕ)
    (u : L2UnitInterval) : L2UnitInterval :=
  (eigenHilbertBasis bc).repr.symm
    ⟨truncatedAuxCoeff bc k l m u, memℓp_truncatedAuxCoeff bc hk l m u⟩

private lemma inner_modeEigenLp_truncatedAuxVec (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (l m : ℕ) (u : L2UnitInterval) (j : ℕ) :
    ⟪modeEigenLp bc j, truncatedAuxVec bc hk l m u⟫_ℂ = truncatedAuxCoeff bc k l m u j := by
  rw [← eigenHilbertBasis_repr_apply, truncatedAuxVec, LinearIsometryEquiv.apply_symm_apply]

private lemma hasSum_norm_sq_truncatedAuxCoeff (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (l m : ℕ) (u : L2UnitInterval) :
    HasSum (fun j : ℕ ↦ ‖truncatedAuxCoeff bc k l m u j‖ ^ 2)
      (‖truncatedAuxVec bc hk l m u‖ ^ 2) := by
  rw [truncatedAuxVec, LinearIsometryEquiv.norm_map]
  have h := lp.hasSum_norm (p := 2) (by norm_num)
    (⟨truncatedAuxCoeff bc k l m u, memℓp_truncatedAuxCoeff bc hk l m u⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
  simpa only [rpow_two_toReal_app] using h

private lemma hasSum_norm_sq_inner_modeEigenLp_app (bc : BoundaryType) (u : L2UnitInterval) :
    HasSum (fun i : ℕ ↦ ‖⟪modeEigenLp bc i, u⟫_ℂ‖ ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) ((eigenHilbertBasis bc).repr u)
  simpa only [rpow_two_toReal_app, LinearIsometryEquiv.norm_map, eigenHilbertBasis_repr_apply]
    using h

private lemma inner_modeEigenLp_apply_eq_tsum (bc : BoundaryType)
    (T : L2UnitInterval →L[ℂ] L2UnitInterval) (m : ℕ) (w : L2UnitInterval) :
    ⟪modeEigenLp bc m, T w⟫_ℂ =
      ∑' j : ℕ, ⟪modeEigenLp bc m, T (modeEigenLp bc j)⟫_ℂ * ⟪modeEigenLp bc j, w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left,
    ← (eigenHilbertBasis bc).repr.inner_map_map, lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  simp only [eigenHilbertBasis_repr_apply, RCLike.inner_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  ring

private lemma inner_modeEigenLp_truncatedFriedrichsTransform_apply_eq (bc : BoundaryType)
    {k : ℕ} (hk : 0 < k) (l : ℕ) (X : L2UnitInterval →L[ℂ] L2UnitInterval)
    (u : L2UnitInterval) (m : ℕ) :
    ⟪modeEigenLp bc m, truncatedFriedrichsTransform bc k l X u⟫_ℂ =
      ⟪modeEigenLp bc m, X (truncatedAuxVec bc hk l m u)⟫_ℂ := by
  rw [inner_modeEigenLp_apply_eq_tsum bc (truncatedFriedrichsTransform bc k l X) m u,
    inner_modeEigenLp_apply_eq_tsum bc X m (truncatedAuxVec bc hk l m u)]
  refine tsum_congr fun j ↦ ?_
  rw [inner_modeEigenLp_truncatedFriedrichsTransform, inner_modeEigenLp_truncatedAuxVec,
    truncatedAuxCoeff]
  split_ifs <;> ring

private lemma sum_norm_sq_truncatedAuxVec_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (l : ℕ) (u : L2UnitInterval) (s : Finset ℕ) :
    ∑ m ∈ s, ‖truncatedAuxVec bc hk l m u‖ ^ 2 ≤
      ((2 / tailSpectralBound bc k l) * ‖u‖) ^ 2 := by
  have hsum_m : ∀ m : ℕ, ‖truncatedAuxVec bc hk l m u‖ ^ 2 =
      ∑' j : ℕ, ‖truncatedAuxCoeff bc k l m u j‖ ^ 2 :=
    fun m ↦ (hasSum_norm_sq_truncatedAuxCoeff bc hk l m u).tsum_eq.symm
  have hsumm_m : ∀ m ∈ s, Summable (fun j : ℕ ↦ ‖truncatedAuxCoeff bc k l m u j‖ ^ 2) :=
    fun m _ ↦ (hasSum_norm_sq_truncatedAuxCoeff bc hk l m u).summable
  have hsumm_u : Summable (fun j : ℕ ↦ ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2) :=
    (hasSum_norm_sq_inner_modeEigenLp_app bc u).summable
  rw [Finset.sum_congr rfl fun m _ ↦ hsum_m m, ← Summable.tsum_finsetSum hsumm_m]
  calc ∑' j : ℕ, ∑ m ∈ s, ‖truncatedAuxCoeff bc k l m u j‖ ^ 2
      ≤ ∑' j : ℕ, ((2 / tailSpectralBound bc k l) ^ 2 * ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun j ↦ ?_)
          (summable_sum hsumm_m) (hsumm_u.mul_left ((2 / tailSpectralBound bc k l) ^ 2))
        calc ∑ m ∈ s, ‖truncatedAuxCoeff bc k l m u j‖ ^ 2
            ≤ ∑ m ∈ s, ((tailSpectralBound bc k l)⁻¹ ^ 2 * offDiagInvSqApp j m *
                ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2) :=
              Finset.sum_le_sum fun m _ ↦
                norm_sq_truncatedAuxCoeff_le_offDiagInvSq bc hk l m u j
          _ = (tailSpectralBound bc k l)⁻¹ ^ 2 * (∑ m ∈ s, offDiagInvSqApp j m) *
                ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ (tailSpectralBound bc k l)⁻¹ ^ 2 * 4 * ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (sum_offDiagInvSqApp_le_four j s) (sq_nonneg _))
                (sq_nonneg _)
          _ = (2 / tailSpectralBound bc k l) ^ 2 * ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by ring
    _ = (2 / tailSpectralBound bc k l) ^ 2 * ∑' j : ℕ, ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 :=
        tsum_mul_left
    _ = ((2 / tailSpectralBound bc k l) * ‖u‖) ^ 2 := by
        rw [(hasSum_norm_sq_inner_modeEigenLp_app bc u).tsum_eq, mul_pow]

theorem norm_truncatedFriedrichsTransform_apply_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (l : ℕ) (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    ‖truncatedFriedrichsTransform bc k l X‖ ≤ (2 / tailSpectralBound bc k l) * ‖X‖ := by
  have hgap : 0 < tailSpectralBound bc k l := tailSpectralBound_pos bc hk l
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [← (eigenHilbertBasis bc).repr.norm_map]
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦ ?_
  simp only [rpow_two_toReal_app, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_truncatedFriedrichsTransform_apply_eq bc hk l X u]
  calc ∑ m ∈ s, ‖⟪modeEigenLp bc m, X (truncatedAuxVec bc hk l m u)⟫_ℂ‖ ^ 2
      ≤ ∑ m ∈ s, ‖X‖ ^ 2 * ‖truncatedAuxVec bc hk l m u‖ ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have h1 : ‖⟪modeEigenLp bc m, X (truncatedAuxVec bc hk l m u)⟫_ℂ‖ ≤
            ‖X‖ * ‖truncatedAuxVec bc hk l m u‖ := by
          calc ‖⟪modeEigenLp bc m, X (truncatedAuxVec bc hk l m u)⟫_ℂ‖
              ≤ ‖modeEigenLp bc m‖ * ‖X (truncatedAuxVec bc hk l m u)‖ := norm_inner_le_norm _ _
            _ = ‖X (truncatedAuxVec bc hk l m u)‖ := by rw [norm_modeEigenLp, one_mul]
            _ ≤ ‖X‖ * ‖truncatedAuxVec bc hk l m u‖ := X.le_opNorm _
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
    _ = ‖X‖ ^ 2 * ∑ m ∈ s, ‖truncatedAuxVec bc hk l m u‖ ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ ‖X‖ ^ 2 * ((2 / tailSpectralBound bc k l) * ‖u‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_norm_sq_truncatedAuxVec_le bc hk l u s) (sq_nonneg _)
    _ = (2 / tailSpectralBound bc k l * ‖X‖ * ‖u‖) ^ 2 := by ring

/-- Section 7 lines 887–888 & Equation `(7.1)` (line 908):
$\|\Gamma_l\|_{B(B(L^2(0, 1)))} \le 2 / \mathrm{tailSpectralBound}(bc, k, l)$. -/
theorem norm_truncatedFriedrichsTransform_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (l : ℕ) :
    ‖truncatedFriedrichsTransform bc k l‖ ≤ 2 / tailSpectralBound bc k l := by
  have hgap : 0 < tailSpectralBound bc k l := tailSpectralBound_pos bc hk l
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_truncatedFriedrichsTransform_apply_le bc hk l)

/-- Equation `(7.1)` (lines 907–910): under
$\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$ with $\alpha \in (0, 1)$,
$\|J_l\| \|\mathcal{B}(\alpha)\| \|\Gamma_l\| \le 2 c_0 / \tilde{\gamma}_l$. -/
theorem norm_truncatedDiagTransform_mul_perturbationOp_mul_truncatedFriedrichsTransform_le
    (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (l : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) :
    ‖truncatedDiagTransform bc l‖ * ‖perturbationOp V α‖ *
      ‖truncatedFriedrichsTransform bc k l‖ ≤
      2 * c₀ / tailSpectralBound bc k l := by
  have hc0 : 0 ≤ c₀ := (norm_nonneg (perturbationOp V α)).trans (norm_perturbationOp_le hα hV)
  have hgap : 0 < tailSpectralBound bc k l := tailSpectralBound_pos bc hk l
  have hJ : ‖truncatedDiagTransform bc l‖ ≤ 1 := norm_truncatedDiagTransform_le bc l
  have hB : ‖perturbationOp V α‖ ≤ c₀ := norm_perturbationOp_le hα hV
  have hΓ : ‖truncatedFriedrichsTransform bc k l‖ ≤ 2 / tailSpectralBound bc k l :=
    norm_truncatedFriedrichsTransform_le bc hk l
  have hJB : ‖truncatedDiagTransform bc l‖ * ‖perturbationOp V α‖ ≤ 1 * c₀ :=
    mul_le_mul hJ hB (norm_nonneg _) zero_le_one
  calc ‖truncatedDiagTransform bc l‖ * ‖perturbationOp V α‖ *
        ‖truncatedFriedrichsTransform bc k l‖
      ≤ (1 * c₀) * (2 / tailSpectralBound bc k l) :=
        mul_le_mul hJB hΓ (norm_nonneg _) (by positivity)
    _ = 2 * c₀ / tailSpectralBound bc k l := by ring

theorem norm_truncatedFriedrichsTransform_modeEigenLp_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (l : ℕ) (X : L2UnitInterval →L[ℂ] L2UnitInterval) (n : ℕ) :
    ‖truncatedFriedrichsTransform bc k l X (modeEigenLp bc n)‖ ≤
      ‖X (modeEigenLp bc n)‖ / modeSpectralGap bc k n := by
  have hgap : 0 < modeSpectralGap bc k n := modeSpectralGap_pos bc hk n
  rw [div_eq_inv_mul, ← (eigenHilbertBasis bc).repr.norm_map]
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦ ?_
  simp only [rpow_two_toReal_app, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_truncatedFriedrichsTransform]
  calc ∑ m ∈ s, ‖if m = n ∨ (m < l ∧ n < l) then (0 : ℂ)
        else ⟪modeEigenLp bc m, X (modeEigenLp bc n)⟫_ℂ /
          ((modeEigenvalue bc k m : ℂ) - (modeEigenvalue bc k n : ℂ))‖ ^ 2
      ≤ ∑ m ∈ s, ((modeSpectralGap bc k n)⁻¹ *
          ‖⟪modeEigenLp bc m, X (modeEigenLp bc n)⟫_ℂ‖) ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        by_cases hcond : m = n ∨ (m < l ∧ n < l)
        · simp only [hcond, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact sq_nonneg _
        · simp only [hcond, ↓reduceIte]
          have hmn : m ≠ n := fun h ↦ hcond (Or.inl h)
          rw [norm_div, norm_modeEigenvalue_sub_eq_app, div_eq_inv_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact inv_anti₀ hgap (modeSpectralGap_le_abs_sub bc hk hmn)
    _ = ((modeSpectralGap bc k n)⁻¹) ^ 2 *
          ∑ m ∈ s, ‖⟪modeEigenLp bc m, X (modeEigenLp bc n)⟫_ℂ‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
    _ ≤ ((modeSpectralGap bc k n)⁻¹) ^ 2 * ‖X (modeEigenLp bc n)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_norm_sq_inner_modeEigenLp_le_app bc (X (modeEigenLp bc n)) s) (sq_nonneg _)
    _ = ((modeSpectralGap bc k n)⁻¹ * ‖X (modeEigenLp bc n)‖) ^ 2 := (mul_pow _ _ 2).symm

/-! ### Section 4: Admissibility of $(B(L^2(0, 1)), J_l, \Gamma_l)$ (Section 7, Lines 890–894) -/

@[simp] theorem truncatedDiagTransform_idempotent (bc : BoundaryType) (l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    truncatedDiagTransform bc l (truncatedDiagTransform bc l X) =
      truncatedDiagTransform bc l X := by
  rw [truncatedDiagTransform_def, blockProjTransform_truncatedDiagTransform]
  have hsub : truncatedDiagTransform bc l X - blockProjTransform bc l X =
      diagTransform bc (X - blockProjTransform bc l X) :=
    add_sub_cancel_right _ _
  rw [hsub, diagTransform_idempotent, ← truncatedDiagTransform_def]

@[simp] theorem truncatedDiagTransform_comp_self (bc : BoundaryType) (l : ℕ) :
    (truncatedDiagTransform bc l).comp (truncatedDiagTransform bc l) =
      truncatedDiagTransform bc l :=
  ContinuousLinearMap.ext (truncatedDiagTransform_idempotent bc l)

@[simp] theorem truncatedDiagTransform_comp_truncatedFriedrichsTransform
    (bc : BoundaryType) (k l : ℕ) (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    truncatedDiagTransform bc l (truncatedFriedrichsTransform bc k l X) = 0 := by
  rw [truncatedDiagTransform_def, blockProjTransform_truncatedFriedrichsTransform, sub_zero,
    add_zero, truncatedFriedrichsTransform_def, diagTransform_comp_friedrichsTransform]

@[simp] theorem truncatedFriedrichsTransform_comp_truncatedDiagTransform
    (bc : BoundaryType) (k l : ℕ) (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    truncatedFriedrichsTransform bc k l (truncatedDiagTransform bc l X) = 0 := by
  rw [truncatedFriedrichsTransform_def, blockProjTransform_truncatedDiagTransform]
  have hsub : truncatedDiagTransform bc l X - blockProjTransform bc l X =
      diagTransform bc (X - blockProjTransform bc l X) :=
    add_sub_cancel_right _ _
  rw [hsub, friedrichsTransform_comp_diagTransform]

theorem truncatedDiagTransform_comm_truncatedRieszProj (bc : BoundaryType) (l : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    (truncatedDiagTransform bc l X).comp (truncatedRieszProj bc l) =
      (truncatedRieszProj bc l).comp (truncatedDiagTransform bc l X) := by
  refine ContinuousLinearMap.ext fun u ↦ (eigenHilbertBasis bc).repr.injective ?_
  ext m
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inner_modeEigenLp_truncatedDiagTransform_apply, inner_modeEigenLp_truncatedRieszProj,
    inner_modeEigenLp_truncatedRieszProj]
  have h1 : truncatedRieszProj bc l (truncatedRieszProj bc l u) = truncatedRieszProj bc l u :=
    congrFun (congrArg DFunLike.coe (truncatedRieszProj_comp_self bc l)) u
  by_cases hm : m < l
  · simp only [hm, ↓reduceIte, h1, inner_modeEigenLp_truncatedDiagTransform_apply]
  · simp only [hm, ↓reduceIte, mul_zero]

theorem truncatedDiagTransform_comm_rieszProj_of_le (bc : BoundaryType) {l n : ℕ} (hn : l ≤ n)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    (truncatedDiagTransform bc l X).comp (rieszProj bc n) =
      (rieszProj bc n).comp (truncatedDiagTransform bc l X) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hnot : ¬ n < l := not_lt.mpr hn
  simp only [ContinuousLinearMap.comp_apply, rieszProj_apply, map_smul,
    truncatedDiagTransform_modeEigenLp_of_le bc hn X,
    inner_modeEigenLp_truncatedDiagTransform_apply, hnot, ↓reduceIte, smul_smul, mul_comm]

@[simp] theorem truncatedDiagTransform_truncatedFriedrichsTransform_mul_truncatedDiagTransform
    (bc : BoundaryType) (k l : ℕ) (X Y : L2UnitInterval →L[ℂ] L2UnitInterval) :
    truncatedDiagTransform bc l
      ((truncatedFriedrichsTransform bc k l X).comp (truncatedDiagTransform bc l Y)) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ (eigenHilbertBasis bc).repr.injective ?_
  ext m
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply, zero_apply, inner_zero_right,
    inner_modeEigenLp_truncatedDiagTransform_apply]
  by_cases hm : m < l
  · simp only [hm, ↓reduceIte, ContinuousLinearMap.comp_apply]
    have hcomm : truncatedDiagTransform bc l Y (truncatedRieszProj bc l u) =
        truncatedRieszProj bc l (truncatedDiagTransform bc l Y u) :=
      congrFun (congrArg DFunLike.coe (truncatedDiagTransform_comm_truncatedRieszProj bc l Y)) u
    rw [hcomm]
    have hblk := congrArg (fun T : L2UnitInterval →L[ℂ] L2UnitInterval ↦
      ⟪modeEigenLp bc m, T (truncatedDiagTransform bc l Y u)⟫_ℂ)
      (blockProjTransform_truncatedFriedrichsTransform bc k l X)
    rw [zero_apply, inner_zero_right, inner_modeEigenLp_blockProjTransform_apply] at hblk
    simpa only [hm, ↓reduceIte] using hblk
  · have hle : l ≤ m := not_lt.mp hm
    simp only [hm, ↓reduceIte, ContinuousLinearMap.comp_apply,
      truncatedDiagTransform_modeEigenLp_of_le bc hle Y, map_smul, inner_smul_right,
      inner_modeEigenLp_truncatedFriedrichsTransform, true_or, mul_zero, zero_mul]

theorem truncatedFriedrichsTransform_mem_unperturbedOpDomain (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) (l : ℕ) (X : L2UnitInterval →L[ℂ] L2UnitInterval)
    (u : (unperturbedOp bc k).domain) :
    truncatedFriedrichsTransform bc k l X (u : L2UnitInterval) ∈ (unperturbedOp bc k).domain :=
  friedrichsTransform_mem_unperturbedOpDomain bc hk (X - blockProjTransform bc l X) u

theorem unperturbedOp_truncatedFriedrichsTransform_comm (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (l : ℕ) (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : (unperturbedOp bc k).domain) :
    unperturbedOp bc k ⟨truncatedFriedrichsTransform bc k l X (u : L2UnitInterval),
      truncatedFriedrichsTransform_mem_unperturbedOpDomain bc hk l X u⟩ -
      truncatedFriedrichsTransform bc k l X (unperturbedOp bc k u) =
      (X - truncatedDiagTransform bc l X) (u : L2UnitInterval) := by
  have h := unperturbedOp_friedrichsTransform_comm bc hk (X - blockProjTransform bc l X) u
  have heq : (X - blockProjTransform bc l X) -
      diagTransform bc (X - blockProjTransform bc l X) =
      X - truncatedDiagTransform bc l X := by
    rw [truncatedDiagTransform_def, sub_add_eq_sub_sub, sub_right_comm]
  rwa [heq] at h

theorem mem_unperturbedOpDomain_iff_one_add_truncatedFriedrichsTransform
    (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (l : ℕ)
    {X : L2UnitInterval →L[ℂ] L2UnitInterval}
    (hX : ‖truncatedFriedrichsTransform bc k l X‖ < 1) (u : L2UnitInterval) :
    u ∈ (unperturbedOp bc k).domain ↔
      (1 + truncatedFriedrichsTransform bc k l X) u ∈ (unperturbedOp bc k).domain := by
  rw [unperturbedOp_domain, truncatedFriedrichsTransform_def]
  exact mem_unperturbedOpDomain_iff_one_add_friedrichsTransform bc hk hX u

/-- Uniqueness of the truncated off-diagonal commutator solution (Definition 7 Property 3 for
$(B(L^2(0, 1)), J_l, \Gamma_l)$): if $Y \in B(L^2(0, 1))$ preserves $\mathfrak{D}(\mathcal{A})$,
satisfies $\mathcal{A} Y u - Y \mathcal{A} u = (X - J_l X) u$ on $\mathfrak{D}(\mathcal{A})$, and
satisfies $J_l Y = 0$, then $Y = \Gamma_l X$. -/
theorem eq_truncatedFriedrichsTransform_of_comm (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (l : ℕ)
    (X Y : L2UnitInterval →L[ℂ] L2UnitInterval)
    (hdom : ∀ u : (unperturbedOp bc k).domain, Y (u : L2UnitInterval) ∈ (unperturbedOp bc k).domain)
    (hcomm : ∀ u : (unperturbedOp bc k).domain,
      unperturbedOp bc k ⟨Y (u : L2UnitInterval), hdom u⟩ - Y (unperturbedOp bc k u) =
        (X - truncatedDiagTransform bc l X) (u : L2UnitInterval))
    (hJY : truncatedDiagTransform bc l Y = 0) :
    Y = truncatedFriedrichsTransform bc k l X := by
  have hmodeMem : ∀ j : ℕ, modeEigenLp bc j ∈ (unperturbedOp bc k).domain := fun j ↦
    (unperturbedOp_domain bc k).symm ▸ modeEigenLp_mem_unperturbedOpDomain bc k j
  have hentry : ∀ m n : ℕ, ⟪modeEigenLp bc m, Y (modeEigenLp bc n)⟫_ℂ =
      ⟪modeEigenLp bc m, truncatedFriedrichsTransform bc k l X (modeEigenLp bc n)⟫_ℂ := fun m n ↦ by
    rw [inner_modeEigenLp_truncatedFriedrichsTransform]
    by_cases hblock : m = n ∨ (m < l ∧ n < l)
    · simp only [hblock, ↓reduceIte]
      have h0 := congrArg (fun T : L2UnitInterval →L[ℂ] L2UnitInterval ↦
        ⟪modeEigenLp bc m, T (modeEigenLp bc n)⟫_ℂ) hJY
      have hblock' : (m < l ∧ n < l) ∨ m = n := hblock.symm
      simpa [inner_modeEigenLp_truncatedDiagTransform, hblock'] using h0
    · simp only [hblock, ↓reduceIte]
      have hmn : m ≠ n := fun h ↦ hblock (Or.inl h)
      have hblock' : ¬((m < l ∧ n < l) ∨ m = n) := fun h ↦ hblock h.symm
      have hc := congrArg (fun v ↦ ⟪modeEigenLp bc m, v⟫_ℂ)
        (hcomm ⟨modeEigenLp bc n, hmodeMem n⟩)
      simp only [inner_sub_right, inner_modeEigenLp_unperturbedOp, unperturbedOp_modeEigenLp bc k n,
        map_smul, inner_smul_right, sub_apply, inner_modeEigenLp_truncatedDiagTransform, hblock',
        ↓reduceIte, sub_zero] at hc
      have hne : (modeEigenvalue bc k m : ℂ) - (modeEigenvalue bc k n : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
        exact (modeEigenvalue_strictMono bc hk).injective.ne hmn
      rw [eq_div_iff hne]
      calc ⟪modeEigenLp bc m, Y (modeEigenLp bc n)⟫_ℂ *
            ((modeEigenvalue bc k m : ℂ) - (modeEigenvalue bc k n : ℂ))
          = (modeEigenvalue bc k m : ℂ) * ⟪modeEigenLp bc m, Y (modeEigenLp bc n)⟫_ℂ -
              (modeEigenvalue bc k n : ℂ) * ⟪modeEigenLp bc m, Y (modeEigenLp bc n)⟫_ℂ := by ring
        _ = ⟪modeEigenLp bc m, X (modeEigenLp bc n)⟫_ℂ := hc
  have huniq : ∀ {w₁ w₂ : L2UnitInterval},
      (∀ m : ℕ, ⟪modeEigenLp bc m, w₁⟫_ℂ = ⟪modeEigenLp bc m, w₂⟫_ℂ) → w₁ = w₂ := by
    intro w₁ w₂ h
    exact (eigenHilbertBasis bc).repr.injective (lp.ext (funext fun m ↦ by
      simpa [eigenHilbertBasis_repr_apply] using h m))
  have hadj : ∀ m : ℕ, Y.adjoint (modeEigenLp bc m) =
      (truncatedFriedrichsTransform bc k l X).adjoint (modeEigenLp bc m) := fun m ↦ by
    refine huniq fun n ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm (Y (modeEigenLp bc n)),
      ← inner_conj_symm (truncatedFriedrichsTransform bc k l X (modeEigenLp bc n)), hentry m n]
  refine ContinuousLinearMap.ext fun u ↦ huniq fun m ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left, hadj m]

/-- Section 7 lines 890–894: $(B(L^2(0, 1)), J_l, \Gamma_l)$ is an admissible triple for
$\mathcal{A}$ with constant $\gamma = 2 / \mathrm{tailSpectralBound}(bc, k, l)$. -/
theorem isAdmissibleTriple_truncated (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (l : ℕ) :
    IsAdmissibleTriple (unperturbedOp bc k)
      (truncatedDiagTransform bc l) (truncatedFriedrichsTransform bc k l)
      (2 / tailSpectralBound bc k l) := by
  have hgap : 0 < tailSpectralBound bc k l := tailSpectralBound_pos bc hk l
  have hγ : 0 < 2 / tailSpectralBound bc k l := div_pos zero_lt_two hgap
  rw [isAdmissibleTriple_def]
  exact ⟨⟨isClosed_unperturbedOp bc k, dense_domain_unperturbedOp bc k⟩,
    ⟨hγ, norm_truncatedFriedrichsTransform_le bc hk l⟩,
    ⟨truncatedDiagTransform_comp_self bc l,
      truncatedDiagTransform_comp_truncatedFriedrichsTransform bc k l⟩,
    fun X x ↦ ⟨truncatedFriedrichsTransform_mem_unperturbedOpDomain bc hk l X x,
      unperturbedOp_truncatedFriedrichsTransform_comm bc hk l X x⟩,
    fun X Y hcomm hJY ↦ eq_truncatedFriedrichsTransform_of_comm bc hk l X Y
      (fun u ↦ (hcomm u).choose) (fun u ↦ (hcomm u).choose_spec) hJY,
    fun X _ hδ ↦ unperturbedOp_resolvent_decay bc k X hδ⟩

end Papers.arxiv_2606_21263
