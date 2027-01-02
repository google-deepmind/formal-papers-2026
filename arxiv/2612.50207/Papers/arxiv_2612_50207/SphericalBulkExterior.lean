/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalEmpiricalSchur
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-! # Bounds above the leading root of the noise pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q n r : ℕ}
local notation "K" => Fin p ⊕ Fin q

/-- Gram matrix of the noise columns with the original sample divisor, also for contrasts. -/
noncomputable def bulkGram (n : ℕ) (W : Matrix (Fin r) K ℝ) : Matrix K K ℝ :=
  (n : ℝ)⁻¹ • (Wᵀ * W)

/-- A threshold above the leading bulk root gives a Euclidean lower bound on the
shifted pencil and the reciprocal upper bound on its inverse. -/
theorem bulk_exterior_inverse (W : Matrix (Fin r) K ℝ) (n : ℕ)
    (hd : 0 < Fintype.card K) {ℓ δ x y t : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (ht : selectedRidgeRoot x y ⟨0, hd⟩ (bulkGram n W) + δ ≤ t) :
    let Z := viewDesign n W
    let H := t • penalty p q x y + Zᵀ * observationForm r t * Z
    (ℓ*δ) • 1 ≤ H ∧ H.PosDef ∧ ‖H⁻¹‖ ≤ 1/(ℓ*δ) := by
  let S := bulkGram n W
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let C := ridgeCrossMatrix S
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  obtain ⟨F, hroot, _⟩ := selectedRidgeBasis_spec S hS (hℓ.trans_le hx) (hℓ.trans_le hy)
  have hmetric : ℓ • 1 ≤ B :=
    ridgeMatrix_lower_bound _ _ (hS.submatrix Sum.inl) (hS.submatrix Sum.inr) hx hy
  have hC : C.IsHermitian := by
    apply IsHermitian.ext
    intro a b
    cases a <;> cases b <;> first | exact hS.isHermitian.apply _ _ | simp [C, ridgeCrossMatrix]
  have upper (v : K → ℝ) : v ⬝ᵥ (C *ᵥ v) ≤ (t-δ) * (v ⬝ᵥ (B *ᵥ v)) := by
    let c := F.basis.repr v
    let w := ∑ j, c j • F.basis j
    have hw : w = v := F.basis.sum_repr v
    have hB : w ⬝ᵥ (B *ᵥ w) = ∑ j, (c j)^2 := by
      simp [w, B, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
        dotProduct_smul, F.orth, mul_ite, sq]
    have hnum : w ⬝ᵥ (C *ᵥ w) = ∑ j, F.root j * (c j)^2 := by
      simp [w, C, mulVec_sum, mulVec_smul, F.eigen, sum_dotProduct, dotProduct_sum,
        smul_dotProduct, dotProduct_smul, F.orth, sq, mul_comm, mul_left_comm]
    rw [← hw, hB, hnum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hj := F.decreasing (show (⟨0,hd⟩ : Fin (Fintype.card K)) ≤ j from Nat.zero_le _)
    exact mul_le_mul_of_nonneg_right (hj.trans ((hroot _).le.trans (le_sub_iff_add_le.mpr ht)))
      (sq_nonneg _)
  have lower : (ℓ*δ) • 1 ≤ t • B - C := by
    apply Matrix.le_iff.mpr
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (((F.metric_pos.isHermitian.smul (show IsSelfAdjoint t from rfl)).sub hC).sub
        (isHermitian_one.smul (show IsSelfAdjoint (ℓ*δ) from rfl))) fun v ↦ ?_
    have hv := (Matrix.le_iff.mp hmetric).dotProduct_mulVec_nonneg v
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hv ⊢
    linarith only [upper v, mul_le_mul_of_nonneg_left hv hδ.le]
  have h := posDef_and_inverse_norm_of_lower_bound _ (mul_pos hℓ hδ) lower
  change (ℓ*δ) • 1 ≤ _ ∧ _
  rw [← pencil_design n W x y t]
  exact ⟨lower, h⟩

private theorem identity_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  simp

/-- The observation-space matrix has operator norm at most one plus the absolute threshold. -/
theorem observationForm_norm_le (r : ℕ) (t : ℝ) : ‖observationForm r t‖ ≤ |t| + 1 := by
  let I := (1 : Matrix (Fin r) (Fin r) ℝ)
  let J := fromBlocks 0 I I 0
  have hJ : Jᵀ * J = 1 := by simp [J, I, fromBlocks_transpose, fromBlocks_multiply]
  have hs := l2_opNorm_conjTranspose_mul_self J
  rw [conjTranspose_eq_transpose_of_trivial, hJ] at hs
  have hnorm : ‖J‖ ≤ 1 := by nlinarith [identity_norm_le_one (ι := Fin r ⊕ Fin r), norm_nonneg J]
  have he : observationForm r t = t • 1 - J := by
    ext (a|a) (b|b) <;> simp [observationForm, J, I, fromBlocks, Matrix.one_apply, smul_eq_mul]
  rw [he]
  apply (norm_sub_le _ _).trans (add_le_add ?_ hnorm)
  rw [norm_smul, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_left (identity_norm_le_one (ι := Fin r ⊕ Fin r)) (abs_nonneg t)

private theorem norm_sq_split {a b : Type*} [Fintype a] [Fintype b] (v : a ⊕ b → ℝ) :
    ‖toLp 2 v‖^2 = ‖toLp 2 (v ∘ Sum.inl)‖^2 + ‖toLp 2 (v ∘ Sum.inr)‖^2 := by
  simp only [← dot_self_eq_normSq]
  exact dotProduct_block _ _

/-- Padding each view with zero rows can only decrease the norm of the joint noise design. -/
theorem viewDesign_norm_le (n : ℕ) (W : Matrix (Fin r) K ℝ) :
    ‖viewDesign n W‖ ≤ (Real.sqrt n)⁻¹ * ‖W‖ := by
  let A := fromBlocks W.toCols₁ 0 0 W.toCols₂
  have h : ‖A‖ ≤ ‖W‖ := by
    rw [l2_opNorm_def A]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W)
    intro v
    let a := ofLp v ∘ Sum.inl
    let b := ofLp v ∘ Sum.inr
    let u : K → ℝ := Sum.elim a 0
    let w : K → ℝ := Sum.elim 0 b
    have hwu := l2_opNorm_mulVec W (toLp 2 u)
    have hww := l2_opNorm_mulVec W (toLp 2 w)
    change ‖toLp 2 (W *ᵥ u)‖ ≤ ‖W‖ * ‖toLp 2 u‖ at hwu
    change ‖toLp 2 (W *ᵥ w)‖ ≤ ‖W‖ * ‖toLp 2 w‖ at hww
    change ‖toLp 2 (A *ᵥ ofLp v)‖ ≤ ‖W‖ * ‖v‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    have hu : ‖toLp 2 u‖^2 = ‖toLp 2 a‖^2 := by
      rw [norm_sq_split]
      change ‖toLp 2 a‖^2 + ‖toLp 2 (0 : Fin q → ℝ)‖^2 = _
      simp
    have hw : ‖toLp 2 w‖^2 = ‖toLp 2 b‖^2 := by
      rw [norm_sq_split]
      change ‖toLp 2 (0 : Fin p → ℝ)‖^2 + ‖toLp 2 b‖^2 = _
      simp
    have hmul (z : K → ℝ) : W *ᵥ z =
        W.toCols₁ *ᵥ (z ∘ Sum.inl) + W.toCols₂ *ᵥ (z ∘ Sum.inr) := by
      conv_lhs => rw [← fromCols_toCols W]
      rw [fromCols_mulVec]
    have hh := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hwu 2)
      (pow_le_pow_left₀ (norm_nonneg _) hww 2)
    simp only [mul_pow, hu, hw] at hh
    have hleft : W *ᵥ u = W.toCols₁ *ᵥ a := by
      rw [hmul u]
      change W.toCols₁ *ᵥ a + W.toCols₂ *ᵥ (0 : Fin q → ℝ) = _
      simp
    have hright : W *ᵥ w = W.toCols₂ *ᵥ b := by
      rw [hmul w]
      change W.toCols₁ *ᵥ (0 : Fin p → ℝ) + W.toCols₂ *ᵥ b = _
      simp
    rw [hleft, hright] at hh
    have hv := norm_sq_split (ofLp v)
    change ‖v‖^2 = ‖toLp 2 a‖^2 + ‖toLp 2 b‖^2 at hv
    rw [mul_pow, hv, mul_add, norm_sq_split]
    simpa [A, a, b, u, w, fromBlocks_mulVec, Function.comp_def] using hh
  rw [viewDesign, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Every effective block obeys the same bound on the design and exterior events. -/
theorem effectiveBlock_exterior_bound (n : ℕ) (W : Matrix (Fin r) K ℝ)
    (hd : 0 < Fintype.card K) {ℓ δ x y t M : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (ht : selectedRidgeRoot x y ⟨0, hd⟩ (bulkGram n W) + δ ≤ t)
    (hW : (Real.sqrt n)⁻¹ * ‖W‖ ≤ M) (i j : Fin 2) :
    ‖effectiveBlock n x y t i j W‖ ≤ (|t|+1) + (|t|+1)^2*M^2/(ℓ*δ) := by
  let E := observationForm r t
  let Z := viewDesign n W
  let H := t • penalty p q x y + Zᵀ * E * Z
  have hI : ‖H⁻¹‖ ≤ 1/(ℓ*δ) := (bulk_exterior_inverse W n hd hℓ hδ hx hy ht).2.2
  have hE := observationForm_norm_le r t
  have hZ := (viewDesign_norm_le n W).trans hW
  have hM : 0 ≤ M := (norm_nonneg _).trans hZ
  change ‖_ * (E - E*Z*H⁻¹*Zᵀ*E) * _‖ ≤ _
  apply (spherical_effective_block_norm _ i j).trans
  apply (effective_kernel_norm_le E Z H).trans
  calc
    _ ≤ (|t|+1) + (|t|+1)*M*(1/(ℓ*δ))*M*(|t|+1) := by gcongr
    _ = _ := by ring

/-- The same exterior bound holds for the principal block of the shifted sample pencil
computed from the original observations, in the two rotated coordinate frames. -/
theorem RestoredPencil.bulk_exterior_inverse {p q n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {T : Ω → Matrix (Fin n) (Fin (p+1) ⊕ Fin (q+1)) ℝ}
    {U : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ} {ρ : ℝ}
    (H : RestoredPencil r P T U ρ) (ω : Ω)
    (hk : 0 < Fintype.card (Fin p ⊕ Fin q)) {ℓ δ x y t : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (ht : selectedRidgeRoot x y ⟨0,hk⟩ (bulkGram n (H.noise ω)) + δ ≤ t) :
    let A := (empiricalShiftedBlocks (T ω) x y t U (order p q)).toBlocks₂₂
    (ℓ*δ) • 1 ≤ A ∧ A.PosDef ∧ ‖A⁻¹‖ ≤ 1/(ℓ*δ) := by
  dsimp only
  rw [H.blocks ω x y t, toBlocks_fromBlocks₂₂]
  exact SphericalDesign.bulk_exterior_inverse (H.noise ω) n hk hℓ hδ hx hy ht

/-- On the restored bulk array the ordinary Gaussian design bound uses the actual
number of independent rows. The normalization still uses the original sample size. -/
theorem RestoredPencil.noise_design_tail {p q n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Matrix (Fin n) (Fin (p+1) ⊕ Fin (q+1)) ℝ}
    {U : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ} {ρ : ℝ}
    (H : RestoredPencil r P T U ρ)
    (hn : 0 < n) (hr : r ≤ n) {D : ℝ} (hD : 0 ≤ D) (hd : (Fintype.card (Fin p ⊕ Fin q) : ℝ) ≤ D*r) :
    P.real {ω | gaussianDesignBound D 1 < (Real.sqrt n)⁻¹ * ‖H.noise ω‖} ≤
      Real.exp (-(r : ℝ)) := by
  let γ := gaussianReal 0 1
  have hcur : MeasurePreserving (MeasurableEquiv.curry (Fin r) (Fin p ⊕ Fin q) ℝ)
      (Measure.pi fun _ : Fin r × (Fin p ⊕ Fin q) ↦ γ) (Measure.pi fun _ : Fin r ↦ Measure.pi fun _ : (Fin p ⊕ Fin q) ↦ γ) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun _ : Fin r ↦ fun _ : (Fin p ⊕ Fin q) ↦ γ)
  have hvec : MeasurePreserving (toLp 2 : ((Fin p ⊕ Fin q) → ℝ) → _) (Measure.pi fun _ : (Fin p ⊕ Fin q) ↦ γ)
      (stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin q))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  let R := fun (i : Fin r) ω ↦ toLp 2 (H.noise ω i)
  have hj : HasLaw (fun ω i ↦ R i ω) (Measure.pi fun _ : Fin r ↦ stdGaussian _) P :=
    (measurePreserving_pi _ _ (fun _ : Fin r ↦ hvec)).fun_comp_hasLaw
      (hcur.fun_comp_hasLaw H.noise_law)
  have hrow (i : Fin r) : HasLaw (R i) (stdGaussian _) P :=
    (measurePreserving_eval (fun _ : Fin r ↦ stdGaussian _) i).fun_comp_hasLaw hj
  have hi := (iIndepFun_iff_hasLaw_pi_pi hrow).2 hj
  have htail := gaussian_design_opNorm_tail (S := (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)) PosSemidef.one R hi
    (fun i ↦ by simpa only [multivariateGaussian_zero_one] using hrow i) hD hd identity_norm_le_one
  apply (measureReal_mono ?_ (measure_ne_top P _)).trans htail
  intro ω hω
  change gaussianDesignBound D 1 * Real.sqrt r < ‖H.noise ω‖
  change gaussianDesignBound D 1 < _ at hω
  rw [← div_eq_inv_mul, lt_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))] at hω
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hr))
    (by dsimp [gaussianDesignBound]; positivity)) hω

/-- On the exterior-root event, the empirical entry concentrates around its random
bulk trace. The Gaussian design failure probability is explicit. -/
theorem RestoredPencil.exterior_schur_tail {p q n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Matrix (Fin n) (Fin (p+1) ⊕ Fin (q+1)) ℝ}
    {U : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ} {ρ : ℝ}
    (H : RestoredPencil r P T U ρ)
    (hn : 0 < n) (hr : r ≤ n) (hρ : |ρ| ≤ 1)
    (hk : 0 < Fintype.card (Fin p ⊕ Fin q)) {D ℓ δ x y t ε : ℝ} (hD : 0 ≤ D)
    (hd : (Fintype.card (Fin p ⊕ Fin q) : ℝ) ≤ D*r) (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hε : 0 < ε) (i j : Fin 2) :
    let c := if i=j then 1 else ρ
    let C := (|t|+1) + (|t|+1)^2*(gaussianDesignBound D 1)^2/(ℓ*δ)
    P {ω | selectedRidgeRoot x y ⟨0,hk⟩ (bulkGram n (H.noise ω)) + δ ≤ t ∧
      ε ≤ |signalSchurComplement (empiricalShiftedBlocks (T ω) x y t U (order p q)) i j -
        (signalPenalty t x y i j + c*(effectiveBlock n x y t i j (H.noise ω)).trace/n)|} ≤
      ENNReal.ofReal (Real.exp (-(r : ℝ))) + ENNReal.ofReal (4*C^2/n/ε^2) := by
  intro c C
  let M := gaussianDesignBound D 1
  let root := fun w : Matrix (Fin r) (Fin p ⊕ Fin q) ℝ ↦ selectedRidgeRoot x y ⟨0,hk⟩ (bulkGram n w)
  let G := {w : Matrix (Fin r) (Fin p ⊕ Fin q) ℝ | root w + δ ≤ t ∧ (Real.sqrt n)⁻¹ * ‖w‖ ≤ M}
  let bad := {ω | M < (Real.sqrt n)⁻¹ * ‖H.noise ω‖}
  let dev := fun ω ↦ ε ≤ |signalSchurComplement
    (empiricalShiftedBlocks (T ω) x y t U (order p q)) i j -
      (signalPenalty t x y i j + c*(effectiveBlock n x y t i j (H.noise ω)).trace/n)|
  have hm : Measurable root := by
    apply (measurable_selectedRidgeRoot x y _).comp
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    dsimp [bulkGram, Matrix.mul_apply, dotProduct]
    fun_prop
  have hG : MeasurableSet G := (measurableSet_le (hm.add measurable_const) measurable_const).inter
    (measurableSet_le (measurable_const.mul measurable_norm) measurable_const)
  have hg : P {ω | H.noise ω ∈ G ∧ dev ω} ≤ ENNReal.ofReal (4*C^2/n/ε^2) := by
    have h := H.schur_tail hr hρ x y t i j hG (C := C)
      (fun w hw ↦ effectiveBlock_exterior_bound n w hk hℓ hδ hx hy hw.1 hw.2 i j) hε
    exact h.trans (mul_le_of_le_one_right' prob_le_one)
  have hb := ENNReal.ofReal_le_ofReal (H.noise_design_tail hn hr hD hd)
  rw [ofReal_measureReal (measure_ne_top P _)] at hb
  apply (measure_mono (t := bad ∪ {ω | H.noise ω ∈ G ∧ dev ω}) ?_).trans
    ((measure_union_le _ _).trans (add_le_add hb hg))
  rintro ω ⟨hroot, hdev⟩
  by_cases h : M < (Real.sqrt n)⁻¹ * ‖H.noise ω‖
  · exact Or.inl h
  · exact Or.inr ⟨⟨hroot, le_of_not_gt h⟩, hdev⟩

end Papers.arxiv_2612_50207.SphericalDesign
