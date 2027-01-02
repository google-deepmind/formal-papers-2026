/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.MeasurableRidgeBasis
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic

/-! # Comparison with ordinary CCA in the strong-signal lemma of Appendix B -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Module
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "N" => Fintype.card I

/-- The factor multiplying the ordinary whitened cross-covariance in one view. -/
noncomputable def ridgeWhiteningFactor {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt ((A + x • 1)⁻¹) * CFC.sqrt A

theorem marginal_ridge_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {x : ℝ} (hx : 0 ≤ x) : (A + x • 1).PosDef :=
  hA.add_posSemidef (PosSemidef.one.smul hx)

theorem whitening_commutes {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {x : ℝ} (hx : 0 ≤ x) : Commute (CFC.sqrt A) (CFC.sqrt ((A+x • 1)⁻¹)) := by
  let u := (marginal_ridge_posDef hA hx).isUnit.unit
  have hu : (u : Matrix (Fin d) (Fin d) ℝ) = A + x • 1 := IsUnit.unit_spec _
  have h : Commute A (u : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hu]
    exact (Commute.refl A).add_right ((Commute.one_right A).smul_right x)
  have h' := h.units_inv_right
  rw [Matrix.coe_units_inv, hu] at h'
  simpa only [CFC.sqrt_eq_cfc] using ((h'.cfc_nnreal NNReal.sqrt).symm.cfc_nnreal NNReal.sqrt).symm

theorem sqrt_mul_inverse_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A⁻¹ = 1 ∧ CFC.sqrt A⁻¹ * CFC.sqrt A = 1 := by
  have hu : IsUnit (CFC.sqrt A) := by
    apply (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    rw [CFC.sq_sqrt A hA.posSemidef.nonneg]
    exact hA.isUnit
  rw [← hA.posSemidef.inv_sqrt]
  have hd := (CFC.sqrt A).isUnit_iff_isUnit_det.mp hu
  exact ⟨mul_nonsing_inv _ hd, nonsing_inv_mul _ hd⟩

theorem sqrt_norm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef)
    (v : Fin d → ℝ) : ‖WithLp.toLp 2 (CFC.sqrt A *ᵥ v)‖^2 = v ⬝ᵥ (A *ᵥ v) := by
  have ht : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  rw [← dot_self_eq_normSq, ← dotProduct_transpose_mulVec (CFC.sqrt A) v,
    ht, mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- Each marginal factor has Euclidean operator norm at most one, including at zero penalty. -/
theorem ridgeWhiteningFactor_norm_le_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {x : ℝ} (hx : 0 ≤ x) : ‖ridgeWhiteningFactor A x‖ ≤ 1 := by
  let D := A + x • 1
  have hD := marginal_ridge_posDef hA hx
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  let w := CFC.sqrt D⁻¹ *ᵥ WithLp.ofLp v
  have hw : CFC.sqrt D *ᵥ w = WithLp.ofLp v := by
    rw [show CFC.sqrt D *ᵥ w = _ from mulVec_mulVec _ _ _, (sqrt_mul_inverse_sqrt hD).1, one_mulVec]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖WithLp.toLp 2 (ridgeWhiteningFactor A x *ᵥ WithLp.ofLp v)‖^2 ≤ ‖v‖^2
  rw [ridgeWhiteningFactor, ← (whitening_commutes hA hx).eq, ← mulVec_mulVec]
  change ‖WithLp.toLp 2 (CFC.sqrt A *ᵥ w)‖^2 ≤ ‖v‖^2
  have h := sqrt_norm_sq D hD.posSemidef w
  rw [hw, WithLp.toLp_ofLp] at h
  rw [sqrt_norm_sq A hA.posSemidef, h]
  simp only [D, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dot_self_eq_normSq]
  linarith only [mul_nonneg hx (sq_nonneg ‖WithLp.toLp 2 w‖)]

/-- The ridge cross-covariance matrix equals the ordinary whitened matrix multiplied
by the marginal factors on the left and on the right. -/
theorem ridge_crossCovariance_factorization
    {A : Matrix (Fin p) (Fin p) ℝ} {D : Matrix (Fin q) (Fin q) ℝ}
    (T : Matrix (Fin p) (Fin q) ℝ) (hA : A.PosDef) (hD : D.PosDef)
    {x y : ℝ} (hy : 0 ≤ y) :
    CFC.sqrt ((A+x • 1)⁻¹) * T * CFC.sqrt ((D+y • 1)⁻¹) =
      ridgeWhiteningFactor A x * (CFC.sqrt A⁻¹ * T * CFC.sqrt D⁻¹) *
        ridgeWhiteningFactor D y := by
  unfold ridgeWhiteningFactor
  rw [← (whitening_commutes hD hy).eq]
  have hleft := (sqrt_mul_inverse_sqrt hA).1
  have hright := (sqrt_mul_inverse_sqrt hD).2
  symm
  calc
    _ = CFC.sqrt ((A+x • 1)⁻¹) * (CFC.sqrt A * CFC.sqrt A⁻¹) * T *
        (CFC.sqrt D⁻¹ * CFC.sqrt D) * CFC.sqrt ((D+y • 1)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hleft, hright, Matrix.mul_one, Matrix.mul_one]

theorem block_metric_posDef {A : Matrix (Fin p) (Fin p) ℝ}
    {D : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.fromBlocks (by simp) hD.isHermitian)
  intro v hv
  simp only [star_trivial, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, dotProduct_block]
  by_cases ha : v ∘ Sum.inl = 0
  · have hb : v ∘ Sum.inr ≠ 0 := by
      intro hb
      apply hv
      funext i
      cases i with
      | inl a => exact congrFun ha a
      | inr b => exact congrFun hb b
    simpa [ha] using hD.dotProduct_mulVec_pos hb
  · exact add_pos_of_pos_of_nonneg (by simpa using hA.dotProduct_mulVec_pos ha)
      (by simpa using hD.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

/-- With definite marginals the selected roots agree with those of an ordered basis,
including when one or both penalties are zero. -/
theorem exists_orderedRidgeBasis_of_definite_marginals (S : M) (hS : S.PosSemidef)
    (hA : S.toBlocks₁₁.PosDef) (hD : S.toBlocks₂₂.PosDef) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y),
      ∀ k, F.root k = selectedRidgeRoot x y k S := by
  have hC : (ridgeCrossMatrix S).IsHermitian := by
    apply IsHermitian.ext
    intro a b
    cases a <;> cases b <;> first | exact hS.isHermitian.apply _ _ | simp [ridgeCrossMatrix]
  let F := OrderedPencilBasis.ofPosDef _ _ hC
    (block_metric_posDef (marginal_ridge_posDef hA hx) (marginal_ridge_posDef hD hy))
  obtain ⟨G, hr, _⟩ := selectedRidgeBasis_spec_of_basis S F
  exact ⟨G, hr⟩

/-- A vector supported in a single view has zero cross quadratic form. These trial
subspaces have dimensions p and q, so the first max(p,q) signed roots are nonnegative. -/
theorem OrderedPencilBasis.ridgeRoot_nonneg_of_lt_max {S B : M}
    (F : OrderedPencilBasis (ridgeCrossMatrix S) B)
    (k : Fin N) (hk : k.val < max p q) : 0 ≤ F.root k := by
  let e := (LinearEquiv.sumArrowLequivProdArrow (Fin p) (Fin q) ℝ ℝ).symm
  have trial {r : ℕ} (L : (Fin r → ℝ) →ₗ[ℝ] (I → ℝ)) (hinj : Function.Injective L)
      (hr : k.val < r) (hz : ∀ a, (L a) ⬝ᵥ (ridgeCrossMatrix S *ᵥ L a) = 0) : 0 ≤ F.root k := by
    have hdim : k.val+1 ≤ finrank ℝ (LinearMap.range L) := by
      rw [LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
    obtain ⟨v, ⟨a,rfl⟩, _, h⟩ := (F.courantFischer k).2 (LinearMap.range L) hdim
    simpa only [generalizedRayleighQuotient, hz, zero_div] using h
  rcases lt_max_iff.mp hk with hx | hy
  · apply trial (e.toLinearMap.comp (LinearMap.inl ℝ _ _))
      (e.injective.comp LinearMap.inl_injective) hx
    intro a
    change (Sum.elim a (0 : Fin q → ℝ)) ⬝ᵥ (ridgeCrossMatrix S *ᵥ Sum.elim a 0) = 0
    simp [ridgeCrossMatrix, fromBlocks_mulVec]
  · apply trial (e.toLinearMap.comp (LinearMap.inr ℝ _ _))
      (e.injective.comp LinearMap.inr_injective) hy
    intro b
    change (Sum.elim (0 : Fin p → ℝ) b) ⬝ᵥ (ridgeCrossMatrix S *ᵥ Sum.elim 0 b) = 0
    simp [ridgeCrossMatrix, fromBlocks_mulVec]

/-- Increasing the two nonnegative penalties decreases each of the first max(p,q)
ordered pencil roots, with ties and zero roots allowed. Indices start at zero. -/
theorem selectedRidgeRoot_antitone_penalties (S : M) (hS : S.PosSemidef)
    (hA : S.toBlocks₁₁.PosDef) (hD : S.toBlocks₂₂.PosDef) (k : Fin N)
    (hk : k.val < max p q) {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxx : x ≤ x') (hyy : y ≤ y') :
    selectedRidgeRoot x' y' k S ≤ selectedRidgeRoot x y k S := by
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let D := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x' y'
  obtain ⟨F, hF⟩ := exists_orderedRidgeBasis_of_definite_marginals S hS hA hD hx hy
  obtain ⟨G, hG⟩ := exists_orderedRidgeBasis_of_definite_marginals S hS hA hD
    (hx.trans hxx) (hy.trans hyy)
  rw [← hG, ← hF]
  obtain ⟨v,hv,hn,hu⟩ := (F.courantFischer k).2 _ (G.leading_finrank k).ge
  have hl := (G.courantFischer k).1 v hv hn
  have hp : 0 < v ⬝ᵥ (B *ᵥ v) := by
    simpa only [star_trivial] using F.metric_pos.dotProduct_mulVec_pos hn
  have hd : 0 < v ⬝ᵥ (D *ᵥ v) := by
    simpa only [star_trivial] using G.metric_pos.dotProduct_mulVec_pos hn
  have hb : v ⬝ᵥ (B *ᵥ v) ≤ v ⬝ᵥ (D *ᵥ v) := by
    simp [B, D, ridgeMatrix, fromBlocks_mulVec, dotProduct_block, add_mulVec, dotProduct_add,
      smul_mulVec, dotProduct_smul, dot_self_eq_normSq]
    gcongr
  change G.root k ≤ (v ⬝ᵥ (ridgeCrossMatrix S *ᵥ v)) / (v ⬝ᵥ (D *ᵥ v)) at hl
  have hc : 0 ≤ v ⬝ᵥ (ridgeCrossMatrix S *ᵥ v) :=
    (mul_nonneg (G.ridgeRoot_nonneg_of_lt_max k hk) hd.le).trans ((le_div_iff₀ hd).mp hl)
  exact hl.trans ((div_le_div_of_nonneg_left hc hp hb).trans hu)

/-- Appendix B: the second largest signed ridge root is bounded above by the
second ordinary CCA root, simultaneously over all nonnegative penalties. -/
theorem secondRidgeRoot_le_ordinary (S : M) (hS : S.PosSemidef)
    (hA : S.toBlocks₁₁.PosDef) (hD : S.toBlocks₂₂.PosDef) (hdim : 2 ≤ max p q)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let dim : 2 ≤ N := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
    let k := (1 : Fin 2).castLE dim
    selectedRidgeRoot x y k S ≤ selectedRidgeRoot 0 0 k S := by
  intro dim k
  exact selectedRidgeRoot_antitone_penalties S hS hA hD k hdim le_rfl le_rfl hx hy

end Papers.arxiv_2612_50207
