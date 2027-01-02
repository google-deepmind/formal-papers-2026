/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BlockNormalization
public import Papers.arxiv_2612_50207.GaussianDeletedDirection
import Mathlib.Tactic

/-! # Gaussian stability after normalizing both coefficient blocks

For each omitted observation the comparison uses one sign for the two blocks.
The event also records that every normalized block has norm one.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I
local notation "N" => Fintype.card I
local notation "design" r => viewData (observationColumns r) id

/-- All n deleted pairs are within t of the full pair after separate normalization. -/
def allNormalizedDeletedDirectionsWithin (dim : 2 ≤ N) (x y t : ℝ) (r : Fin n → E) :
    Prop :=
  let Z := design r
  let k := (0 : Fin 2).castLE dim
  ∀ i, normalizedBlocksWithin (selectedRidgeDirection x y k (leaveOneOutGram Z i))
    (selectedRidgeDirection x y k (empiricalGram Z)) t

private theorem measurable_block {d : Type*} (f : d → I) :
    Measurable (fun w : I → ℝ ↦ toLp 2 (w ∘ f)) :=
  (MeasurableEquiv.toLp 2 (d → ℝ)).measurable.comp (.of_eval fun j ↦ measurable_pi_apply (f j))

private theorem measurable_normalizeBlocks : Measurable (normalizeBlocks (p := p) (q := q)) := by
  have coord {d : Type} [Fintype d] (f : d → I) (j : d) :
      Measurable (fun w : I → ℝ ↦ ‖toLp 2 (w ∘ f)‖⁻¹ * w (f j)) :=
    (measurable_block f).norm.inv.mul (measurable_pi_apply _)
  apply Measurable.of_eval
  rintro (j|j)
  · have eqf : (fun w : I → ℝ ↦ normalizeBlocks w (.inl j)) =
        (fun w : I → ℝ ↦ ‖toLp 2 (w ∘ (Sum.inl : Fin p → I))‖⁻¹ * w (.inl j)) := by
      funext w
      rfl
    rw [eqf]
    exact coord (d := Fin p) (Sum.inl : Fin p → I) j
  · have eqf : (fun w : I → ℝ ↦ normalizeBlocks w (.inr j)) =
        (fun w : I → ℝ ↦ ‖toLp 2 (w ∘ (Sum.inr : Fin q → I))‖⁻¹ * w (.inr j)) := by
      funext w
      rfl
    rw [eqf]
    exact coord (d := Fin q) (Sum.inr : Fin q → I) j

private theorem measurableSet_unitBlocks : MeasurableSet {w : I → ℝ | HasUnitBlocks w} :=
    (measurableSet_eq_fun (measurable_block Sum.inl).norm measurable_const).inter
      (measurableSet_eq_fun (measurable_block Sum.inr).norm measurable_const)

/-- Borel measurability of the joint signed comparison before and after normalization. -/
theorem measurableSet_commonSignDirectionsWithin {Ω : Type*} [MeasurableSpace Ω]
    {v w : Ω → I → ℝ} (hv : Measurable v) (hw : Measurable w) (t u : ℝ) :
    MeasurableSet {z | commonSignDirectionsWithin (v z) (w z) t u} := by
  have hv' := measurable_normalizeBlocks.comp hv
  have hw' := measurable_normalizeBlocks.comp hw
  let he := (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
  exact (hv' measurableSet_unitBlocks).inter ((hw' measurableSet_unitBlocks).inter
    (((measurableSet_le (he.comp (hv.sub hw)).norm measurable_const).inter
      (measurableSet_le (he.comp (hv'.sub hw')).norm measurable_const)).union
     ((measurableSet_le (he.comp (hv.add hw)).norm measurable_const).inter
      (measurableSet_le (he.comp (hv'.add hw')).norm measurable_const))))

/-- The unit block norms and the distance with a common choice of sign are measurable
for any pair of measurable coefficient vectors. -/
theorem measurableSet_normalizedBlocksWithin {Ω : Type*} [MeasurableSpace Ω]
    {v w : Ω → I → ℝ} (hv : Measurable v) (hw : Measurable w) (t : ℝ) :
    MeasurableSet {z | normalizedBlocksWithin (v z) (w z) t} := by
  have hv' := measurable_normalizeBlocks.comp hv
  have hw' := measurable_normalizeBlocks.comp hw
  let he := (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
  exact (hv' measurableSet_unitBlocks).inter ((hw' measurableSet_unitBlocks).inter (measurableSet_le
    (((he.comp (hv'.sub hw')).norm).min ((he.comp (hv'.add hw')).norm)) measurable_const))

/-- The simultaneous unit-norm and common-sign distance event is Borel in the sample. -/
theorem measurableSet_allNormalizedDeletedDirectionsWithin (dim : 2 ≤ N) (x y t : ℝ) :
    MeasurableSet {r : Fin n → E | allNormalizedDeletedDirectionsWithin dim x y t r} := by
  have hG : Measurable (fun r : Fin n → E ↦ empiricalGram (design r)) := by
    apply measurable_jointGram.comp
    unfold observationColumns
    fun_prop
  simp only [allNormalizedDeletedDirectionsWithin, ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  let h := measurable_selectedRidgeDirection x y ((0 : Fin 2).castLE dim)
  exact measurableSet_normalizedBlocksWithin (h.comp (measurable_leaveOneOutGram_rows i))
    (h.comp hG) t

section Limit

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => (Fin (pDim n) ⊕ Fin (qDim n))

/-- With known means, one deterministic multiple of √(log n/n) bounds every
single-deletion distance after block normalization, with one sign per omitted pair. -/
theorem gaussian_normalizedDeletedDirections_tendsto_one
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ g D : ℝ}
    (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ Tendsto (fun n ↦ (P n).real {ω |
      allNormalizedDeletedDirectionsWithin (dim n) (x n) (y n) (K*√(log n/n)) (fun i ↦ R n i ω)})
      atTop (𝓝 1) := by
  obtain ⟨K, hK, hraw⟩ := gaussian_leaveOneOutDirectionDistance_tendsto_zero
    P R S hS hi hlaw dim x y hx hy hℓ hσ hM hg hD hd hgap
  let C := 1 + (gaussianDesignBound D (σ^2))^2
  let m := g/(4*C*√(1/ℓ))
  have hC : 0 < C := by dsimp [C]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  refine ⟨(2/m)*K, by positivity, ?_⟩
  have hrate : Tendsto (fun n : ℕ ↦ K*√(log n/n)) atTop (𝓝 0) := by
    have hl : Tendsto (fun z : ℝ ↦ log z/z) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [Function.comp_def, sqrt_zero, mul_zero] using
      (((Real.continuous_sqrt.tendsto 0).comp (hl.comp tendsto_natCast_atTop_atTop)).const_mul K)
  have hlower := (hgap.sub hraw).sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  simp only [sub_zero] at hlower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hd, hrate.eventually_lt_const hm] with n hn hdim hsmall
    let r (ω : W n) (i : Fin n) := R n i ω
    let gram (ω : W n) := empiricalGram (rowData (R n) ω)
    let u := √(log n/n)
    let G := {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n) (gram ω)}
    let Bad := {ω | ∃ i, K*u < leaveOneOutDirectionDistance (dim n) (x n) (y n) (r ω) i}
    let Large := {ω | C < ‖gram ω‖}
    let Good := {ω | allNormalizedDeletedDirectionsWithin (dim n) (x n) (y n) ((2/m)*K*u) (r ω)}
    have hlarge : (P n).real Large ≤ exp (-(n:ℝ)) := by
      apply le_trans (measureReal_mono ?_) (gaussian_sampleCovariance_tail (hS n) hn (R n)
        (hi n) (hlaw n) hD hdim (hM n))
      intro ω h
      exact Or.inl ((show (gaussianDesignBound D (σ^2))^2 ≤ C by dsimp [C]; linarith).trans_lt h)
    have hsub : G ⊆ (Good ∪ Bad) ∪ Large := by
      intro ω hgood
      by_cases hz : ω ∈ Large
      · exact Or.inr hz
      by_cases hb : ω ∈ Bad
      · exact Or.inl (Or.inr hb)
      apply Or.inl ∘ Or.inl
      obtain ⟨ha, hb'⟩ := leadingDirection_block_norm_floor (gram ω)
        (empiricalGram_posSemidef _) (dim n) (hx n) (hy n) hℓ hC (le_of_not_gt hz) hgood
      intro i
      rw [mul_assoc]
      exact normalizedBlocksWithin_of_distance _ _ hm hsmall ha hb' (le_of_not_gt fun e ↦ hb ⟨i, e⟩)
    have hh := (measureReal_mono (μ := P n) hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) hlarge))
    change (P n).real G - (P n).real Bad - exp (-(n:ℝ)) ≤ (P n).real Good
    linarith only [hh]
  · exact .of_forall fun _ ↦ measureReal_le_one

end Limit
end Papers.arxiv_2612_50207
