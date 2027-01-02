/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianTwoDeletedDirection
public import Papers.arxiv_2612_50207.RetainedScoreDirections
import Mathlib.Tactic

/-! # Mean square distance between one- and two-deletion directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "I" => Fin p ⊕ Fin q

/-- The squared Euclidean distance between two block pairs, minimized over a common sign. -/
noncomputable def blockSignDistanceSq (A B : X × Y) : ℝ :=
  min (‖A.1 - B.1‖^2 + ‖A.2 - B.2‖^2) (‖A.1 + B.1‖^2 + ‖A.2 + B.2‖^2)

private theorem dist_nonneg (A B : X × Y) : 0 ≤ blockSignDistanceSq A B := by
  unfold blockSignDistanceSq
  exact le_min (by positivity) (by positivity)

private theorem dist_le_eight (A B : X × Y) (hA : ‖A.1‖ ≤ 1 ∧ ‖A.2‖ ≤ 1)
    (hB : ‖B.1‖ ≤ 1 ∧ ‖B.2‖ ≤ 1) : blockSignDistanceSq A B ≤ 8 := by
  apply (min_le_left _ _).trans
  have h₁ : ‖A.1-B.1‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hA.1,hB.1])
  have h₂ : ‖A.2-B.2‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hA.2,hB.2])
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, pow_le_pow_left₀ (norm_nonneg _) h₂ 2]

private theorem signed_triangle {V : Type*} [SeminormedAddCommGroup V] (v w z : V) {s t : ℝ}
    (hv : min ‖v-w‖ ‖v+w‖ ≤ s) (hz : min ‖z-w‖ ‖z+w‖ ≤ t) :
    min ‖v-z‖ ‖v+z‖ ≤ s+t := by
  rcases min_le_iff.mp hv with h₁|h₁ <;> rcases min_le_iff.mp hz with h₂|h₂
  · apply (min_le_left _ _).trans
    rw [show v-z = (v-w)-(z-w) by abel]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  · apply (min_le_right _ _).trans
    rw [show v+z = (v-w)+(z+w) by abel]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  · apply (min_le_right _ _).trans
    rw [show v+z = (v+w)+(z-w) by abel]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  · apply (min_le_left _ _).trans
    rw [show v-z = (v+w)-(z+w) by abel]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

private noncomputable abbrev splitBlocks (v : I → ℝ) : X × Y :=
  (toLp 2 (v ∘ Sum.inl), toLp 2 (v ∘ Sum.inr))

private theorem dist_split_le (v z : I → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : min ‖toLp 2 (v-z)‖ ‖toLp 2 (v+z)‖ ≤ t) :
    blockSignDistanceSq (splitBlocks v) (splitBlocks z) ≤ t^2 := by
  have he (a : I → ℝ) : ‖toLp 2 a‖^2 = ‖(splitBlocks a).1‖^2 + ‖(splitBlocks a).2‖^2 := by
    simp only [← dot_self_eq_normSq]
    exact dotProduct_block _ _
  change min (‖(splitBlocks (v-z)).1‖^2+‖(splitBlocks (v-z)).2‖^2)
    (‖(splitBlocks (v+z)).1‖^2+‖(splitBlocks (v+z)).2‖^2) ≤ _
  rw [← he, ← he]
  rcases min_le_iff.mp h with hm|hp
  · exact (min_le_left _ _).trans ((sq_le_sq₀ (norm_nonneg _) ht).2 hm)
  · exact (min_le_right _ _).trans ((sq_le_sq₀ (norm_nonneg _) ht).2 hp)

private theorem mean_bound_on_events {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] {A B : Set T} (hA : NullMeasurableSet A P)
    (hB : NullMeasurableSet B P) {f : T → ℝ} (hf : Integrable f P) {r : ℝ} (hr : 0 ≤ r)
    (hgood : ∀ ω ∈ A, ω ∈ B → f ω ≤ r) (hbound : ∀ ω, f ω ≤ 8) :
    (∫ ω, f ω ∂P) ≤ r + 8*(1-P.real A) + 8*(1-P.real B) := by
  classical
  let a := Aᶜ.indicator (fun _ : T ↦ (8 : ℝ))
  let b := Bᶜ.indicator (fun _ : T ↦ (8 : ℝ))
  have h₁ : Integrable a P := (integrable_const _).indicator₀ hA.compl
  have h₂ : Integrable b P := (integrable_const _).indicator₀ hB.compl
  have ha : (∫ ω, a ω ∂P) = 8*(1-P.real A) := by
    simp [a, integral_indicator₀ hA.compl, probReal_compl_eq_one_sub₀ hA,
      smul_eq_mul, mul_comm]
  have hb : (∫ ω, b ω ∂P) = 8*(1-P.real B) := by
    simp [b, integral_indicator₀ hB.compl, probReal_compl_eq_one_sub₀ hB,
      smul_eq_mul, mul_comm]
  calc
    _ ≤ ∫ ω, (r+a ω)+b ω ∂P := by
      apply integral_mono hf (((integrable_const r).add h₁).add h₂)
      intro ω
      by_cases h : ω ∈ A <;> by_cases k : ω ∈ B
      · simpa [a,b,h,k] using hgood ω h k
      all_goals simp [a,b,h,k]; linarith only [hbound ω, hr]
    _ = _ := by
      have hsum : Integrable (fun ω ↦ r+a ω) P := (integrable_const r).add h₁
      rw [integral_add hsum h₂,
        integral_add (integrable_const r) h₁, ha, hb, integral_const]
      simp

private theorem dist_mean_on_events {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] {A B : Set T} (hA : NullMeasurableSet A P)
    (hB : NullMeasurableSet B P) (f g : T → X × Y) (hf : AEMeasurable f P)
    (hg : AEMeasurable g P) (hfunit : ∀ ω, ‖(f ω).1‖ ≤ 1 ∧ ‖(f ω).2‖ ≤ 1)
    (hgunit : ∀ ω, ‖(g ω).1‖ ≤ 1 ∧ ‖(g ω).2‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (hgood : ∀ ω ∈ A, ω ∈ B → blockSignDistanceSq (f ω) (g ω) ≤ s) :
    (∫ ω, blockSignDistanceSq (f ω) (g ω) ∂P) ≤ s + 8*(1-P.real A) + 8*(1-P.real B) := by
  have hbound (ω : T) := dist_le_eight (f ω) (g ω) (hfunit ω) (hgunit ω)
  have hmeas : AEMeasurable (fun ω ↦ blockSignDistanceSq (f ω) (g ω)) P := by
    unfold blockSignDistanceSq
    fun_prop
  have hfin : Integrable (fun ω ↦ blockSignDistanceSq (f ω) (g ω)) P :=
    Integrable.of_bound hmeas.aestronglyMeasurable 8 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (dist_nonneg _ _)]
      exact hbound ω)
  exact mean_bound_on_events P hA hB hfin hs hgood hbound

section Design
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ I
local notation "N" => Fintype.card I
local notation "design" r => viewData (observationColumns r) id

/-- Separately normalized coefficients of the full leading fit, using the same
fixed zero-block convention as the deleted directions. -/
noncomputable def fullScoreDirection (dim : 2 ≤ N) (x y : ℝ)
    (fallback : X × Y) (r : Fin n → E) : X × Y :=
  blockScoreDirection fallback (selectedRidgeDirection x y ((0 : Fin 2).castLE dim)
    (empiricalGram (design r)))

theorem measurable_fullScoreDirection (dim : 2 ≤ N) (x y : ℝ) (fallback : X × Y) :
    Measurable (fullScoreDirection (n := n) dim x y fallback) := by
  have hG : Measurable (fun r : Fin n → E ↦ empiricalGram (design r)) := by
    apply measurable_jointGram.comp
    unfold observationColumns
    fun_prop
  exact (measurable_blockScoreDirection fallback).comp ((measurable_selectedRidgeDirection x y _).comp hG)

private theorem full_dist_of_good (dim : 2 ≤ N) (x y s : ℝ) (hs : 0 ≤ s)
    (fallback : X × Y) (r : Fin n → E) (i : Fin n)
    (h : allNormalizedDeletedDirectionsWithin dim x y s r) :
    blockSignDistanceSq (oneDeletedScoreDirection dim x y fallback r i)
      (fullScoreDirection dim x y fallback r) ≤ s^2 := by
  let Z := design r
  let k := (0 : Fin 2).castLE dim
  let v := selectedRidgeDirection x y k (leaveOneOutGram Z i)
  let w := selectedRidgeDirection x y k (empiricalGram Z)
  have hv : normalizedBlocksWithin v w s := h i
  change blockSignDistanceSq (blockScoreDirection fallback v) (blockScoreDirection fallback w) ≤ _
  rw [blockScoreDirection_eq_of_unit fallback v hv.1, blockScoreDirection_eq_of_unit fallback w hv.2.1]
  exact dist_split_le _ _ hs hv.2.2

private theorem dist_of_good (dim : 2 ≤ N) (x y s t : ℝ) (hs : 0 ≤ s+t)
    (fallback : X × Y) (r : Fin n → E) {i j : Fin n} (hij : i ≠ j)
    (h₁ : allNormalizedDeletedDirectionsWithin dim x y s r)
    (h₂ : allTwoDeletedDirectionsWithin dim x y t r) :
    blockSignDistanceSq (oneDeletedScoreDirection dim x y fallback r i)
      (twoDeletedScoreDirection dim x y fallback r i j) ≤ (s+t)^2 := by
  let Z := design r
  let k := (0 : Fin 2).castLE dim
  let v := selectedRidgeDirection x y k (leaveOneOutGram Z i)
  let z := selectedRidgeDirection x y k (leaveTwoOutGram Z i j)
  let w := selectedRidgeDirection x y k (empiricalGram Z)
  have hv : normalizedBlocksWithin v w s := h₁ i
  have hz : commonSignDirectionsWithin z w t t := h₂ i j hij
  change blockSignDistanceSq (blockScoreDirection fallback v) (blockScoreDirection fallback z) ≤ _
  rw [blockScoreDirection_eq_of_unit fallback v hv.1, blockScoreDirection_eq_of_unit fallback z hz.1]
  apply dist_split_le _ _ hs
  apply signed_triangle (toLp 2 (normalizeBlocks v)) (toLp 2 (normalizeBlocks w))
    (toLp 2 (normalizeBlocks z)) hv.2.2
  exact hz.2.2.elim (fun h ↦ (min_le_left _ _).trans h.2) (fun h ↦ (min_le_right _ _).trans h.2)

end Design

private theorem direction_rate_tendsto_zero :
    Tendsto (fun n : ℕ ↦ √(log n/n)) atTop (𝓝 0) := by
  have hl : Tendsto (fun z : ℝ ↦ log z/z) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa only [Function.comp_def, sqrt_zero] using
    (continuous_sqrt.tendsto 0).comp (hl.comp tendsto_natCast_atTop_atTop)

section Limit
variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => (Fin (pDim n) ⊕ Fin (qDim n))

/-- A deterministic upper bound tending to zero controls the expected squared signed distance
between every one-deletion fit and the fit additionally omitting a second distinct row. -/
theorem gaussian_deletedScoreDirectionDistance_mean_bound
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
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    (fallback : ∀ n, EuclideanSpace ℝ (Fin (pDim n)) × EuclideanSpace ℝ (Fin (qDim n)))
    (ha : ∀ n, ‖(fallback n).1‖ ≤ 1) (hb : ∀ n, ‖(fallback n).2‖ ≤ 1) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ n (i j : Fin n), i ≠ j →
      (∫ ω, blockSignDistanceSq
        (oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) (fun k ↦ R n k ω) i)
        (twoDeletedScoreDirection (dim n) (x n) (y n) (fallback n) (fun k ↦ R n k ω) i j)
        ∂P n) ≤ c n := by
  obtain ⟨K,hK,h₁⟩ := gaussian_normalizedDeletedDirections_tendsto_one P R S hS hi hlaw dim x y
    hx hy hℓ hσ hM hg hD hd hgap
  obtain ⟨J,hJ,h₂⟩ := gaussian_twoDeletedDirections_tendsto_one P R S hS hi hlaw dim x y
    hx hy hℓ hσ hM hg hD hd hgap
  let u (n : ℕ) := √(log n/n)
  let r (n : ℕ) (ω : W n) (i : Fin n) := R n i ω
  let A (n : ℕ) := {ω | allNormalizedDeletedDirectionsWithin (dim n) (x n) (y n) (K*u n) (r n ω)}
  let B (n : ℕ) := {ω | allTwoDeletedDirectionsWithin (dim n) (x n) (y n) (J*u n) (r n ω)}
  refine ⟨fun n ↦ (K*u n+J*u n)^2 + 8*(1-(P n).real (A n)) + 8*(1-(P n).real (B n)), ?_, ?_⟩
  · have hu : Tendsto u atTop (𝓝 0) := direction_rate_tendsto_zero
    have hA : Tendsto (fun n ↦ 1-(P n).real (A n)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h₁
    have hB : Tendsto (fun n ↦ 1-(P n).real (B n)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h₂
    have hfirst := ((hu.const_mul K).add (hu.const_mul J)).pow 2
    simpa using (hfirst.add (hA.const_mul 8)).add (hB.const_mul 8)
  · intro n i j hij
    have hm : AEMeasurable (r n) (P n) := .of_eval fun k ↦ (hlaw n k).aemeasurable
    have hA : NullMeasurableSet (A n) (P n) := hm.nullMeasurableSet_preimage
      (measurableSet_allNormalizedDeletedDirectionsWithin (dim n) (x n) (y n) (K*u n))
    have hB : NullMeasurableSet (B n) (P n) := hm.nullMeasurableSet_preimage
      (measurableSet_allTwoDeletedDirectionsWithin (dim n) (x n) (y n) (J*u n))
    let f (ω : W n) := oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) (r n ω) i
    let g (ω : W n) := twoDeletedScoreDirection (dim n) (x n) (y n) (fallback n) (r n ω) i j
    have hf : AEMeasurable f (P n) :=
      (measurable_oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) i).comp_aemeasurable hm
    have hg' : AEMeasurable g (P n) :=
      (measurable_twoDeletedScoreDirection (dim n) (x n) (y n) (fallback n) i j).comp_aemeasurable hm
    refine dist_mean_on_events (P n) hA hB f g hf hg'
      (fun _ ↦ blockScoreDirection_norm_le_one _ _ (ha n) (hb n))
      (fun _ ↦ blockScoreDirection_norm_le_one _ _ (ha n) (hb n)) (sq_nonneg _) ?_
    intro ω hv hz
    exact dist_of_good (dim n) (x n) (y n) (K*u n) (J*u n)
      (by dsimp [u]; positivity) (fallback n) (r n ω) hij hv hz

/-- The corresponding mean square comparison of the one-deletion fits with the full fit. -/
theorem gaussian_deletedFullScoreDirectionDistance_mean_bound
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
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    (fallback : ∀ n, EuclideanSpace ℝ (Fin (pDim n)) × EuclideanSpace ℝ (Fin (qDim n)))
    (ha : ∀ n, ‖(fallback n).1‖ ≤ 1) (hb : ∀ n, ‖(fallback n).2‖ ≤ 1) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ n (i : Fin n),
      (∫ ω, blockSignDistanceSq
        (oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) (fun k ↦ R n k ω) i)
        (fullScoreDirection (dim n) (x n) (y n) (fallback n) (fun k ↦ R n k ω))
        ∂P n) ≤ c n := by
  obtain ⟨K,hK,h₁⟩ := gaussian_normalizedDeletedDirections_tendsto_one P R S hS hi hlaw dim x y
    hx hy hℓ hσ hM hg hD hd hgap
  let u (n : ℕ) := √(log n/n)
  let r (n : ℕ) (ω : W n) (i : Fin n) := R n i ω
  let A (n : ℕ) := {ω | allNormalizedDeletedDirectionsWithin (dim n) (x n) (y n) (K*u n) (r n ω)}
  refine ⟨fun n ↦ (K*u n)^2 + 8*(1-(P n).real (A n)) + 8*(1-(P n).real (A n)), ?_, ?_⟩
  · have hu : Tendsto u atTop (𝓝 0) := direction_rate_tendsto_zero
    have hA : Tendsto (fun n ↦ 1-(P n).real (A n)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h₁
    simpa using ((((hu.const_mul K).pow 2).add (hA.const_mul 8)).add (hA.const_mul 8))
  · intro n i
    have hm : AEMeasurable (r n) (P n) := .of_eval fun k ↦ (hlaw n k).aemeasurable
    have hA : NullMeasurableSet (A n) (P n) := hm.nullMeasurableSet_preimage
      (measurableSet_allNormalizedDeletedDirectionsWithin (dim n) (x n) (y n) (K*u n))
    let f (ω : W n) := oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) (r n ω) i
    let g (ω : W n) := fullScoreDirection (dim n) (x n) (y n) (fallback n) (r n ω)
    have hf : AEMeasurable f (P n) :=
      (measurable_oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) i).comp_aemeasurable hm
    have hg' : AEMeasurable g (P n) :=
      (measurable_fullScoreDirection (dim n) (x n) (y n) (fallback n)).comp_aemeasurable hm
    refine dist_mean_on_events (P n) hA hA f g hf hg'
      (fun _ ↦ blockScoreDirection_norm_le_one _ _ (ha n) (hb n))
      (fun _ ↦ blockScoreDirection_norm_le_one _ _ (ha n) (hb n)) (sq_nonneg _) ?_
    exact fun ω hv _ ↦ full_dist_of_good (dim n) (x n) (y n) (K*u n)
      (by dsimp [u]; positivity) (fallback n) (r n ω) i hv

end Limit
end Papers.arxiv_2612_50207
