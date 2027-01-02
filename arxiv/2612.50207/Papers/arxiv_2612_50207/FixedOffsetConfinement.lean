/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SmallestSchurSlope
public import Papers.arxiv_2612_50207.EdgeConfinementRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Leading-root confinement from two fixed marginal edge estimates -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix SphericalDesign MeasureTheory Filter Set
open scoped Topology

/-- Two marginal estimates at the fixed offsets ±1 suffice when the first ridge penalty
is bounded below. The empirical Schur slope extends these bounds to a wider bracket.
Multiplying the residuals by the indicator of G restricts their tails to that event. -/
theorem signedSampleSchur_leadingRoot_confinement_fixed_offsets
    {p q r : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Ω n → Matrix (Fin (r n)) (Fin (p n)) ℝ)
    (Y : ∀ n, Ω n → Matrix (Fin (r n)) (Fin (q n)) ℝ)
    (hp : ∀ n, 0 < p n) (x y : ℕ → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hpen : ∀ᶠ n in atTop, ℓ ≤ x n ∧ 0 < y n)
    (e : ∀ n, Ω n → ℝ) (L : ∀ n, Ω n → ℝ → ℝ)
    (G : ∀ n, Set (Ω n)) (hG : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    let d := fun n : ℕ ↦ (n:ℝ)^(-(2/3 : ℝ))
    let dim := fun n : ℕ ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    let s := fun n ω ↦ selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩
      (bulkGram n (fromCols (X n ω) (Y n ω)))
    let err := fun n ω t ↦ signedSampleSchurMinEigenvalue n (X n ω) (Y n ω) (x n) (y n) (hp n) t
      - L n ω t
    let left := fun n ↦ (G n).indicator (fun ω ↦ err n ω (e n ω-d n))
    let right := fun n ↦ (G n).indicator (fun ω ↦ err n ω (e n ω+d n))
    (∀ᶠ n in atTop, ∀ ω ∈ G n, a ≤ e n ω ∧ L n ω (e n ω-d n) ≤ 0 ∧ 0 ≤ L n ω (e n ω+d n)) →
      IsBoundedInProbabilityAtRate P left d → IsBoundedInProbabilityAtRate P right d →
      IsBoundedInProbabilityAtRate P (fun n ω ↦ s n ω - e n ω) d := by
  intro d dim s err left right hshape hleft hright ε hε
  have hε₃ : 0 < ε/3 := by positivity
  obtain ⟨k₁, hk₁, h₁⟩ := hleft (ε/3) hε₃
  obtain ⟨k₂, _, h₂⟩ := hright (ε/3) hε₃
  let K := max k₁ k₂
  let M := 1 + K/ℓ
  have hK : 0 < K := hk₁.trans_le (le_max_left _ _)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hd : Tendsto d atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have hwidth := hd.const_mul M
  rw [mul_zero] at hwidth
  refine ⟨M, hM, ?_⟩
  filter_upwards [hpen, hshape, eventually_gt_atTop (0:ℕ), hwidth.eventually_lt_const ha,
    hG.eventually_lt_const hε₃, h₁, h₂] with n hx hs hn hsmall hbad hL hR
  have hd₀ : 0 ≤ d n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hdiff : M*d n - d n = (K/ℓ)*d n := by dsimp [M]; ring
  have hdiff₀ : 0 ≤ (K/ℓ)*d n := mul_nonneg (div_nonneg hK.le hℓ.le) hd₀
  have hroom : K*d n ≤ x n * (M*d n - d n) := by
    rw [hdiff]
    calc K*d n = ℓ * ((K/ℓ)*d n) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right hx.1 hdiff₀
  let B₁ := {ω : Ω n | k₁*d n < |left n ω|}
  let B₂ := {ω : Ω n | k₂*d n < |right n ω|}
  have cover : {ω : Ω n | M*d n < |s n ω - e n ω|} ⊆ ((G n)ᶜ ∪ B₁) ∪ B₂ := by
    intro ω hω
    by_cases hg : ω ∈ G n
    · by_cases bl : ω ∈ B₁
      · exact Or.inl (Or.inr bl)
      by_cases br : ω ∈ B₂
      · exact Or.inr br
      have hl := (abs_le.mp (le_of_not_gt (show ¬ k₁*d n < |left n ω| from bl))).2
      have hr := (abs_le.mp (le_of_not_gt (show ¬ k₂*d n < |right n ω| from br))).1
      rw [show left n ω = err n ω (e n ω-d n) from indicator_of_mem hg _] at hl
      rw [show right n ω = err n ω (e n ω+d n) from indicator_of_mem hg _] at hr
      obtain ⟨he, hedgeL, hedgeR⟩ := hs ω hg
      have hleftRoom := (mul_le_mul_of_nonneg_right (le_max_left k₁ k₂) hd₀).trans hroom
      have hrightRoom := (mul_le_mul_of_nonneg_right (le_max_right k₁ k₂) hd₀).trans hroom
      dsimp only [err] at hl hr
      obtain ⟨ble, bre⟩ := signedSampleSchurMinEigenvalue_bracket_from_inner n (X n ω) (Y n ω)
        (hp n) (dim n) hn (hℓ.trans_le hx.1) hx.2 hd₀
        (show d n ≤ M*d n by linarith only [hdiff, hdiff₀]) (sub_pos.mpr (hsmall.trans_le he))
        (by linarith only [hl, hedgeL, hleftRoom]) (by linarith only [hr, hedgeR, hrightRoom])
      change e n ω-M*d n ≤ s n ω at ble
      change s n ω ≤ e n ω+M*d n at bre
      have close : |s n ω - e n ω| ≤ M*d n :=
        abs_le.mpr ⟨by linarith only [ble], by linarith only [bre]⟩
      exact False.elim ((not_lt_of_ge close) hω)
    · exact Or.inl (Or.inl hg)
  have hprob := (measureReal_mono (μ := P n) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  exact hprob.trans ((add_le_add (add_le_add hbad.le hL) hR).trans (by linarith))

end Papers.arxiv_2612_50207
