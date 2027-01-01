module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PlantedRecMass
public import Papers.arxiv_2611_05981.PlantedRecUnfrozen
public import Papers.arxiv_2611_05981.SymmetricReference

/-!
# Lemma 4.3 for arbitrary bit-marginal laws and bounded Borel tests
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open _root_.Papers.arxiv_2611_05981.Symmetric

variable {μ : ProbabilityMeasure BitProb} {d : ℕ} {L U : ℝ}

theorem scalar_envelopes (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 0 ≤ L) :
    let ν := field (d * L) (sym μ)
    let ν' := field (d * L) (sym (planted μ d hL))
    mass ν' ≤ beta d L * exp (h ν) ∧ u ν' ≤ beta d L * exp (u ν) := by
  have hs : 0 ≤ (d : ℝ) * L := by positivity
  constructor
  · rw [planted_symmetric, field_mass hs, mean_planted _ _ _ bias_cont.measurable bias_abs]
    exact weighted_bound μ d hL
  rw [field_u hs, field_u hs, fraction_eq (planted μ d hL),
    mean_planted _ _ _ soft_measurable soft_abs]
  exact unfrozen_bound μ d hL

theorem output_pairing (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 0 ≤ L)
    {ψ : BitProb → ℝ} {C : ℝ} (hm : Measurable ψ) (hb : ∀ p, |ψ p| ≤ C)
    (hz : ψ 0 = 0) (ho : ψ 1 = 0) :
    (∫ z, cosh z * ψ (marginal z) ∂field (d * L) (sym (planted μ d hL))) =
      d * L * direct μ d L ψ := by
  have hs : 0 ≤ (d : ℝ) * L := by positivity
  have he (x : BitProb) : soft x * ψ x = ψ x := by
    by_cases h : x = 0 ∨ x = 1
    · rcases h with rfl|rfl <;> simp [hz, ho]
    simp [soft, h]
  rw [planted_symmetric, field_lift hs _ hm, interior_test hs, funext he,
    mean_planted _ _ _ hm hb]

theorem one_step_error (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 1 ≤ L)
    (hu : u (field (d * L) (sym μ)) ≤ U) {ψ : BitProb → ℝ}
    (hm : Measurable ψ) (hb : ∀ p, |ψ p| ≤ 1) (hz : ψ 0 = 0) (ho : ψ 1 = 0) :
    let ν := field (d * L) (sym μ)
    let ν' := field (d * L) (sym (planted μ d (zero_le_one.trans hL)))
    |(∫ z, cosh z * ψ (marginal z) ∂ν') -
       ∫ z, cosh z * ψ (marginal z) ∂update (beta d L) ν| ≤
      errorFactor (beta d L) U * (u ν ^ 2 / L) := by
  have hl := zero_le_one.trans hL
  have hs : 0 ≤ (d : ℝ) * L := by positivity
  have hp : 0 ≤ beta d L := by unfold beta; positivity
  dsimp only
  rw [output_pairing μ d hl hm hb hz ho, ← (field_symm hs μ).reference_integral hp hm hb,
    posterior_field hs, field_u hs]
  rw [field_u hs] at hu
  exact planted_error μ d hL hu hm hb hz ho

/-- A bound on the norm of the difference of the cosh-weighted laws,
in the dual convention for total variation. -/
@[expose] def WeightedTV (ν ρ : Measure ℝ) (δ : ℝ) :=
  ∀ φ : ℝ → ℝ, Measurable φ → (∀ x, |φ x| ≤ 1) →
    |(∫ z, cosh z * φ z ∂ν) - ∫ z, cosh z * φ z ∂ρ| ≤ δ

variable {ν ρ : Measure ℝ} {δ β γ B : ℝ}

theorem WeightedTV.close (he : WeightedTV ν ρ δ) :
    Close (posterior ν) (posterior ρ) δ := by
  intro φ hm C hc hb
  rw [posterior_integral _ hm, posterior_integral _ hm]
  rcases hc.eq_or_lt with hc|hc
  · have hz (p) : φ p = 0 := abs_nonpos_iff.mp ((hb p).trans_eq hc.symm)
    simp [hz, ← hc]
  have hx (z : ℝ) : |φ (marginal z) / C| ≤ 1 := by
    rw [abs_div, abs_of_pos hc, div_le_one hc]
    exact hb _
  have ht := he (fun z ↦ φ (marginal z) / C)
    ((hm.comp marginal_cont.measurable).div_const C) hx
  simp only [← mul_div_assoc, integral_div, ← sub_div, abs_div, abs_of_pos hc] at ht
  exact (div_le_iff₀ hc).mp ht

theorem update_lipschitz (hν : Admissible ν) (hρ : Admissible ρ)
    (he : WeightedTV ν ρ δ) (hd : 0 ≤ δ) (hu : u ν ≤ U) (hv : u ρ ≤ U)
    (hb : 0 ≤ β) (hg : 0 ≤ γ) (hB : β ≤ B) :
    WeightedTV (update β ν) (update γ ρ) ((|β - γ| + 8 * B * δ) * exp (1 + 4 * U)) := by
  intro φ hm hc
  let ψ := fun x : BitProb ↦ φ (logit x)
  have hm' : Measurable ψ := hm.comp logit_measurable
  have hc' (x : BitProb) : |ψ x| ≤ 1 := hc _
  have := hν.posterior_finite
  have := hρ.posterior_finite
  rw [← posterior_mass] at hu hv
  have ht := reference_lipschitz he.close hd hu hv
    ((abs_of_nonneg hb).le.trans hB) γ hm' hc'
  rw [hν.reference_integral hb hm' hc', hρ.reference_integral hg hm' hc'] at ht
  simpa only [ψ, marginal, logit_q] using ht

end

end

end Papers.arxiv_2611_05981.PlantedRec
