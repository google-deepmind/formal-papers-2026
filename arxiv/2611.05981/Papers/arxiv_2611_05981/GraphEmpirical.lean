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

public import Papers.arxiv_2611_05981.GraphMoments

/-!
# Convergence of the empirical prior distribution in mean total variation
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter Augmentation
open scoped Topology

variable {d K t : ℕ} {α b : ℝ} {f : ℝ → ℝ}

theorem absolute_by_moments (g : ∀ i, Graph d i → ℝ)
    (h₁ : Tendsto (fun i ↦ random d i (g i)) (density α) (𝓝 b))
    (h₂ : Tendsto (fun i ↦ random d i (fun F ↦ g i F * g i F)) (density α) (𝓝 (b * b))) :
    Tendsto (fun i ↦ random d i (fun F ↦ |g i F - b|)) (density α) (𝓝 0) := by
  have ht := ((h₂.sub (h₁.const_mul (2 * b))).add_const (b ^ 2)).sqrt
  rw [show b * b - 2 * b * b + b ^ 2 = 0 by ring, sqrt_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ E_nonneg fun _ _ ↦ abs_nonneg _) fun i ↦ ?_
  let μ := formulaLaw (fits d i.1) i.2
  let u := fun y : FormulaDraw (size d i.1) (d + 1) i.2 ↦ g i (bag y)
  apply le_sqrt_of_sq_le
  refine (E_sq μ (fun y ↦ |u y - b|)).trans ?_
  change _ ≤ E μ (fun y ↦ u y * u y) - 2 * b * E μ u + b ^ 2
  rw [← E_mul, ← E_sub, ← E_const μ (b ^ 2), ← E_add]
  exact E_mono fun y _ ↦ by rw [sq_abs]; exact le_of_eq (by ring)

theorem empirical_mean (hd : 0 < d) (hD : 0 ≤ (d + 1) * α)
    (ht : Tendsto (meanVariation d K t (free hd hD K t)) (density α) (𝓝 0))
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i ↦ random d i (fun F ↦ empirical (positive d i.1) K (t + 1) F f))
      (density α) (𝓝 (reference (free hd hD K (t + 1)) f)) := by
  have hb : Tendsto (fun i ↦ random d i (fun _ ↦ 1)) (density α) (𝓝 1) := by
    simp only [random, E_const]
    exact tendsto_const_nhds
  have hx := weighted_limit hd hD (stable_one d) hb ht hf
  simp only [one_mul] at hx
  exact hx

theorem empirical_step (hd : 0 < d) (hD : 0 ≤ (d + 1) * α)
    (ht : Tendsto (meanVariation d K t (free hd hD K t)) (density α) (𝓝 0))
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i ↦ random d i (fun F ↦
      |empirical (positive d i.1) K (t + 1) F f - reference (free hd hD K (t + 1)) f|))
        (density α) (𝓝 0) := by
  have h₁ := empirical_mean hd hD ht hf
  have h₂ := weighted_limit (b := reference (free hd hD K (t + 1)) f)
    hd hD (stable_empirical d K (t + 1) hf) h₁ ht hf
  exact absolute_by_moments (d := d)
    (fun i F ↦ empirical (positive d i.1) K (t + 1) F f) h₁ h₂

theorem meanVariation_zero (hd : 0 < d) (hD : 0 ≤ (d + 1) * α) (K t : ℕ) :
    Tendsto (meanVariation d K t (free hd hD K t)) (density α) (𝓝 0) := by
  induction t with
  | zero =>
    have he : meanVariation d K 0 (free hd hD K 0) = fun _ ↦ 0 := by
      funext i
      have hz (z : ℝ) : reference (free hd hD K 0) (point z) = point z (1 / 2) :=
        E_const fair _
      simp only [meanVariation, random, variation, prior, hz, E_const, sub_self,
        abs_zero, sum_const_zero]
    rw [he]
    exact tendsto_const_nhds
  | succ t ih =>
    have ht := tendsto_finsetSum (support (free hd hD K (t + 1))) fun z _ ↦
      empirical_step hd hD ih (point_unit z)
    change Tendsto (fun i ↦ meanVariation d K (t + 1) (free hd hD K (t + 1)) i)
      (density α) (𝓝 0)
    simpa only [meanVariation, random, variation, E_sum, sum_const_zero, empirical] using ht

/-- A test need only be bounded on the finite prior range at this cutoff and depth. -/
theorem empirical_limit (hd : 0 < d) (hD : 0 ≤ (d + 1) * α) (K t : ℕ) (f : ℝ → ℝ) :
    Tendsto (fun i ↦ random d i (fun F ↦
      |empirical (positive d i.1) K t F f - reference (free hd hD K t) f|))
        (density α) (𝓝 0) := by
  obtain ⟨c, _, hc, _⟩ := prior_bounded hd hD K t f
  have h := (meanVariation_zero hd hD K t).mul_const c
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ E_nonneg fun _ _ ↦ abs_nonneg _) ?_
  intro i
  simp only [meanVariation, random]
  rw [← E_scale]
  exact E_mono fun y _ ↦ variation_test _ _ _ (prior_range hd hD K t (bag y)) f hc

end

end

end Papers.arxiv_2611_05981.GraphLaw
