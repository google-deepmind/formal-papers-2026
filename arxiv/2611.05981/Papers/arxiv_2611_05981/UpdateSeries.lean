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

public import Papers.arxiv_2611_05981.UpdateMoments

/-!
# Estimates for tests of the Poisson mixture
-/

namespace Papers.arxiv_2611_05981.Comparison

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {A : Type} [Fintype A] {d N K : ℕ} {D L m c : ℝ} {f g : ℕ → ℝ}

theorem poisson_dom (hD : 0 ≤ D) (hs : HasSum (fun i ↦ pois D i * g i) c)
    (hf : ∀ i, |f i| ≤ g i) : Summable (fun i ↦ pois D i * f i) := by
  refine Summable.of_norm_bounded hs.summable fun i ↦ ?_
  rw [norm_eq_abs, abs_mul, abs_of_nonneg (pois_nonneg hD i)]
  exact mul_le_mul_of_nonneg_left (hf i) (pois_nonneg hD i)

theorem poisson_abs (hD : 0 ≤ D) (hm : HasSum (fun i ↦ pois D i * f i) m)
    (hs : HasSum (fun i ↦ pois D i * g i) c) (hf : ∀ i, |f i| ≤ g i) : |m| ≤ c := by
  rw [abs_le]
  constructor
  · refine hasSum_le ?_ hs.neg hm
    intro i
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hf i)).1 (pois_nonneg hD i)
  exact hasSum_le (fun i ↦ mul_le_mul_of_nonneg_left (abs_le.mp (hf i)).2
    (pois_nonneg hD i)) hm hs

theorem poisson_cut (hD : 0 ≤ D) (hm : HasSum (fun i ↦ pois D i * f i) m)
    (hf : ∀ i, |f i| ≤ c) (K : ℕ) : |avg hD K f - m| ≤ 2 * tail D K * c := by
  have ht := (hasSum_nat_add_iff' K).mpr hm
  have hu := (hasSum_nat_add_iff' K).mpr (pois_total D)
  have hv : |m - ∑ i ∈ range K, pois D i * f i| ≤ tail D K * c := by
    rw [abs_le]
    constructor
    · refine hasSum_le ?_ (hu.mul_right c).neg ht
      intro i
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hf _)).1 (pois_nonneg hD _)
    exact hasSum_le (fun i ↦ mul_le_mul_of_nonneg_left (abs_le.mp (hf _)).2
      (pois_nonneg hD _)) ht (hu.mul_right c)
  have hx := mul_le_mul_of_nonneg_left (hf 0) (tail_nonneg hD K)
  rw [← abs_of_nonneg (tail_nonneg hD K), ← abs_mul, abs_of_nonneg (tail_nonneg hD K)] at hx
  rw [avg_eq, abs_le]
  constructor <;> linarith only [(abs_le.mp hv).1, (abs_le.mp hv).2,
    (abs_le.mp hx).1, (abs_le.mp hx).2]

/-- Poisson mixture of fixed-degree ordinary updates, evaluated at a bounded pair test. -/
@[expose] def ordinary (X : Signal) (h₁ : 0 < d) (D : ℝ) (φ : ℝ → ℝ → ℝ) :=
  ∑' N, pois D N * (step X h₁ N).test φ

theorem ordinary_sum (X : Signal) (h₁ : 0 < d) (hD : 0 ≤ D)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1, |φ p q| ≤ c) :
    HasSum (fun N ↦ pois D N * (step X h₁ N).test φ) (ordinary X h₁ D φ) := by
  refine Summable.hasSum (poisson_dom (g := fun _ ↦ c) hD ((pois_total D).mul_right c) ?_)
  intro N
  exact (abs_E _ _).trans (E_le fun a _ ↦ hφ _ ((step X h₁ N).closed a) _ ((step X h₁ N).unit a))

theorem cut_error (X : Signal) (h₁ : 0 < d) (hD : 0 ≤ D) (K : ℕ)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1, |φ p q| ≤ c) :
    |(advance X h₁ hD K).test φ - ordinary X h₁ D φ| ≤ 2 * tail D K * c := by
  rw [advance_test]
  refine poisson_cut hD (ordinary_sum X h₁ hD hφ) (fun N ↦ ?_) K
  exact (abs_E _ _).trans (E_le fun a _ ↦ hφ _ ((step X h₁ N).closed a) _ ((step X h₁ N).unit a))

end

end

end Papers.arxiv_2611_05981.Comparison
