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

public import Papers.arxiv_2611_05981.UpdateSeries

/-!
# Ordinary and planted averages of a posterior test
-/

namespace Papers.arxiv_2611_05981.Comparison

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {A : Type} [Fintype A] {d N : ℕ} {L c : ℝ} {p : A → ℝ} {φ : ℝ → ℝ}

/-- Planted density before the Poisson average. -/
@[expose] def density (L : ℝ) (p : A → ℝ) (x : Fin N → Row A d) :=
  exp L / 2 * F p x

omit [Fintype A] in
theorem density_eq (L : ℝ) (p : A → ℝ) (x : Fin N → Row A d) :
    density L p x = (likelihood L p false x + likelihood L p true x) / 2 := by
  unfold density likelihood F normalizer
  ring

theorem density_sum (μ : CoreLaw.Dist A) (p : A → ℝ) (d : ℕ) (L : ℝ) :
    HasSum (fun N ↦ pois (rate d L) N * E (iid (row μ d) N) (density L p)) 1 := by
  have h := ((likelihood_first μ p false d L).add (likelihood_first μ p true d L)).div_const 2
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h
  refine h.congr_fun fun N ↦ ?_
  rw [show (density L p : (Fin N → Row A d) → ℝ) = (fun x ↦
      (likelihood L p false x + likelihood L p true x) / 2) by ext; exact density_eq _ _ _]
  simp only [div_eq_inv_mul, E_mul, E_add]
  ring

/-- Term at degree `N` in the planted posterior test. -/
@[expose] def plantAt (μ : CoreLaw.Dist A) (p : A → ℝ) (d : ℕ) (L : ℝ) (φ : ℝ → ℝ) (N : ℕ) :=
  E (iid (row μ d) N) fun x ↦ density L p x * φ (root p x)

/-- Planted update starting from a finite child distribution. -/
@[expose] def plant (μ : CoreLaw.Dist A) (p : A → ℝ) (d : ℕ) (L : ℝ) (φ : ℝ → ℝ) :=
  ∑' N, pois (rate d L) N * plantAt μ p d L φ N

theorem plant_sum (μ : CoreLaw.Dist A) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) (hL : 0 ≤ L) (hf : ∀ q ∈ Set.Icc (0 : ℝ) 1, |φ q| ≤ c) :
    HasSum (fun N ↦ pois (rate d L) N * plantAt μ p d L φ N) (plant μ p d L φ) := by
  have hs : HasSum (fun N ↦ pois (rate d L) N * (c * E (iid (row μ d) N) (density L p)))
      (c * 1) := ((density_sum μ p d L).mul_left c).congr_fun fun _ ↦ by ring
  refine Summable.hasSum (poisson_dom (rate_nonneg d hL) hs fun N ↦ ?_)
  apply (abs_E _ _).trans
  rw [← E_mul]
  refine E_mono fun x _ ↦ ?_
  have hn : 0 ≤ density L p x := mul_nonneg (by positivity) (F_nonneg hp x)
  rw [abs_mul, abs_of_nonneg hn, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hf _ (root_mem hp x)) hn

theorem change_law (X : Signal) (h₁ : 0 < d) (L : ℝ) (N : ℕ)
    (hf : ∀ q ∈ Set.Icc (0 : ℝ) 1, |φ q| ≤ c) :
    |(step X h₁ N).test (fun _ b ↦ φ b) - plantAt X.law X.post d L φ N| ≤
      c * E (iid (row X.law d) N) (fun x ↦ |1 - density L X.prior x|) := by
  let f := fun z : Fin N → Row ℝ d ↦ |1 - density L id z|
  have he : E (iid (row X.law d) N) (fun x ↦
      F X.post x / F X.prior x * |1 - density L X.prior x|) =
      E (iid (row X.law d) N) (fun x ↦ |1 - density L X.prior x|) :=
    X.same.reweight X.interior h₁ N f
  change |E (tilt X h₁ N) (fun x ↦ φ (root X.post x)) - _| ≤ _
  rw [E_tilt, plantAt, ← E_sub, ← he, ← E_mul]
  refine (abs_E _ _).trans (E_mono fun x _ ↦ ?_)
  have hp := F_pos h₁ X.interior x
  have ht := div_nonneg (F_nonneg X.unit x) hp.le
  rw [← sub_mul, show F X.post x / F X.prior x - density L X.post x =
      F X.post x / F X.prior x * (1 - density L X.prior x) by
    unfold density
    field_simp, abs_mul, abs_mul, abs_of_nonneg ht, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hf _ (root_mem X.unit x)) (mul_nonneg ht (abs_nonneg _))

end

end

end Papers.arxiv_2611_05981.Comparison
