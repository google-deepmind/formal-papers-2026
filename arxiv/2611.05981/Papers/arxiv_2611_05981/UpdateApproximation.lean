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

public import Papers.arxiv_2611_05981.UpdateWeighted

/-!
# A uniform comparison with the planted posterior
-/

namespace Papers.arxiv_2611_05981.Comparison

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {d : ℕ} {L c η : ℝ} {φ : ℝ → ℝ}

theorem average_abs (x y η : ℝ) :
    4 * η * |1 - (x + y) / 2| ≤ (x - 1) ^ 2 + (y - 1) ^ 2 + 2 * η ^ 2 := by
  rcases le_total 0 (1 - (x + y) / 2) with h|h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (x - 1 + η), sq_nonneg (y - 1 + η)]
  rw [abs_of_nonpos h]
  linarith only [sq_nonneg (x - 1 - η), sq_nonneg (y - 1 - η)]

/-- Two conditional second moments before averaging over the number of clauses. -/
@[expose] def quadratic (X : Signal) (d : ℕ) (L η : ℝ) (N : ℕ) :=
  E (iid (row X.law d) N) (fun x ↦ (likelihood L X.prior false x - 1) ^ 2 +
    (likelihood L X.prior true x - 1) ^ 2 + 2 * η ^ 2)

theorem quadratic_sum (X : Signal) (d : ℕ) (L η : ℝ) :
    HasSum (fun N ↦ pois (rate d L) N * quadratic X d L η N)
      (2 * (exp (cost X.law X.prior d L) - 1) + 2 * η ^ 2) := by
  have hs := ((likelihood_error X.law X.prior false d L).add
    (likelihood_error X.law X.prior true d L)).add ((pois_total (rate d L)).mul_right (2 * η ^ 2))
  rw [← two_mul, one_mul] at hs
  refine hs.congr_fun fun i ↦ ?_
  simp only [quadratic, E_add, E_const, mul_add]

theorem degree_abs (X : Signal) (h₁ : 0 < d) (L : ℝ) (N : ℕ) (hη : 0 ≤ η)
    (hc : 0 ≤ c) (hf : ∀ q ∈ Set.Icc (0 : ℝ) 1, |φ q| ≤ c) :
    4 * η * |(step X h₁ N).test (fun _ b ↦ φ b) - plantAt X.law X.post d L φ N| ≤
      c * quadratic X d L η N := by
  apply le_trans (mul_le_mul_of_nonneg_left (change_law X h₁ L N hf) (by positivity))
  rw [mul_left_comm, ← E_mul]
  refine mul_le_mul_of_nonneg_left (E_mono fun x _ ↦ ?_) hc
  rw [density_eq]
  exact average_abs _ _ _

theorem approximation (X : Signal) (h₁ : 0 < d) (hL : 0 ≤ L) (hη : 0 < η)
    (he : exp (cost X.law X.prior d L) - 1 ≤ η ^ 2)
    (hc : 0 ≤ c) (hf : ∀ q ∈ Set.Icc (0 : ℝ) 1, |φ q| ≤ c) :
    |ordinary X h₁ (rate d L) (fun _ b ↦ φ b) - plant X.law X.post d L φ| ≤ c * η := by
  let f := fun N ↦ (step X h₁ N).test (fun _ b ↦ φ b) - plantAt X.law X.post d L φ N
  have hm : HasSum (fun N ↦ pois (rate d L) N * f N)
      (ordinary X h₁ (rate d L) (fun _ b ↦ φ b) - plant X.law X.post d L φ) := by
    refine ((ordinary_sum X h₁ (rate_nonneg d hL) (φ := fun _ b ↦ φ b) (fun _ _ ↦ hf)).sub
      (plant_sum X.law X.unit d hL hf)).congr_fun fun N ↦ ?_
    rw [← mul_sub]
  have hs : HasSum (fun N ↦ pois (rate d L) N * (c * quadratic X d L η N / (4 * η)))
      (c * (2 * (exp (cost X.law X.prior d L) - 1) + 2 * η ^ 2) / (4 * η)) :=
    (((quadratic_sum X d L η).mul_left c).div_const (4 * η)).congr_fun fun _ ↦ by ring
  apply le_trans (poisson_abs (rate_nonneg d hL) hm hs fun i ↦
    (le_div_iff₀' (by positivity)).mpr (degree_abs X h₁ L i hη.le hc hf))
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hc]

end

end

end Papers.arxiv_2611_05981.Comparison
