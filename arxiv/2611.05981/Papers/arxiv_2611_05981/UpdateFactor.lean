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

public import Papers.arxiv_2611_05981.OrdinaryTree

/-!
# First and second moments of a signed clause factor
-/

namespace Papers.arxiv_2611_05981.Comparison

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {A : Type} [Fintype A] {μ : CoreLaw.Dist A} {d N : ℕ}

/-- Mean ordinary degree at clause width `d+1` and scaled density `L`. -/
@[expose] def rate (d : ℕ) (L : ℝ) := (2 : ℝ) ^ (d + 1) * L

theorem rate_nonneg (d : ℕ) {L : ℝ} (h : 0 ≤ L) : 0 ≤ rate d L := by unfold rate; positivity

/-- Probability that a uniform clause is satisfied. -/
@[expose] def keep (d : ℕ) : ℝ := 1 - (1 / 2) * (1 / 2) ^ d

theorem keep_bounds (d : ℕ) : keep d ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by unfold keep; linarith, sub_le_self _ (by positivity)⟩

theorem keep_rate (d : ℕ) (L : ℝ) : rate d L * (keep d - 1) = -L := by
  rw [keep, rate, pow_succ, div_pow, one_pow]
  field_simp
  ring

/-- Signed second moment of one child. -/
@[expose] def second (μ : CoreLaw.Dist A) (p : A → ℝ) :=
  E (pair μ fair) fun z ↦ Ordinary.flip p z ^ 2

theorem risk_first (μ : CoreLaw.Dist A) (p : A → ℝ) (d : ℕ) :
    E (iid (pair μ fair) d) (risk (Ordinary.flip p)) = (1 / 2) ^ d := by
  unfold risk
  rw [E_product, flip_first]

theorem risk_second (μ : CoreLaw.Dist A) (p : A → ℝ) (d : ℕ) :
    E (iid (pair μ fair) d) (fun x ↦ risk (Ordinary.flip p) x ^ 2) = second μ p ^ d := by
  simp only [risk, ← prod_pow]
  exact E_product _ (fun z ↦ Ordinary.flip p z ^ 2) _

theorem row_first (μ : CoreLaw.Dist A) (p : A → ℝ) (d : ℕ) (b : Bool) :
    E (row μ d) (rowFactor p b) = keep d := by
  have h (x : Fin d → A × Bool) : E fair (fun c ↦ rowFactor p b (x, c)) =
      1 - (1 / 2) * risk (Ordinary.flip p) x := by
    cases b <;> simp [E_fair, rowFactor] <;> ring
  simp only [row, E_pair, h, E_sub, E_const, E_mul, risk_first, keep]

theorem row_second (μ : CoreLaw.Dist A) (p : A → ℝ) (d : ℕ) (b : Bool) :
    E (row μ d) (fun x ↦ rowFactor p b x ^ 2) =
      1 - (1 / 2) ^ d + 1 / 2 * second μ p ^ d := by
  have h (x : Fin d → A × Bool) : E fair (fun c ↦ rowFactor p b (x, c) ^ 2) =
      1 - risk (Ordinary.flip p) x + 1 / 2 * risk (Ordinary.flip p) x ^ 2 := by
    cases b <;> simp [E_fair, rowFactor] <;> ring
  simp only [row, E_pair, h, E_add, E_sub, E_mul, E_const, risk_first, risk_second]

end

end

end Papers.arxiv_2611_05981.Comparison
