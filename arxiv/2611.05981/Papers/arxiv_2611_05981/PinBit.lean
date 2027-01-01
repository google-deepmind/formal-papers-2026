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

public import Papers.arxiv_2611_05981.PinAverage
public import Papers.arxiv_2611_05981.TreeUpdate

/-!
# Bit marginals and the binary entropy bound
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

open TreeUpdate

variable {A : Type} [Fintype A] {n : ℕ} {p : ℝ}

/-- Bernoulli law with probability `p` for the value true. -/
@[expose] def bern (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : CoreLaw.Dist Bool where
  wt := signed p
  pos b := (signed_mem hp b).1
  total := by simp [signed]

/-- A fair bit. -/
@[expose] def fair := bern (1 / 2) (by constructor <;> norm_num)

theorem E_fair (f : Bool → ℝ) : E fair f = (f true + f false) / 2 := by
  simp only [E, Fintype.sum_bool, fair, bern, signed, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Probability that a Boolean observation returns true. -/
@[expose] def prob (μ : CoreLaw.Dist A) (J : A → Bool) := (imageLaw μ J).wt true

/-- Probability of one at coordinate `i`. -/
@[expose] def marg (μ : CoreLaw.Dist (Assignment n)) (i : Fin n) := prob μ (bit i)

theorem prob_mem (μ : CoreLaw.Dist A) (J : A → Bool) :
    prob μ J ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨μ.nonneg _, μ.le_one _⟩

theorem marg_mem (μ : CoreLaw.Dist (Assignment n)) (i : Fin n) :
    marg μ i ∈ Set.Icc (0 : ℝ) 1 := prob_mem _ _

theorem image_bit (μ : CoreLaw.Dist A) (J : A → Bool) (b : Bool) :
    (imageLaw μ J).wt b = signed (prob μ J) b := by
  cases b
  · have h := (imageLaw μ J).total
    rw [Fintype.sum_bool] at h
    simp only [signed, Bool.false_eq_true, ↓reduceIte, prob]
    linarith
  · rfl

theorem signed_sum (p : ℝ) : (∑ b, signed p b) = 1 := by simp [signed]

private theorem entropy_term (hp : 0 ≤ p) : p * -log p ≤ 2 * (√p - p) := by
  rcases hp.eq_or_lt with he|ht
  · simp [← he]
  have hs := sqrt_pos.mpr ht
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hs)) ht.le
  rw [log_inv, log_sqrt ht.le, mul_sub, show p * (√p)⁻¹ = √p by
    rw [← div_eq_mul_inv, div_eq_iff hs.ne', mul_self_sqrt ht.le]] at h
  linarith only [h]

theorem H_variance (μ : CoreLaw.Dist A) (J : A → Bool) :
    H μ J ≤ 2 * √(prob μ J * (1 - prob μ J)) := by
  let p := prob μ J
  obtain ⟨hp, hp'⟩ := prob_mem μ J
  have he : H μ J = p * -log p + (1 - p) * -log (1 - p) := by
    rw [H, ← E_image μ J (fun b ↦ -log ((imageLaw μ J).wt b)), E, Fintype.sum_bool]
    simp [image_bit, signed, p]
  rw [he, sqrt_mul hp]
  have h₁ : √p ≤ 1 := by simpa using sqrt_le_sqrt hp'
  have h₂ : √(1 - p) ≤ 1 := by simpa using sqrt_le_sqrt (sub_le_self 1 hp)
  change _ ≤ 2 * (√p * √(1 - p))
  linarith only [entropy_term (show 0 ≤ p from hp), entropy_term (p := 1 - p) (sub_nonneg.mpr hp'),
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

end

end

end Papers.arxiv_2611_05981.Pinning
