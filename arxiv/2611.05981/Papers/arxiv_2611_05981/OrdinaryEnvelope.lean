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

public import Papers.arxiv_2611_05981.OrdinaryProduct

/-!
# The inverse bias envelope and signed second moments
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A : Type} [Fintype A] {x v : ℝ}

/-- The reciprocal of the smaller bit probability, used at interior marginals. -/
@[expose] def G (x : ℝ) := (min x (1 - x))⁻¹

theorem G_pos (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < G x :=
  inv_pos.mpr (lt_min hx.1 (sub_pos.mpr hx.2))

theorem G_flip (x : ℝ) : G (1 - x) = G x := by simp [G, min_comm]

theorem signed_open (hx : x ∈ Set.Ioo (0 : ℝ) 1) (s : Bool) :
    signed x s ∈ Set.Ioo (0 : ℝ) 1 := by
  cases s
  · exact ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
  · exact hx

theorem G_signed (x : ℝ) (s : Bool) : G (signed x s) = G x := by
  cases s <;> simp [signed, G_flip]

theorem G_bound (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    2 + 32 * (x - 1 / 2) ^ 2 ≤ G x := by
  have h (t : ℝ) (ht : 0 < t) (h : t ≤ 1 / 2) :
      2 + 32 * (t - 1 / 2) ^ 2 ≤ t⁻¹ := by
    rw [← one_div, le_div_iff₀ ht]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1 - 4 * t))]
  unfold G
  rcases le_total x (1 - x) with he|he
  · rw [min_eq_left he]
    exact h _ hx.1 (by linarith)
  rw [min_eq_right he]
  linarith only [h (1 - x) (sub_pos.mpr hx.2) (by linarith)]

/-- Child marginal after a fair literal sign, shared between the two input arrays. -/
@[expose] def flip (p : A → ℝ) (z : A × Bool) := signed (p z.1) z.2

theorem flip_first (μ : CoreLaw.Dist A) (p : A → ℝ) : E (pair μ fair) (flip p) = 1 / 2 := by
  rw [E_pair, ← E_const μ (1 / 2)]
  refine E_congr fun a _ ↦ ?_
  rw [E_fair]
  simp [flip, signed]

theorem flip_second (μ : CoreLaw.Dist A) (p : A → ℝ) :
    E (pair μ fair) (fun z ↦ flip p z ^ 2) = 1 / 2 - E μ (fun a ↦ p a * (1 - p a)) := by
  rw [E_pair, ← E_const μ (1 / 2), ← E_sub]
  refine E_congr fun a _ ↦ ?_
  rw [E_fair]
  simp only [flip, signed, Bool.false_eq_true, ↓reduceIte]
  ring

theorem ref_second {μ : CoreLaw.Dist A} {q : A → ℝ} (hq : ∀ a, q a ∈ Set.Ioo (0 : ℝ) 1)
    (hG : E μ (fun a ↦ G (q a)) ≤ 4) :
    E (pair μ fair) (fun z ↦ flip q z ^ 2) ≤ 1 / 3 := by
  have he : E μ (fun a ↦ 10 - 32 * (q a * (1 - q a))) ≤ 4 := by
    refine le_trans (E_mono fun a _ ↦ ?_) hG
    linarith only [G_bound (hq a)]
  rw [E_sub, E_mul, E_const] at he
  rw [flip_second]
  linarith

end

end

end Papers.arxiv_2611_05981.Ordinary
