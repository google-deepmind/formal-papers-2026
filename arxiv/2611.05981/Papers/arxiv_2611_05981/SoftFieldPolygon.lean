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

public import Papers.arxiv_2611_05981.SoftFieldConcave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Piecewise-linear posterior tests realizing finitely many supporting lines
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Filter

variable {C a b : ℝ} {ψ f : ℝ → ℝ}

/-- A line in posterior coordinates, with the two endpoint values as coefficients. -/
@[expose] def chord (a b p : ℝ) := a * p + b * (1 - p)

theorem chord_concave (a b : ℝ) : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (chord a b) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ u v _ _ hu
  simp only [smul_eq_mul, chord]
  linarith only [congrArg (fun w ↦ b * w) hu]

theorem chord_cont (a b : ℝ) : Continuous (chord a b) :=
  (continuous_const.mul continuous_id).add (continuous_const.mul
    (continuous_const.sub continuous_id))

theorem chord_score (a b z : ℝ) :
    score (chord a b) z = (a * exp z + b * exp (-z)) / 2 := by
  rw [score, chord, ← Square.q_right, ← Square.q_left]
  ring

theorem score_min (f g : ℝ → ℝ) (z : ℝ) :
    score (fun x ↦ min (f x) (g x)) z = min (score f z) (score g z) :=
  mul_min_of_nonneg _ _ (cosh_pos _).le

theorem Utility.cut (h : Utility ψ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Utility (fun x ↦ min (ψ x) (chord a b x)) where
  cont := h.cont.inf (chord_cont a b).continuousOn
  concave := h.concave.inf (chord_concave a b)
  left := by simp [chord, h.left, min_eq_left hb]
  right := by simp [chord, h.right, min_eq_left ha]

/-- A bounded test with linear decay to zero near each endpoint. -/
@[expose] def tent (C : ℝ) (n : ℕ) (x : ℝ) :=
  min C (min (chord n 0 x) (chord 0 n x))

theorem utility_tent (hC : 0 ≤ C) (n : ℕ) : Utility (tent C n) where
  cont := continuousOn_const.inf
    ((chord_cont _ _).continuousOn.inf (chord_cont _ _).continuousOn)
  concave := (concaveOn_const _ (convex_Icc _ _)).inf
    ((chord_concave _ _).inf (chord_concave _ _))
  left := by simp [tent, chord, min_eq_right hC]
  right := by simp [tent, chord, min_eq_right hC]

theorem tent_enough (hf : Test f) (hC : ∀ z, f z ≤ C) (z : ℝ) :
    ∀ᶠ n : ℕ in atTop, f z ≤ score (tent C n) z := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_ge_atTop (2 * f z / exp z),
    ht.eventually_ge_atTop (2 * f z / exp (-z))] with n hn hp
  unfold tent
  rw [score_min (fun _ ↦ C), score_min, chord_score, chord_score]
  have h := (hf.nonneg z).trans (hC z)
  refine le_min ((hC z).trans (le_mul_of_one_le_left h (one_le_cosh z))) (le_min ?_ ?_)
  · linarith only [(div_le_iff₀ (exp_pos z)).mp hn]
  linarith only [(div_le_iff₀ (exp_pos (-z))).mp hp]

/-- For finitely many fields impose the supporting lines of a bounded test.
Wherever the tent is high enough, these lines give the test exactly. -/
theorem Test.polygon (hf : Test f) (hC : ∀ z, f z ≤ C) (n : ℕ) (s : Finset ℝ) :
    ∃ ψ, Utility ψ ∧ (∀ p, ψ p ≤ C) ∧
      (∀ z, min (score (tent C n) z) (f z) ≤ score ψ z) ∧
      ∀ z ∈ s, score ψ z ≤ f z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_, utility_tent ((hf.nonneg 0).trans (hC 0)) n, fun _ ↦ min_le_left _ _,
      fun _ ↦ min_le_left _ _, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨ψ, hψ, hb, hl, hu⟩ := ih
    obtain ⟨a, b, ha, hd, he, hm⟩ := hf.support x
    have hh (z : ℝ) : score (chord (2 * a) (2 * b)) z = a * exp z + b * exp (-z) := by
      rw [chord_score]
      ring
    refine ⟨_, hψ.cut (by positivity : 0 ≤ 2 * a) (by positivity : 0 ≤ 2 * b),
      fun p ↦ (min_le_left _ _).trans (hb p), ?_, ?_⟩
    · intro z
      rw [score_min, hh]
      exact le_min (hl z) ((min_le_right _ _).trans (hm z))
    intro z hz
    rw [score_min, hh]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (min_le_right _ _).trans he.ge
    exact (min_le_left _ _).trans (hu z hz)

end

end

end Papers.arxiv_2611_05981.SoftField
