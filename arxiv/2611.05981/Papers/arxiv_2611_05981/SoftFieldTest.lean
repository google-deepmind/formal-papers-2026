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

public import Papers.arxiv_2611_05981.SoftFieldPhase
import Mathlib.Tactic.Linarith

/-!
# Supporting lines for concave tests in half-log-odds coordinates
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- The function represented in likelihood coordinates by
`(r exp z, r exp (-z)) ↦ r f(z)` has a nonnegative linear upper
support at each positive pair. Bounded tests suffice for the mass,
potential and drift comparisons. -/
structure Test (f : ℝ → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ f z
  bound : ∃ C, ∀ z, f z ≤ C
  support : ∀ t, ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ f t = c * exp t + d * exp (-t) ∧
    ∀ z, f z ≤ c * exp z + d * exp (-z)

variable {f g : ℝ → ℝ}

theorem Test.one : Test (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ zero_le_one, ⟨1, fun _ ↦ le_rfl⟩, fun t ↦
    ⟨exp (-t) / 2, exp t / 2, by positivity, by positivity, ?_, ?_⟩⟩
  · rw [exp_neg]
    field_simp
    ring
  · intro z
    have hl := add_one_le_exp (z + -t)
    have hr := add_one_le_exp (t + -z)
    rw [exp_add] at hl hr
    linarith only [hl, hr]

theorem Test.add (hf : Test f) (hg : Test g) : Test (fun z ↦ f z + g z) := by
  obtain ⟨C, hc⟩ := hf.bound
  obtain ⟨D, hd⟩ := hg.bound
  refine ⟨fun z ↦ add_nonneg (hf.nonneg z) (hg.nonneg z),
    ⟨C + D, fun z ↦ add_le_add (hc z) (hd z)⟩, ?_⟩
  intro t
  obtain ⟨a, b, ha, hb, he, hl⟩ := hf.support t
  obtain ⟨c, d, hec, hed, he', hl'⟩ := hg.support t
  refine ⟨a + c, b + d, add_nonneg ha hec, add_nonneg hb hed, ?_, ?_⟩
  · rw [he, he']
    ring
  · intro z
    linarith only [hl z, hl' z]

theorem Test.scale (hf : Test f) {c : ℝ} (hc : 0 ≤ c) :
    Test (fun z ↦ c * f z) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨fun z ↦ mul_nonneg hc (hf.nonneg z),
    ⟨c * C, fun z ↦ mul_le_mul_of_nonneg_left (hC z) hc⟩, ?_⟩
  intro t
  obtain ⟨a, b, ha, hb, he, hl⟩ := hf.support t
  refine ⟨c * a, c * b, mul_nonneg hc ha, mul_nonneg hc hb, ?_, ?_⟩
  · rw [he, mul_add, mul_assoc, mul_assoc]
  · intro z
    simpa only [mul_add, mul_assoc] using mul_le_mul_of_nonneg_left (hl z) hc

theorem Test.reflect (hf : Test f) : Test (fun z ↦ f (-z)) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨fun z ↦ hf.nonneg _, ⟨C, fun _ ↦ hC _⟩, ?_⟩
  intro t
  obtain ⟨a, b, ha, hb, he, hl⟩ := hf.support (-t)
  refine ⟨b, a, hb, ha, ?_, ?_⟩
  · rw [he, neg_neg, add_comm]
  · intro z
    simpa only [neg_neg, add_comm] using hl (-z)

theorem Test.translate (hf : Test f) (t : ℝ) : Test (fun z ↦ f (t + z)) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨fun _ ↦ hf.nonneg _, ⟨C, fun _ ↦ hC _⟩, ?_⟩
  intro z
  obtain ⟨a, b, ha, hb, he, hl⟩ := hf.support (t + z)
  refine ⟨a * exp t, b * exp (-t), by positivity, by positivity, ?_, ?_⟩
  · simp only [he, neg_add, exp_add, mul_assoc]
  · intro r
    simpa only [neg_add, exp_add, mul_assoc] using hl (t + r)

end

end

end Papers.arxiv_2611_05981.SoftField
