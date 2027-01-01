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

public import Papers.arxiv_2611_05981.TreeFlowIntensity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# One planted layer and the independent retention bit
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

variable {A : Type} {p : A → ℝ} {v : A → Message} {P : Params} {X : MarkedLaw}
  {S : Finset (Shape P.d)} {θ : ℝ}

theorem jump_scale (P : Params) (X : MarkedLaw) (y : Mark → Mark) (f : Mark → ℝ) :
    (∑' i, (singles P X).intensity i * f (y (point X i))) =
      P.siblings X.law * jumpValue X y f := by
  simp only [jumpValue, singles, Law.intensity, Law.scale, mul_assoc, tsum_mul_left]

theorem Represents.clauses (h : Represents P p v X) (hs : Admissible S) :
    ClauseLaw P (intensity P S p) (contribution S v) X := by
  have hi := intensity_sum P S h.prob
  refine ⟨intensity_nonneg P S h.nonneg, hi.summable, h.measured, ?_, ?_, ?_⟩
  · simpa only [mul_one] using (h.tilted hs Probe.one).summable
  · have hc : 3 ≤ (S.card : ℝ) := by exact_mod_cast hs.three P.degree
    rw [hi.tsum_eq, singles, Law.scale_u]
    linarith only [mul_le_mul_of_nonneg_right hc P.pos.le, h.measured.valid.single_free]
  · intro f hf
    rw [hi.tsum_eq, jump_scale, jump_scale]
    exact (h.tilted hs hf).tsum_eq

theorem Represents.step (h : Represents P p v X) (hs : Admissible S) :
    Represents P (weight (intensity P S p)) (combine P.T (contribution S v)) (X.parent P) :=
  (h.clauses hs).parent

/-- Retain the child when the bit is true and reveal its subtree otherwise. -/
@[expose] def keep (v : A → Message) (x : Bool × A) : Message :=
  if x.1 then v x.2 else none

/-- Probability of an individual retention bit. -/
@[expose] def bit (θ : ℝ) (b : Bool) := if b then θ else 1 - θ

theorem bit_sum (θ : ℝ) : HasSum (bit θ) 1 := by
  convert hasSum_fintype (bit θ) using 1
  simp [bit]

theorem bit_nonneg (ht : θ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : 0 ≤ bit θ b := by
  cases b
  · exact sub_nonneg.mpr ht.2
  · exact ht.1

/-- The bit and its child experiment are independent. -/
@[expose] def retained (θ : ℝ) (p : A → ℝ) (x : Bool × A) := bit θ x.1 * p x.2

theorem Represents.retain (h : Represents P p v X) (ht : θ ∈ Set.Icc (0 : ℝ) 1) :
    Represents P (retained θ p) (keep v) (X.scale θ) := by
  have hi : HasSum (retained θ p) 1 := by
    have hb := bit_sum θ
    have he := hb.mul h.prob (summable_mul_of_summable_norm hb.summable.norm
      h.prob.summable.norm)
    rw [one_mul] at he
    exact he
  have hn (x : Bool × A) : 0 ≤ retained θ p x := mul_nonneg (bit_nonneg ht _) (h.nonneg _)
  refine ⟨hn, hi, h.measured.scale ht, ?_, ?_⟩
  · rintro ⟨(_ | _), i⟩ z hz
    · contradiction
    · exact h.window i z hz
  · intro f hf
    rw [((probe_eval hf).weighted_sum hn hi.summable (keep v)).tsum_prod, tsum_fintype,
      Fintype.sum_bool]
    simp only [retained, keep, bit, ite_true, Bool.false_eq_true, ite_false,
      show eval f none = 0 from rfl, mul_zero,
      tsum_zero, add_zero, mul_assoc, tsum_mul_left]
    rw [h.free f hf]
    simp only [freeValue, MarkedLaw.scale, Law.scale, mul_assoc, tsum_mul_left]
    ring

end

end

end Papers.arxiv_2611_05981.TreeFlow
