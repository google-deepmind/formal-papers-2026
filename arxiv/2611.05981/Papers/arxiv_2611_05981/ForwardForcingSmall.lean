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

public import Papers.arxiv_2611_05981.ForwardForcingPoisson
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability of a small selected forward tree in Lemma 3.3

Apply Markov's inequality directly to the selected size on successful
outcomes, then substitute the quantitative bounds on both recurrences.
The sample here is the forward branching process, before transfer to a
finite random formula.
-/

namespace Papers.arxiv_2611_05981.ForwardForcing

public section

noncomputable section

open Filter Real ForcingDrift

open ProbabilityTheory
open scoped NNReal

/-- The offspring mass used above is the Poisson law. -/
theorem countMass_eq (μ : ℝ≥0) (j : ℕ) :
    countMass μ j = (poissonMeasure μ).real {j} :=
  (poissonMeasure_real_singleton μ j).symm

/-- A tree has been selected and respects the variable count cutoff. -/
@[expose] def small (L : ℝ) (s : Option ℕ) : Prop := ∃ j : ℕ, s = some j ∧ j ≤ L

open scoped Classical in
/-- Mass of successful outcomes with at most `L` selected variables. -/
@[expose] def smallMass (T : Trial) (L : ℝ) :=
  ∑' x, if small L (T.select x) then T.mass x else 0

/-- The mass lost at the cutoff is bounded by the first moment divided
by the cutoff. -/
theorem Moments.markov {T : Trial} {p W L : ℝ} (h : Moments T p W) (hL : 0 < L) :
    p * (1 - W / L) ≤ smallMass T L := by
  classical
  let s := fun x ↦ if small L (T.select x) then T.mass x else 0
  have hs : Summable s := by
    refine h.total.summable.of_nonneg_of_le ?_ ?_
    · intro x
      unfold s
      split
      exacts [h.nonneg _, le_rfl]
    · intro x
      unfold s
      split
      exacts [le_rfl, h.nonneg _]
  rw [show p * (1 - W / L) = p - p * W / L by ring]
  refine hasSum_le ?_ (h.success.sub (h.size.div_const L)) hs.hasSum
  intro x
  have hx := h.nonneg x
  unfold s
  cases T.select x with
  | none => simp [small, hit, cost]
  | some j =>
    simp only [hit, cost, mul_one]
    split
    · exact sub_le_self _ (by positivity)
    · next h' =>
      have hj : L ≤ j := le_of_not_ge (fun hle ↦ h' ⟨j, rfl, hle⟩)
      exact sub_nonpos.mpr ((le_div_iff₀ hL).mpr (mul_le_mul_of_nonneg_left hj hx))

/-- Lower bound valid at each fixed depth before optimizing the depth. -/
theorem tree_bound (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (t : ℕ) {L : ℝ} (hL : 0 < L) :
    prob k μ t * (1 - weight k μ t / L) ≤ smallMass (tree k μ t) L :=
  (tree_moments k hμ t).markov hL

/-- Forward-tree part of Lemma 3.3 at every allowed forcing intensity. -/
theorem eventual_small_tree :
    ∀ᶠ k : ℕ in atTop, ∀ μ ∈ Set.Icc (0 : ℝ) (mean k),
      ∃ t : ℕ, t ≤ 26 * log k ∧ 15 / 16 ≤ smallMass (tree k μ t) (log k ^ 6) := by
  filter_upwards [eventually_large, eventual_recurrence] with k h hr
  intro μ hμ
  obtain ⟨t, ht, _, _, hm⟩ := hr μ hμ
  exact ⟨t, ht, hm.trans ((tree_moments k hμ.1 t).markov (pow_pos h.lpos 6))⟩

end

end

end Papers.arxiv_2611_05981.ForwardForcing
