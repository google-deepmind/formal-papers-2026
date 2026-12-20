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

public import Papers.arxiv_2611_05981.ForwardForcingSmall
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bounded tests of an ordered branching trial
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Finset ForwardForcing

/-- Expected payoff of a bounded test of the selected tree size. -/
@[expose] def testMean (T : Trial) (p : Option ℕ → ℝ) :=
  ∑' x, T.mass x * p (T.select x)

variable {p : Option ℕ → ℝ} {T U : Trial} {u w v b : ℝ}

theorem test_sum (h : Moments T u w) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun x ↦ T.mass x * p (T.select x)) (testMean T p) := by
  exact (Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (h.nonneg x) (hp _).1)
    (fun x ↦ mul_le_of_le_one_right (h.nonneg x) (hp _).2) h.total.summable).hasSum

theorem test_range (h : Moments T u w) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) :
    testMean T p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨tsum_nonneg fun x ↦ mul_nonneg (h.nonneg x) (hp _).1,
    hasSum_le (fun x ↦ mul_le_of_le_one_right (h.nonneg x) (hp _).2) (test_sum h hp) h.total⟩

theorem test_trivial (x : Option ℕ) (p : Option ℕ → ℝ) :
    testMean (trivialTrial x) p = p x := by simp [testMean, trivialTrial]

/-- Sequential evaluation of two independent tests. -/
theorem test_pair (ht : Moments T u w) (hu : Moments U v b)
    (f : Option ℕ → Option ℕ → Option ℕ) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) :
    testMean (pair T U f) p = testMean T (fun x ↦ testMean U (fun y ↦ p (f x y))) := by
  have hs : Summable (fun z : T.Sample × U.Sample ↦ T.mass z.1 * U.mass z.2 *
      p (f (T.select z.1) (U.select z.2))) := by
    have ht' := summable_mul_of_summable_norm ht.total.summable.norm hu.total.summable.norm
    exact Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (mul_nonneg
      (ht.nonneg i.1) (hu.nonneg i.2)) (hp _).1) (fun i ↦ mul_le_of_le_one_right
        (mul_nonneg (ht.nonneg i.1) (hu.nonneg i.2)) (hp _).2) ht'
  simp only [testMean, pair]
  rw [hs.tsum_prod]
  simp only [mul_assoc, tsum_mul_left]

theorem test_lower (h : Moments T u w) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hd : 0 ≤ δ) :
    testMean T p - δ ≤ testMean T (fun x ↦ max 0 (p x - δ)) := by
  have hq (a) : max 0 (p a - δ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one ((sub_le_self _ hd).trans (hp a).2)⟩
  have hh := h.total.mul_right δ
  rw [one_mul] at hh
  refine hasSum_le (fun i ↦ ?_) ((test_sum h hp).sub hh) (test_sum h hq)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (h.nonneg i)

end

end

end Papers.arxiv_2611_05981.LocalRepair
