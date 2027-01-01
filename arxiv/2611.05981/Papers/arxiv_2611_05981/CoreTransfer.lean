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

public import Papers.arxiv_2611_05981.CorePlanted
public import Papers.arxiv_2611_05981.ObstructionTransfer

/-!
# Transferring the two bad core events to uniform random solutions
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open PoissonSupport Augmentation Neighborhood SoftField ProbabilityTheory
open scoped NNReal

variable {n d k m : ℕ} {x : Assignment n}

open Filter Obstruction

theorem fixed_le_poisson {C : Type} [Fintype C] {w : C → ℝ}
    (hw : ∀ c, 0 ≤ w c) (ht : ∑ c, w c = 1) (hm : 1 ≤ m) (P : Multiset C → Prop) :
    fixedMass w (hit P) m ≤ 3 * sqrt m * poissonMass w (hit P) m := by
  have hh (b) : hit P b ∈ Set.Icc (0 : ℝ) 1 := by unfold hit; split <;> simp
  have hu := (poissonMass_summable hw ht hh m).le_tsum m
    fun j _ ↦ mul_nonneg (by positivity) (fixedMass_mem hw ht hh j).1
  have hv := (mul_le_mul_of_nonneg_right (poisson_at_mean hm)
    (fixedMass_mem hw ht hh m).1).trans hu
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at hv
  exact hv

/-- The excluded solutions of an indexed formula. -/
@[expose] def deficient (a : FormulaDraw n k m) (x : Assignment n) := Bad x (bag a)

theorem deficient_bound (h : d + 1 ≤ n) (hm : 1 ≤ m)
    (ht : (law h (plantRate n (d + 1) m)).real {ω | ¬Sound (d + 1) (profiles ω)} ≤
      3 * slack n (d + 1)) :
    cutMass h (deficient (m := m)) ≤
      3 * sqrt m * (3 * slack n (d + 1)) * cutoffFactor n (d + 1) m := by
  classical
  refine cutMass_transfer (by omega) h _ ?_
  intro x
  have hf := fixed_le_poisson (plantWeight_nonneg (by omega) h x)
    (sum_plantWeight (by omega) h x) hm (Bad x)
  rw [plant_fixed, poisson_planted] at hf
  exact hf.trans (mul_le_mul_of_nonneg_left ht (by positivity))

theorem uniform_failure :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (m : ℕ),
      1 ≤ m → Supercritical k (plantRate n k m) →
      cutMass h (deficient (m := m)) ≤ 3 * sqrt m * (3 * slack n k) * cutoffFactor n k m := by
  filter_upwards [core_failure, eventually_ge_atTop 1] with k ht hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  filter_upwards [ht] with n hn
  intro h m hm ha
  exact deficient_bound h hm (hn h _ ha)

end

end

end Papers.arxiv_2611_05981.CoreLaw
