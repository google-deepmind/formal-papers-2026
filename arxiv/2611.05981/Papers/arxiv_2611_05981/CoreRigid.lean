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

public import Papers.arxiv_2611_05981.CoreMarkov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A large rigid set common to every allowed step size
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter
open scoped NNReal

variable {k n m : ℕ} {α : ℝ}
variable {d : FormulaDraw n k m} {x y : Assignment n} {R : Finset (Fin n)}

/-- Maximum step size and minimum distance needed to reverse a rigid variable. -/
@[expose] def radius (n k : ℕ) := (n : ℝ) / k ^ 40

/-- Lower bound on the number of rigid variables. -/
@[expose] def minimum (n k : ℕ) := (1 - 2 / (k * log k)) * n

/-- There is a single set of the prescribed size on which all nearby solutions agree. -/
@[expose] def Stable (d : FormulaDraw n k m) (x : Assignment n) :=
  ∃ R : Finset (Fin n), minimum n k ≤ R.card ∧
    ∀ v ∈ R, ∀ y ∈ drawSolutions d, x v ≠ y v → radius n k < hammingDist x y

theorem powers (hk : Large k) :
    2 * k * log k ≤ (k : ℝ) ^ 13 ∧ (k : ℝ) ^ 13 ≤ (k : ℝ) ^ 40 := by
  have hw := wide hk
  have hp : (1 : ℝ) ≤ k := by linarith only [hw]
  refine ⟨le_trans ?_ (pow_le_pow_right₀ hp (by decide : 3 ≤ 13)),
    pow_le_pow_right₀ hp (by decide)⟩
  calc
    _ ≤ (k : ℝ) * k * k := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hw]) hk.kpos.le)
        (log_le_self hk.kpos.le) hk.lpos.le (by positivity)
    _ = _ := by ring

theorem min_of_core (hk : Large k) {u r : ℝ}
    (hu : (1 - 3 / (2 * k * log k)) * n < u) (hr : u < r + n / (k : ℝ) ^ 13) :
    minimum n k ≤ r := by
  have hp := hk.kpos
  have hl := hk.lpos
  have hh := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)
    (show 0 < 2 * k * log k by positivity) (powers hk).1
  have he : (1 - 3 / (2 * k * log k)) * n =
      minimum n k + n / (2 * k * log k) := by
    rw [minimum]
    ring
  linarith only [hu, hr, hh, he]

theorem rigid_set (hk : Large k) (hn : 0 < n) (hx : ¬deficient d x) :
    ∃ R : Finset (Fin n), minimum n k ≤ R.card ∧
      (∀ v ∈ R, ¬Loose (drawFormula d) x (radius n k) v) ∧
      ∀ D : ℕ, (D : ℝ) ≤ radius n k →
        (region (drawFormula d) D 0 x).card ≤ 2 ^ Rᶜ.card := by
  have hp := hk.kpos
  have hs : Sound k (bagRows x (Augmentation.bag d)) := not_not.mp hx
  obtain ⟨hb, hg⟩ := bag_sound hs
  obtain ⟨R, _, hr, hl, hR⟩ := rigid_of_gap hg (by positivity)
  have hh : radius n k ≤ (n : ℝ) / k ^ 13 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (powers hk).2
  refine ⟨R, min_of_core hk hb.many hr, ?_, fun D hd ↦ (hR D (hd.trans hh)).2⟩
  rintro v hv ⟨y, hy, hd, he⟩
  exact hl v hv ⟨y, hy, hd.trans hh, he⟩

theorem stable_of_core (hk : Large k) (hn : 0 < n) (hx : ¬deficient d x) :
    Stable d x := by
  obtain ⟨R, hr, hl, _⟩ := rigid_set hk hn hx
  exact ⟨R, hr, fun v hv y hy he ↦ lt_of_not_ge fun hd ↦
    hl v hv ⟨y, mem_solutions.mp hy, hd, he⟩⟩

end

end

end Papers.arxiv_2611_05981.CoreLaw
