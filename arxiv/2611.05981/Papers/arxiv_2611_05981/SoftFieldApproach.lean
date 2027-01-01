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

public import Papers.arxiv_2611_05981.SoftFieldMonotone
import Mathlib.Tactic.Linarith

/-!
# Approach to the critical potential before the first crossing
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Filter

variable {γ : ℝ}

/-- At the first crossing of γ by the potential, the mass is still at
most one. Use this crossing as an upper bound on the earlier deficits. -/
theorem deficit_before (hγ : γ < gammaStar) (r : ℕ) (hr : H γ r < γ) :
    M γ r - H γ r ≤ 1 - γ := by
  have hx : ∃ s, γ ≤ H γ s := ((supercritical hγ).2.eventually (eventually_ge_atTop γ)).exists
  have hs := Nat.find_spec hx
  have ht : r < Nat.find hx := by
    by_contra! hn
    exact hr.not_ge (hs.trans (H_mono γ hn))
  have hm : M γ (Nat.find hx) ≤ 1 := by
    have hp : Nat.find hx - 1 < Nat.find hx := by omega
    have hu := Nat.find_min hx hp
    have hstep := M_step γ (Nat.find hx - 1)
    rw [show Nat.find hx - 1 + 1 = Nat.find hx by omega] at hstep
    rw [hstep, exp_le_one_iff]
    exact sub_nonpos.mpr (le_of_not_ge hu)
  exact (deficit_mono γ ht.le).trans (sub_le_sub hm hs)

private theorem short_exp (r : ℕ) :
    1 - exp (-(4 / ((r : ℝ) + 4))) ≤ 4 / ((r : ℝ) + 1 + 4) := by
  let x := 4 / ((r : ℝ) + 4)
  have hp : 0 ≤ (r : ℝ) := by positivity
  have hx : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hp])
  have he : (-(x / 2) + 1) ^ 2 ≤ exp (-x) := by
    have hu := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ -(x / 2) + 1)
      (add_one_le_exp _) 2
    rw [sq (exp _), ← exp_add, show -(x / 2) + -(x / 2) = -x by ring] at hu
    exact hu
  refine (sub_le_sub (le_refl 1) he).trans ?_
  unfold x
  field_simp
  linarith

/-- A quantitative lower envelope without assuming an invariant law at
criticality. The bound holds even after the first crossing. -/
theorem approach (hγ : γ < gammaStar) (r : ℕ) :
    γ - H γ r ≤ 4 / ((r : ℝ) + 4) := by
  induction r with
  | zero =>
    rw [H_zero, Nat.cast_zero]
    linarith only [hγ, gammaStar_lt_one]
  | succ r ih =>
    by_cases hr : H γ (r + 1) < γ
    · have ht := deficit_before hγ _ hr
      rw [M_step] at ht
      rw [Nat.cast_succ]
      have he := exp_monotone (show -(4 / ((r : ℝ) + 4)) ≤ H γ r - γ by linarith only [ih])
      linarith only [ht, he, short_exp r]
    · exact (sub_nonpos.mpr (le_of_not_gt hr)).trans (by positivity)

/-- The lower envelope transfers from every larger supercritical parameter. -/
theorem approach_star (hγ : γ < gammaStar) (r : ℕ) :
    gammaStar - H γ r ≤ 4 / ((r : ℝ) + 4) := by
  by_contra! h
  have hu : max γ (4 / ((r : ℝ) + 4) + H γ r) < gammaStar :=
    max_lt hγ (by linarith only [h])
  obtain ⟨b, hb, hb'⟩ := exists_between hu
  obtain ⟨ha, he⟩ := max_lt_iff.mp hb
  have hm : H b r ≤ H γ r := H_antitone r ha.le
  linarith only [hm, he, approach hb' r]

end

end

end Papers.arxiv_2611_05981.SoftField
