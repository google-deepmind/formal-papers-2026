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

public import Papers.arxiv_2611_05981.WitnessStrata
public import Papers.arxiv_2611_05981.CoreGrid

/-!
# The low-energy auxiliary-core census
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}
  {t D p δ a b β ν : ℝ} {h l s : ℕ}

open Filter ForcingDrift
open scoped Topology
variable {η : ℝ}

theorem finite_census (hc : Calibration ε κ T) (hd : Ready k n ε T) (x : Assignment n) :
    chance (intensity (k := k) (prefixCount k n) x)
        (bad x (energyCap k n) ε κ (expectedUnforced k n)) ≤
      (n + 1 : ℝ) ^ 2 * exp (-(1 / 50000) * expectedUnforced k n) +
        2 * exp (-(ε ^ 2 / 8) * expectedUnforced k n) := by
  have hw := hd.window
  refine (chance_union (fun _ ↦ intensity_nonneg ..) univ
    (badAt x (energyCap k n) ε κ (expectedUnforced k n))
    (fun d he ↦ ⟨_, mem_univ _, rfl, he⟩)).trans ?_
  refine (sum_le_sum fun U _ ↦ combined_bound hc hd x U).trans ?_
  rw [sum_add_distrib, ← sum_mul, mass_sum, one_mul]
  exact add_le_add le_rfl (mass_tails (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (prefix_pos hw.large hw.fits).le))
    (mean_eq hw.large.hk hw.fits) hc.tol.le (by linarith only [hc.small]))

theorem census_absorb (hk : Large k) (hη : 0 < η)
    (h₁ : 2 * η ≤ 1 / 50000) (h₂ : 2 * η ≤ ε ^ 2 / 8) :
    ∀ᶠ n : ℕ in atTop,
      (n + 1 : ℝ) ^ 2 * exp (-(1 / 50000) * expectedUnforced k n) +
        2 * exp (-(ε ^ 2 / 8) * expectedUnforced k n) ≤
      exp (-η * expectedUnforced k n) := by
  have hp : 0 < 8 * k * log k := mul_pos (mul_pos (by norm_num) hk.kpos) hk.lpos
  filter_upwards [eventually_ge_atTop k, CoreLaw.absorb 3 (by norm_num) 2
    (div_pos hη hp)] with n hn hc
  rw [neg_zero, zero_mul, exp_zero] at hc
  have hb := (parameters_of_width (large_width hk) hn).2
  have hh := (div_nonneg (Nat.cast_nonneg n) hp.le).trans hb
  have he (a : ℝ) (ha : 2 * η ≤ a) :
      exp (-a * expectedUnforced k n) ≤
        exp (-(η / (8 * k * log k)) * n) * exp (-η * expectedUnforced k n) := by
    rw [← exp_add, exp_le_exp, show -(η / (8 * k * log k)) * n =
      -(η * (n / (8 * k * log k))) by ring]
    linarith only [mul_le_mul_of_nonneg_left hb hη.le, mul_le_mul_of_nonneg_right ha hh]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (he _ h₁) (by positivity))
    (mul_le_mul_of_nonneg_left (he _ h₂) (by norm_num : (0 : ℝ) ≤ 2))) ?_
  rw [← add_mul, ← mul_assoc]
  refine mul_le_of_le_one_left (exp_pos _).le (le_trans ?_ hc)
  exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (exp_pos _).le

/-- Lemma 8.9. The event is the negation of the same no-witness condition
as in deterministic localization. The mean clause count is the rounded prefix length. -/
theorem energy_census :
    ∃ ε κ η : ℝ, 0 < ε ∧ ε < 3 / 28 ∧ 0 < κ ∧ 0 < η ∧
      ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : Assignment n,
        chance (intensity (k := k) (prefixCount k n) x)
            (bad x (energyCap k n) ε κ (expectedUnforced k n)) ≤
          exp (-η * expectedUnforced k n) := by
  obtain ⟨ε, κ, T, hc⟩ := calibration
  let η := min (1 / 100000) (ε ^ 2 / 16)
  have hp : 0 < η := lt_min (by norm_num) (by have := hc.tol; positivity)
  have h₁ : 2 * η ≤ 1 / 50000 := by
    linarith only [show η ≤ 1 / 100000 from min_le_left _ _]
  have h₂ : 2 * η ≤ ε ^ 2 / 8 := by
    linarith only [show η ≤ ε ^ 2 / 16 from min_le_right _ _]
  refine ⟨ε, κ, η, hc.tol, hc.small.trans_lt (by norm_num), hc.source, hp, ?_⟩
  filter_upwards [eventually_large, hc.ready] with k hk hr
  filter_upwards [hr, census_absorb hk hp h₁ h₂] with n hn ha x
  exact (finite_census hc hn x).trans ha

end

end

end Papers.arxiv_2611_05981.Witness
