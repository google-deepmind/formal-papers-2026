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

public import Papers.arxiv_2611_05981.ShatterBall
public import Papers.arxiv_2611_05981.ClauseIncidence
public import Papers.arxiv_2611_05981.CoreMarkov

/-!
# Widths, clause counts and shattering constants
-/

namespace Papers.arxiv_2611_05981.Shatter

public section

noncomputable section

open Finset Real CoreLaw

variable {n k m j q r l h : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N η α u ξ T ρ : ℝ}

open AuxiliaryCore Filter
open scoped Topology
open ForcingDrift
variable {i s : ℕ}
open Planted
variable {a b δ ζ : ℝ}

/-- Density at the lower endpoint of the shattering window. -/
@[expose] def density (k : ℕ) := (2 : ℝ) ^ k / k * Witness.center k

/-- Relative step size for the sublevel graph. -/
@[expose] def step (k : ℕ) := 1 / (2 ^ k * (k : ℝ) ^ 3)

/-- Exponential decay rate for the largest region. -/
@[expose] def decay (k : ℕ) (η : ℝ) := min 1 (η / 4) / (8 * k * log k)

/-- Component mass upper bound. -/
@[expose] def target (k n : ℕ) (η : ℝ) := exp (-decay k η * n)

theorem step_pos (hk : Large k) : 0 < step k := by
  have hp := hk.kpos
  unfold step
  positivity

theorem step_eq (hk : Large k) (n : ℕ) :
    stepSize k n = ⌊step k * n⌋₊ := by
  rw [stepSize, ite_eq_left hk.hk, step, mul_comm _ (n : ℝ), ← div_eq_mul_one_div]

theorem step_active (hk : Large k) : ∀ᶠ n : ℕ in atTop, 1 ≤ stepSize k n := by
  have ht : Tendsto (fun n : ℕ ↦ step k * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (step_pos hk)
  filter_upwards [ht.eventually_ge_atTop 1] with n hn
  rw [step_eq hk, Nat.one_le_floor_iff]
  exact hn

theorem prefix_eq (hk : Large k) (n : ℕ) :
    prefixCount k n = ⌊density k * n⌋₊ := by
  rw [prefixCount, ite_eq_right (not_lt.mpr hk.hk)]
  rfl

theorem density_ge (hk : Large k) : 1 ≤ density k := by
  have he := clauses_ge k
  have hs : 1 ≤ (2 : ℝ) ^ k / k := (le_div_iff₀ hk.kpos).mpr (by linarith)
  exact one_le_mul_of_one_le_of_one_le hs (by linarith only [hk.hl, (Witness.center_bounds hk).1])

theorem counts (hk : Large k) (hn : k ≤ n) (hl : density k ≤ α) (hu : α ≤ countDensity k)
    (hm : m = ⌊α * n⌋₊) :
    1 ≤ prefixCount k n ∧ prefixCount k n ≤ m ∧ (m : ℝ) / n ≤ countDensity k ∧
      (m : ℝ) ≤ (2 : ℝ) ^ k * n := by
  have hl' := density_ge hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := hk.hk; omega)
  have hp := zero_lt_one.trans_le hn'
  have hα := zero_lt_one.trans_le (hl'.trans hl)
  have he : (m : ℝ) / n ≤ countDensity k := by
    rw [hm, div_le_iff₀ hp]
    exact (Nat.floor_le (mul_pos hα hp).le).trans (mul_le_mul_of_nonneg_right hu hp.le)
  rw [prefix_eq hk]
  refine ⟨Nat.le_floor (by rw [Nat.cast_one]; exact one_le_mul_of_one_le_of_one_le hl' hn'),
    hm.symm ▸ Nat.floor_mono (mul_le_mul_of_nonneg_right hl hp.le), he, ?_⟩
  exact (div_le_iff₀ hp).mp (he.trans ((count_le hk).trans (sub_le_self _ zero_le_one)))

theorem decay_pos (hk : Large k) (hη : 0 < η) : 0 < decay k η :=
  div_pos (lt_min zero_lt_one (by positivity)) (mul_pos (mul_pos (by norm_num) hk.kpos) hk.lpos)

theorem decay_upper (hk : Large k) (η : ℝ) :
    4 * decay k η ≤ 1 / (5 * log k) := by
  have ht : (16 : ℝ) ≤ k := by exact_mod_cast Witness.large_width hk
  have hl := hk.lpos
  have hp := hk.kpos
  rw [decay, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (η / 4)) hl.le
  linarith only [he, hl, mul_le_mul_of_nonneg_right ht hl.le]

theorem decay_energy (hk : Large k) (hn : k ≤ n) (hη : 0 < η) :
    4 * decay k η * n ≤ η * expectedUnforced k n := by
  have he := (parameters_of_width (Witness.large_width hk) hn).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hη.le)
  rw [decay, ← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc]
  have hh := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (η / 4)) (Nat.cast_nonneg n)
  exact div_le_div_of_nonneg_right (by linarith only [hh]) (mul_nonneg (by positivity) hk.lpos.le)

theorem decay_lower (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, 1 / (2 * (k : ℝ) ^ 30) ≤ decay k η := by
  let c := min 1 (η / 4)
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  have ht : Tendsto (fun k : ℕ ↦ c * k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [eventually_large, ht.eventually_ge_atTop 4] with k hk hh
  have hs : 1 ≤ (k : ℝ) := by linarith only [hk.hl, log_le_self hk.kpos.le]
  have hp := hk.kpos
  have hl := hk.lpos
  change _ ≤ c / (8 * k * log k)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := pow_le_pow_right₀ hs (show 3 ≤ 30 by decide)
  linarith only [mul_le_mul_of_nonneg_left he hc.le,
    mul_le_mul_of_nonneg_right hh (sq_nonneg (k : ℝ)),
    mul_le_mul_of_nonneg_left (log_le_self hp.le) hp.le]

theorem sphere_target (hk : Large k) (hn : k ≤ n) (η : ℝ)
    (ha : exp (n / (2 * log k)) ≤ a) :
    (TauCeti.hammingBallVolume 2 n ⌊radius k n⌋₊ : ℝ) ≤ target k n η * a := by
  refine (sphere_cost hk hn).trans (le_trans ?_ (mul_le_mul_of_nonneg_left ha (exp_pos _).le))
  rw [target, ← exp_add, exp_le_exp]
  have he : decay k η ≤ 1 / (3 * log k) := by
    have hh := decay_upper hk η
    have hl := hk.lpos
    rw [le_div_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : 0 < 5 * log k)).mp hh]
  rw [show n / (6 * log k) = n / (2 * log k) - (1 / (3 * log k)) * n by ring]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)]

end

end

end Papers.arxiv_2611_05981.Shatter
