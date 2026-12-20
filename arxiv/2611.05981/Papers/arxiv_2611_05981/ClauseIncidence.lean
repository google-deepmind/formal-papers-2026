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

public import Papers.arxiv_2611_05981.Incidence
public import Papers.arxiv_2611_05981.IncidenceParameters
import Papers.arxiv_2611_05981.IncidenceEstimate
import Papers.arxiv_2611_05981.IncidenceScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous sparse incidence at the shattering density

The tilt is the square root of the width. The main negative exponent comes from
its logarithm times the threshold. The step size floor decreases both error terms.
-/

namespace Papers.arxiv_2611_05981

public section

namespace AuxiliaryCore

open Filter

/-- The step size in Section 8, extended by zero for widths below two. -/
@[expose] noncomputable def stepSize (k n : ℕ) : ℕ :=
  if 2 ≤ k then ⌊(n : ℝ) / (2 ^ k * (k : ℝ) ^ 3)⌋₊ else 0

private theorem step_bounds {k n : ℕ} (hk : 2 ≤ k) :
    (stepSize k n : ℝ) ≤ n / (2 ^ k * (k : ℝ) ^ 3) ∧
    (stepSize k n : ℝ) ≤ n / (k : ℝ) ^ 3 ∧ stepSize k n ≤ n := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans_le hk1
  have hD : (stepSize k n : ℝ) ≤ n / (2 ^ k * (k : ℝ) ^ 3) := by
    rw [stepSize, ite_eq_left hk]
    exact Nat.floor_le (by positivity)
  have hsmall : (stepSize k n : ℝ) ≤ n / (k : ℝ) ^ 3 := by
    exact hD.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
  exact ⟨hD, hsmall, Nat.cast_le.mp
    (hsmall.trans (div_le_self (by positivity) (one_le_pow₀ hk1)))⟩

private theorem step_le {n k : ℕ} {N ε : ℝ} (he : 0 < ε) (hk : 2 ≤ k)
    (hscale : 32 * Real.log k ≤ ε * (k : ℝ) ^ 2)
    (hN : (n : ℝ) / (16 * k * Real.log k) ≤ N) : (stepSize k n : ℝ) ≤ ε * N / 2 := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans hk1
  have hl := Real.log_pos hk1
  refine (step_bounds (n := n) hk).2.1.trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN he.le)
    (show (0 : ℝ) ≤ 2 by norm_num))
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem incidence_exponent {n k m : ℕ} {N ε κ : ℝ} (he : 0 < ε) (hc : 0 < κ)
    (hk : 2 ≤ k) (hkn : k ≤ n)
    (hscale : 1 / (k : ℝ) + 3 * Real.log k / k + 3 * Real.log k / Real.sqrt k ≤ ε * κ / 256)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ k / k * (3 * Real.log k) * n)
    (hN : (n : ℝ) / (16 * k * Real.log k) ≤ N) :
    (n : ℝ) / (k : ℝ) ^ 3 + 3 * Real.log k * stepSize k n +
      Real.sqrt k * (m * (k * (stepSize k n : ℝ) / n)) -
      Real.log k / 2 * (ε * κ * N / (4 * k)) ≤ -(ε * κ / 256) * n / (k : ℝ) ^ 2 := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans hk1
  have hn : (0 : ℝ) < n := hk0.trans_le (Nat.cast_le.mpr hkn)
  have hl := Real.log_pos hk1
  obtain ⟨hD, hsmall, _⟩ := step_bounds (n := n) hk
  have hm' : Real.sqrt k * (m * (k * (stepSize k n : ℝ) / n)) ≤
      3 * Real.log k / Real.sqrt k * (n / (k : ℝ) ^ 2) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD hk0.le) hn.le)
      (by positivity)) (by positivity))
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt hk0.le]
  have hN' : ε * κ / 128 * (n / (k : ℝ) ^ 2) ≤
      Real.log k / 2 * (ε * κ * N / (4 * k)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN (by positivity)) (by positivity)) (by positivity))
    exact le_of_eq (by field_simp; norm_num)
  have hD' : 3 * Real.log k * stepSize k n ≤ 3 * Real.log k / k * (n / (k : ℝ) ^ 2) := by
    apply le_trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
    exact le_of_eq (by field_simp)
  have h1 : (n : ℝ) / (k : ℝ) ^ 3 = 1 / (k : ℝ) * (n / (k : ℝ) ^ 2) := by field_simp
  have h := mul_le_mul_of_nonneg_right hscale (show (0 : ℝ) ≤ n / (k : ℝ) ^ 2 by positivity)
  rw [h1, mul_div_assoc (-(ε * κ / 256))]
  linarith only [hD', hm', hN', h]

open scoped Classical in
/-- Lemma 8.8 with `c = εκ/256`. The conclusion holds for all positive ε and κ,
including the specified interval `0 < ε < 6/7`. Once the width is sufficiently
large the bound holds for every admissible number of variables. -/
theorem clause_incidence {ε κ : ℝ} (he : 0 < ε) (hc : 0 < κ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ hkn : k ≤ n,
      (stepSize k n : ℝ) ≤ ε * expectedUnforced k n / 2 ∧
      1 - Real.exp (-(ε * κ / 256) * n / (k : ℝ) ^ 2) ≤
        ∑ d : FormulaDraw n k (prefixCount k n) with
          SparseIncidence (drawFormula d) k (stepSize k n) ε κ (expectedUnforced k n),
          drawMass hkn d := by
  filter_upwards [eventually_ge_atTop 2, eventual_parameters, eventual_scale he hc]
    with k hk hp hs n hkn
  obtain ⟨hm, hN⟩ := hp n hkn
  have hl : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have hpN : 0 ≤ expectedUnforced k n := le_trans (by positivity) hN
  refine ⟨step_le he hk hs.2 hN, ?_⟩
  have hbad := (sparseIncidence_exp (m := prefixCount k n) hk hkn
    (step_bounds (n := n) hk).2.2 hpN he hc).trans
      (Real.exp_le_exp.mpr (incidence_exponent he hc hk hkn hs.1 hm hN))
  have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun d : FormulaDraw n k (prefixCount k n) ↦
      SparseIncidence (drawFormula d) k (stepSize k n) ε κ (expectedUnforced k n))
    (drawMass hkn)
  rw [sum_drawMass] at hsum
  linarith only [hbad, hsum]

end AuxiliaryCore

end

end Papers.arxiv_2611_05981
