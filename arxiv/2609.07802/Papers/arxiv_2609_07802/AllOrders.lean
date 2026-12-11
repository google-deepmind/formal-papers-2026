/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Defs
public import Papers.arxiv_2609_07802.FormalSolution
public import Papers.arxiv_2609_07802.DeltaFormal
import Papers.arxiv_2609_07802.SecondOrder
import Papers.arxiv_2609_07802.Recurrence
import Papers.arxiv_2609_07802.Stability
import Papers.arxiv_2609_07802.Common

/-!
# Complete asymptotic expansions (Theorem 4)

We take the formal solution `Φ_K` of (1.14) with `Q_0 = 8/(3π)` and
`Q_1 = (γ + 6 log 2 − 17/6)/(16π)` (the two free constants of the triangular system;
`P_0 = 0`, `P_1 = 1/(16π)`). The second-order asymptotics `alpha_second_order` show that
`e_d = Y_d − Φ_K(d)` satisfies `√d e_d → 0`, so the stability lemma applied to the exact
solution `Y` gives `α_ℂ(d) = Σ_{j≤K} (P_j log d + Q_j) d^{−2j} + O(d^{−2K})`. This yields
(1.15) for every `M`, and
then (1.16) by `delta_expansion_of_alpha`.

This replaces the transfer-theorem argument of Section 3 (singularity analysis of the generating
function) by an elementary argument on the recurrence. The parity statement of Step 2 is built
into the ansatz: only even powers `d^{3/2−2j}` occur in `Φ_K`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Filter Topology Asymptotics

/-- `Q_0 = 8/(3π)`. -/
def q0A : ℝ := 8 / (3 * π)

/-- `Q_1 = (γ + 6 log 2 − 17/6)/(16π)`. -/
def q1A : ℝ := (eulerMascheroniConstant + 6 * Real.log 2 - 17 / 6) / (16 * π)

/-- The coefficients `P_j` of (1.15). -/
def PA (j : ℕ) : ℝ := solP q0A q1A j

/-- The coefficients `Q_j` of (1.15). -/
def QA (j : ℕ) : ℝ := solQ q0A q1A j

theorem PA_zero : PA 0 = 0 := solP_zero _ _

theorem QA_zero : QA 0 = 8 / (3 * π) := solQ_zero _ _

theorem QA_one : QA 1 = (eulerMascheroniConstant + 6 * Real.log 2 - 17 / 6) / (16 * π) :=
  solQ_one _ _

theorem PA_one : PA 1 = 1 / (16 * π) := by
  rw [PA, solP_one, q0A]
  have := Real.pi_pos
  field_simp
  ring

theorem formalEq_PA (m : ℕ) : FormalEq PA QA m := formalEq_sol q0A q1A m

/-- `d²(α_ℂ(d) − Q_0) − (P_1 log d + Q_1) → 0`, a restatement of `alpha_second_order`. -/
theorem tendsto_second_rem :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * (alphaC d - 8 / (3 * π)) -
      (PA 1 * Real.log d + QA 1)) atTop (𝓝 0) := by
  have h := (alpha_second_order_aux.sub_const
    (eulerMascheroniConstant + 6 * Real.log 2 - 17 / 6)).div_const (16 * π)
  rw [sub_self, zero_div] at h
  refine h.congr fun d ↦ ?_
  rw [PA_one, QA_one]
  have := Real.pi_pos
  field_simp
  ring

/-- Equation (1.4), limit part: `α_ℂ(d) → 8/(3π)`. -/
theorem tendsto_alphaC : Tendsto alphaC atTop (𝓝 (8 / (3 * π))) := by
  have h := (((tendsto_second_rem.mul tendsto_inv_sq).add ((tendsto_log_div_sq.const_mul (PA 1)).add
    (tendsto_inv_sq.const_mul (QA 1))))).add_const (8 / (3 * π))
  simp only [mul_zero, add_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp
  ring

theorem Y_eq_mul (d : ℕ) : Y d = (d : ℝ) * Real.sqrt d * alphaC d := by
  rw [Y_def, rpow_three_halves (Nat.cast_nonneg d)]

/-- Each tail term `d^{−2(i+1)} (P_{2+i} log d + Q_{2+i})` of the expansion tends to `0`. -/
private theorem tendsto_tail_term (i : ℕ) :
    Tendsto (fun d : ℕ ↦ (((d : ℝ) ^ 2)⁻¹) ^ (i + 1) *
      (PA (2 + i) * Real.log d + QA (2 + i))) atTop (𝓝 0) := by
  have h := (tendsto_inv_sq.pow i).mul ((tendsto_log_div_sq.const_mul (PA (2 + i))).add
    (tendsto_inv_sq.const_mul (QA (2 + i))))
  rw [mul_zero, mul_zero, add_zero, mul_zero] at h
  refine h.congr fun d ↦ ?_
  simp only [div_eq_mul_inv]
  ring

/-- The error `e_d = Y_d − Φ_K(d)` satisfies `√d e_d → 0`. -/
private theorem tendsto_sqrt_mul_err {K : ℕ} (hK : 2 ≤ K) :
    Tendsto (fun d : ℕ ↦ Real.sqrt d * (Y d - PhiK PA QA K d)) atTop (𝓝 0) := by
  set F : ℕ → ℕ → ℝ := fun i d ↦ (((d : ℝ) ^ 2)⁻¹) ^ (i + 1) *
    (PA (2 + i) * Real.log d + QA (2 + i)) with hF
  have hsum := tendsto_finsetSum (range (K - 1)) fun i _ ↦ tendsto_tail_term i
  rw [sum_const_zero] at hsum
  have h := tendsto_second_rem.sub hsum
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Y_eq_mul, PhiK_eq hd', rpow_three_halves hd'.le,
    show K + 1 = 2 + (K - 1) by omega, sum_range_add, sum_range_succ, sum_range_one,
    PA_zero, QA_zero]
  have hSig : ∑ i ∈ range (K - 1), (((d : ℝ) ^ 2)⁻¹) ^ (2 + i) *
      (PA (2 + i) * Real.log d + QA (2 + i)) =
      ((d : ℝ) ^ 2)⁻¹ * ∑ i ∈ range (K - 1), F i d := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hF]
    ring
  rw [hSig]
  generalize ∑ i ∈ range (K - 1), F i d = S
  have h2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  generalize Real.log d = L
  generalize Real.sqrt d = a at h2 ⊢
  rw [← h2]
  have ha : a ≠ 0 := by
    rintro rfl
    rw [← h2] at hd'
    norm_num at hd'
  field_simp
  ring

/-- Eventually `α_ℂ(d) ∈ [4/(3π), 16/(3π)]`, since `α_ℂ(d) → 8/(3π)`. -/
private theorem eventually_alphaC_mem_Icc :
    ∀ᶠ d : ℕ in atTop, alphaC d ∈ Set.Icc (4 / (3 * π)) (16 / (3 * π)) := by
  have hpi := Real.pi_pos
  exact tendsto_alphaC.eventually (Icc_mem_nhds (by
    rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num) (by
    rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num))

/-- Converting the stability bound `|d √d A| ≤ C √d / d^{2K−1}` into `|A| ≤ C / d^{2K}`. -/
private theorem abs_le_of_abs_mul_le {K : ℕ} (hK : 1 ≤ K) {d A C : ℝ} (hd : 0 < d)
    (h : |d * Real.sqrt d * A| ≤ C * Real.sqrt d / d ^ (2 * K - 1)) : |A| ≤ C / d ^ (2 * K) := by
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  rw [abs_mul, abs_of_pos (by positivity), le_div_iff₀ (by positivity)] at h
  have hpow : d ^ (2 * K) = d * d ^ (2 * K - 1) := by
    rw [← pow_succ', show 2 * K - 1 + 1 = 2 * K by omega]
  rw [le_div_iff₀ (by positivity), hpow]
  refine le_of_mul_le_mul_right ?_ hs0
  calc _ = d * Real.sqrt d * |A| * d ^ (2 * K - 1) := by ring
    _ ≤ C * Real.sqrt d := h

/-- **The `α`-expansion with remainder `O(d^{−2K})`.** -/
theorem alpha_formal_err {K : ℕ} (hK : 2 ≤ K) : ∃ C : ℝ, ∀ᶠ d : ℕ in atTop,
    |alphaC d - ∑ j ∈ range (K + 1), (((d : ℝ) ^ 2)⁻¹) ^ j * (PA j * Real.log d + QA j)| ≤
      C / (d : ℝ) ^ (2 * K) := by
  obtain ⟨G, hG⟩ := residual_bound PA QA K fun m _ ↦ formalEq_PA m
  have hpi := Real.pi_pos
  obtain ⟨d2, hd2⟩ := eventually_atTop.mp eventually_alphaC_mem_Icc
  set d0 := max d2 2 with hd0
  set e : ℕ → ℝ := fun d ↦ Y d - PhiK PA QA K d with he
  set g : ℕ → ℝ := fun d ↦ -(PhiK PA QA K ((d : ℝ) + 1) -
    (2 + 3 / (4 * (d : ℝ) ^ 2)) * PhiK PA QA K d + PhiK PA QA K ((d : ℝ) - 1)) with hg
  have hrec := Y_recurrence
  obtain ⟨C, hC⟩ := stability_bound (Y := Y) (e := e) (g := g) (a1 := 4 / (3 * π))
    (a2 := 16 / (3 * π)) (G := G) (d0 := d0) (σ := 2 * K + 1) (by omega) (by positivity)
    (by omega)
    (fun d hd ↦ by
      rw [Y_eq_mul]
      exact (le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (hd2 d (le_of_max_le_left hd)).left (by positivity)))
    (fun d hd ↦ by
      rw [Y_eq_mul]
      exact (mul_le_mul_of_nonneg_left (hd2 d (le_of_max_le_left hd)).right
        (by positivity)).trans_eq (by ring))
    (fun d hd ↦ hrec d (by omega))
    (fun d hd ↦ by
      have h1 : 1 ≤ d := by omega
      simp only [he, hg]
      rw [hrec d h1, show ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; ring,
        show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub h1, Nat.cast_one]]
      ring)
    (fun d hd ↦ by
      simp only [hg]
      rw [abs_neg]
      exact hG d (by exact_mod_cast (le_of_max_le_right hd)))
    (tendsto_sqrt_mul_err hK)
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with d hd hd1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have hee : e d = (d : ℝ) * Real.sqrt d * (alphaC d - ∑ j ∈ range (K + 1),
      (((d : ℝ) ^ 2)⁻¹) ^ j * (PA j * Real.log d + QA j)) := by
    simp only [he]
    rw [Y_eq_mul, PhiK_eq hd', rpow_three_halves hd'.le]
    ring
  rw [hee, show 2 * K + 1 - 2 = 2 * K - 1 by omega] at hd
  exact abs_le_of_abs_mul_le (by omega) hd' hd


theorem sum_range_three_split (f : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ range (M + 2 + 1), f j = f 0 + ∑ j ∈ Icc 1 M, f j + f (M + 1) + f (M + 2) := by
  rw [sum_range_succ, sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega),
    ← Finset.Ico_add_one_right_eq_Icc]

theorem div_pow_le_mul {a x ℓ : ℝ} {n m : ℕ} (ha : 0 ≤ a) (hx : 1 ≤ x) (hℓ : 1 ≤ ℓ)
    (hnm : n ≤ m) : a / x ^ m ≤ a * (ℓ / x ^ n) := by
  have h1 : 0 < x ^ n := by positivity
  calc a / x ^ m ≤ a / x ^ n := div_le_div_of_nonneg_left ha h1 (pow_le_pow_right₀ hx hnm)
    _ = a * (1 / x ^ n) := by ring
    _ ≤ a * (ℓ / x ^ n) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hℓ h1.le) ha

theorem one_le_log_nat {d : ℕ} (hd : 3 ≤ d) : 1 ≤ Real.log d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])

/-- A term of order `j ≥ M + 1` is bounded by `(|P_j| + |Q_j|) log d / d^{2M+2}`. -/
private theorem abs_term_le {d : ℕ} (hd3 : 3 ≤ d) {M j : ℕ} (hj : M + 1 ≤ j) :
    |(PA j * Real.log d + QA j) / (d : ℝ) ^ (2 * j)| ≤
      (|PA j| + |QA j|) * (Real.log d / (d : ℝ) ^ (2 * M + 2)) := by
  have hℓ := one_le_log_nat hd3
  have hx : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hb : |PA j * Real.log d + QA j| ≤ (|PA j| + |QA j|) * Real.log d := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log d)]
    nlinarith [mul_le_mul_of_nonneg_left hℓ (abs_nonneg (QA j))]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ (2 * j)), mul_div_assoc']
  calc |PA j * Real.log d + QA j| / (d : ℝ) ^ (2 * j) ≤
        (|PA j| + |QA j|) * Real.log d / (d : ℝ) ^ (2 * j) :=
        div_le_div_of_nonneg_right hb (by positivity)
    _ ≤ (|PA j| + |QA j|) * Real.log d / (d : ℝ) ^ (2 * M + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hx (by omega))

/-- **(1.15) for every `M`.** -/
theorem alpha_expansion_all (M : ℕ) :
    (fun d : ℕ ↦ alphaC d - 8 / (3 * π) -
        ∑ j ∈ Icc 1 M, (PA j * Real.log d + QA j) / (d : ℝ) ^ (2 * j)) =O[atTop]
      fun d : ℕ ↦ Real.log d / (d : ℝ) ^ (2 * M + 2) := by
  obtain ⟨C, hC⟩ := alpha_formal_err (K := M + 2) (by omega)
  refine IsBigO.of_bound (|C| + (|PA (M + 1)| + |QA (M + 1)|) + (|PA (M + 2)| + |QA (M + 2)|)) ?_
  filter_upwards [hC, eventually_ge_atTop 3] with d hd hd3
  have hℓ := one_le_log_nat hd3
  have hx : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hterm : ∀ j : ℕ, (((d : ℝ) ^ 2)⁻¹) ^ j * (PA j * Real.log d + QA j) =
      (PA j * Real.log d + QA j) / (d : ℝ) ^ (2 * j) := fun j ↦ by
    rw [inv_pow, ← pow_mul]; ring
  rw [sum_range_three_split, hterm 0, hterm (M + 1), hterm (M + 2), PA_zero, QA_zero] at hd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by positivity) :
    (0 : ℝ) ≤ Real.log d / (d : ℝ) ^ (2 * M + 2))]
  set u := Real.log d / (d : ℝ) ^ (2 * M + 2) with hu
  have hE : alphaC d - 8 / (3 * π) - ∑ j ∈ Icc 1 M, (PA j * Real.log d + QA j) / (d : ℝ) ^ (2 * j) =
      (alphaC d - ((0 * Real.log d + 8 / (3 * π)) / (d : ℝ) ^ (2 * 0) +
        ∑ j ∈ Icc 1 M, (((d : ℝ) ^ 2)⁻¹) ^ j * (PA j * Real.log d + QA j) +
        (PA (M + 1) * Real.log d + QA (M + 1)) / (d : ℝ) ^ (2 * (M + 1)) +
        (PA (M + 2) * Real.log d + QA (M + 2)) / (d : ℝ) ^ (2 * (M + 2)))) +
      (PA (M + 1) * Real.log d + QA (M + 1)) / (d : ℝ) ^ (2 * (M + 1)) +
      (PA (M + 2) * Real.log d + QA (M + 2)) / (d : ℝ) ^ (2 * (M + 2)) := by
    rw [sum_congr rfl fun j _ ↦ hterm j]
    simp only [zero_mul, zero_add, mul_zero, pow_zero, div_one]
    ring
  rw [hE]
  have h1 : |C| / (d : ℝ) ^ (2 * (M + 2)) ≤ |C| * u :=
    div_pow_le_mul (abs_nonneg C) hx hℓ (by omega)
  have h0 : C / (d : ℝ) ^ (2 * (M + 2)) ≤ |C| / (d : ℝ) ^ (2 * (M + 2)) :=
    div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
  have hT1 := abs_term_le hd3 (M := M) (j := M + 1) le_rfl
  have hT2 := abs_term_le hd3 (M := M) (j := M + 2) (by omega)
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hd hT1)) hT2)
  calc _ ≤ _ := hsum
    _ ≤ (|C| + (|PA (M + 1)| + |QA (M + 1)|) + (|PA (M + 2)| + |QA (M + 2)|)) * u := by
        simp only [zero_mul, zero_add, mul_zero, pow_zero, div_one] at hsum ⊢
        nlinarith [h0, h1]

/-- **(1.16) for every `M`.** -/
theorem delta_expansion_all (M : ℕ) :
    (fun d : ℕ ↦ alphaC d - alphaC (d + 1) -
        ∑ i ∈ range (M + 1), (deltaC PA i * Real.log d + deltaD PA QA i) / (d : ℝ) ^ (i + 3))
      =O[atTop] fun d : ℕ ↦ Real.log d / (d : ℝ) ^ (M + 4) := by
  obtain ⟨C, hC⟩ := alpha_formal_err (K := M + 2) (by omega)
  obtain ⟨d1, hd1⟩ := eventually_atTop.mp hC
  exact delta_expansion_of_alpha PA QA PA_zero le_rfl alphaC C d1 hd1

theorem deltaC_PA_zero : deltaC PA 0 = 1 / (8 * π) := by
  simp only [deltaC_def, zero_add, Order.lt_two_iff, zero_le, mul_le_iff_le_one_right, eL_def,
    one_div, neg_mul, fallF_def, sum_range_succ, range_one, sum_singleton, ↓reduceIte, mul_zero,
    tsub_zero, Nat.reduceAdd, PA_zero, CharP.cast_eq_zero, neg_zero, zero_sub, zero_mul,
    Std.le_refl, mul_one, tsub_self, Nat.factorial_one, Nat.cast_one, inv_one, PA_one, mul_inv_rev,
    prod_singleton, mul_neg, one_mul, neg_neg, Nat.not_ofNat_le_one, add_zero]
  ring

theorem deltaD_PA_zero :
    deltaD PA QA 0 = (eulerMascheroniConstant + 6 * Real.log 2 - 10 / 3) / (8 * π) := by
  have h1 : ∀ p : ℝ, fallD p 1 = 1 := fun p ↦ by
    simpa [fallD_zero, fallF_zero] using fallD_succ p 0
  simp only [deltaD_def, sum_range_succ, sum_range_zero, eC_def, PA_zero, QA_one, PA_one, h1]
  norm_num [fallF_def, prod_range_succ]
  have := Real.pi_pos
  field_simp
  ring

end Papers.arxiv_2609_07802
