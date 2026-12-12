module

/-
Formalization of:
  Zejia Chen, Chunyang Wang, Xinyuan Zhang,
  "Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
  (arXiv:2610.40510v2, 2026), https://arxiv.org/abs/2610.40510.
Source sections: Appendix B (`eq:hard-coloring-type-law`, `eq:hard-coloring-type-entropy`,
Step 1 of `lem:coloring-pointwise-rs-free-energy`).
-/

public import Papers.arxiv_2610_40510.HardColoringEdgeType

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Monoid

/-!
# Coloring Bethe Rate, First-Moment Asymptotics, and Profile Entropy

Step 1 of Lemma 4.22 (`lem:coloring-pointwise-rs-free-energy`) in Appendix B of Chen–Wang–Zhang
(arXiv:2610.40510v2):
1. Elementary Stirling bounds (`log_factorial_ge`, `log_factorial_le`).
2. Nonpositivity of the coloring Bethe rate `Φ_0` (`coloringRatePhi_nonpos`) and explicit
   near-uniform proper profile construction (`exists_near_uniform_proper_profile`).
3. First-moment asymptotics (`log_expected_coloringCount_asymptotic`, `eq:hard-coloring-type-law`)
   and color-profile entropy bound (`profile_neg_log_planted_tendsto_zero`,
   `eq:hard-coloring-type-entropy`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

/-! ### 4. Stirling Bounds, Coloring Bethe Rate, and Profile Entropy (Step 1 of Lemma 4.22) -/

section ProfileEntropy

/-- Elementary Stirling lower bound: `k log k - k ≤ log(k!)` for all `k : ℕ`. -/
theorem log_factorial_ge (k : ℕ) : (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) ≤ Real.log (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    cases k with
    | zero => simp
    | succ m =>
      set r : ℝ := ((m + 1 : ℕ) : ℝ)
      have hr : 0 < r := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < r + 1) hr)
      rw [Real.log_div (by linarith) hr.ne', show (r + 1) / r - 1 = 1 / r by
        field_simp [hr.ne']; ring] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hr.le
      rw [mul_one_div_cancel hr.ne'] at hmul
      have hr1 : ((m + 1 + 1 : ℕ) : ℝ) = r + 1 := by dsimp only [r]; push_cast; ring
      rw [hr1]; linarith

/-- Elementary Stirling upper bound: `log(k!) ≤ k log k - k + log(k + 1) + 1` for all `k : ℕ`. -/
theorem log_factorial_le (k : ℕ) :
    Real.log (k ! : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + Real.log ((k : ℝ) + 1) + 1 := by
  have haux : ∀ m : ℕ, Real.log (m ! : ℝ) ≤ ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) - (m : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
      set r : ℝ := (m : ℝ) + 1
      have hr : 0 < r := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hr (by linarith : 0 < r + 1))
      rw [Real.log_div hr.ne' (by linarith), show r / (r + 1) - 1 = -1 / (r + 1) by
        field_simp [(by linarith : r + 1 ≠ 0)]; ring] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ r + 1)
      rw [show (r + 1) * (-1 / (r + 1)) = -1 by field_simp [(by linarith : r + 1 ≠ 0)]] at hmul
      have hr1 : ((m + 1 : ℕ) : ℝ) = r := by push_cast; ring
      rw [hr1]; linarith
  refine (haux k).trans ?_
  cases k with
  | zero => simp
  | succ m =>
    set r : ℝ := ((m + 1 : ℕ) : ℝ)
    have hr : 0 < r := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < r + 1) hr)
    rw [Real.log_div (by linarith) hr.ne', show (r + 1) / r - 1 = 1 / r by
      field_simp [hr.ne']; ring] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hr.le
    rw [mul_one_div_cancel hr.ne'] at hmul; linarith

private lemma log_doubleFactorial_bounds {S : ℕ} (hS : Even S) (hSpos : 1 ≤ S) :
    |Real.log (((S - 1)‼ : ℕ) : ℝ) - ((S : ℝ) / 2 * Real.log (S : ℝ) - (S : ℝ) / 2)| ≤
      Real.log ((S : ℝ) + 1) + 2 := by
  obtain ⟨M, rfl⟩ := hS
  have hM : 1 ≤ M := by omega
  have hfac : (M + M - 1)‼ * (2 ^ M * M !) = (M + M)! := by
    have h1 : (M + M)! = (2 * M)‼ * (M + M - 1)‼ := by
      have := Nat.factorial_eq_mul_doubleFactorial (M + M - 1)
      rw [show M + M - 1 + 1 = M + M by omega] at this
      rw [show M + M = 2 * M by omega] at this ⊢; exact this
    rw [h1, Nat.doubleFactorial_two_mul, mul_comm]
  have hlog_eq : Real.log (((M + M - 1)‼ : ℕ) : ℝ) =
      Real.log (((M + M)! : ℕ) : ℝ) - (M : ℝ) * Real.log 2 - Real.log ((M ! : ℕ) : ℝ) := by
    have hC : (((M + M - 1)‼ : ℕ) : ℝ) * ((2 : ℝ) ^ M * ((M ! : ℕ) : ℝ)) =
        (((M + M)! : ℕ) : ℝ) := by exact_mod_cast hfac
    have h1 := congrArg Real.log hC
    rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos _)))
      (mul_ne_zero (pow_ne_zero M (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))),
      Real.log_mul (pow_ne_zero M (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)),
      Real.log_pow] at h1
    linarith
  have hlead : ((M + M : ℕ) : ℝ) * Real.log ((M + M : ℕ) : ℝ) - ((M + M : ℕ) : ℝ) -
      (M : ℝ) * Real.log 2 - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) =
      ((M + M : ℕ) : ℝ) / 2 * Real.log ((M + M : ℕ) : ℝ) - ((M + M : ℕ) : ℝ) / 2 := by
    have h2M : ((M + M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    rw [h2M, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega : M ≠ 0))]; ring
  have hlo1 := log_factorial_ge (M + M); have hhi1 := log_factorial_le (M + M)
  have hlo2 := log_factorial_ge M; have hhi2 := log_factorial_le M
  have hlogM : Real.log ((M : ℝ) + 1) ≤ Real.log (((M + M : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  rw [hlog_eq, abs_le]; constructor <;> linarith

/-- Coloring Bethe rate function `Φ_0(ρ, Q) = (d - 1) ∑ ρ_a log ρ_a - (d/2) ∑ Q_{ab} log Q_{ab}
- φ_{d,q}(0)`. -/
@[expose] noncomputable def coloringRatePhi {d q : ℕ} (ρ : Fin q → ℝ) (Q : Fin q → Fin q → ℝ) : ℝ :=
  ((d : ℝ) - 1) * (∑ a : Fin q, ρ a * Real.log (ρ a)) -
    ((d : ℝ) / 2) * (∑ a : Fin q, ∑ b : Fin q, Q a b * Real.log (Q a b)) - coloringBethePhi d q

/-- Continuity of `coloringRatePhi`. -/
theorem coloringRatePhi_continuous (d q : ℕ) :
    Continuous fun x : (Fin q → ℝ) × (Fin q → Fin q → ℝ) ↦ coloringRatePhi (d := d) x.1 x.2 := by
  have h2 (a b : Fin q) : Continuous fun x : (Fin q → ℝ) × (Fin q → Fin q → ℝ) ↦ x.2 a b :=
    ((continuous_apply b : Continuous fun f : Fin q → ℝ ↦ f b).comp
      (continuous_apply a : Continuous fun g : Fin q → Fin q → ℝ ↦ g a)).comp continuous_snd
  exact ((continuous_const.mul (continuous_finsetSum _ fun a _ ↦
    Real.continuous_mul_log.comp ((continuous_apply a).comp continuous_fst))).sub
    (continuous_const.mul (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      Real.continuous_mul_log.comp (h2 a b)))).sub continuous_const

/-- `coloringRatePhi` vanishes at the uniform profile `(U_q, P_0)`. -/
theorem coloringRatePhi_uniform {d q : ℕ} (hq : 2 ≤ q) :
    coloringRatePhi (d := d) (fun _ : Fin q ↦ 1 / (q : ℝ))
      (fun a b : Fin q ↦ if a = b then 0 else 1 / ((q : ℝ) * ((q : ℝ) - 1))) = 0 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have h1 : ∑ _a : Fin q, (1 / (q : ℝ)) * Real.log (1 / (q : ℝ)) = -Real.log (q : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, Real.log_inv]
    field_simp [hq0.ne']
  have h2 : ∑ a : Fin q, ∑ b : Fin q,
        (if a = b then (0 : ℝ) else 1 / ((q : ℝ) * ((q : ℝ) - 1))) *
          Real.log (if a = b then 0 else 1 / ((q : ℝ) * ((q : ℝ) - 1))) =
      -(Real.log (q : ℝ) + Real.log ((q : ℝ) - 1)) := by
    have hrow (a : Fin q) : ∑ b : Fin q,
          (if a = b then (0 : ℝ) else 1 / ((q : ℝ) * ((q : ℝ) - 1))) *
            Real.log (if a = b then 0 else 1 / ((q : ℝ) * ((q : ℝ) - 1))) =
        ((q : ℝ) - 1) * ((1 / ((q : ℝ) * ((q : ℝ) - 1))) *
          Real.log (1 / ((q : ℝ) * ((q : ℝ) - 1)))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_eq_left rfl, zero_mul, zero_add]
      rw [Finset.sum_congr rfl fun b hb ↦ by
        rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hb))],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div, Real.log_inv, Real.log_mul hq0.ne' hq1.ne']
    field_simp [hq0.ne', hq1.ne']
  unfold coloringRatePhi coloringBethePhi
  rw [h1, h2, show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) by field_simp [hq0.ne'],
    Real.log_div hq1.ne' hq0.ne']; ring

/-- Elementary nonpositivity of `coloringRatePhi` on every proper edge marginal `(ρ, Q)`
(`Q_{aa} = 0`, symmetric, row sums `ρ`, `∑ ρ = 1`). -/
theorem coloringRatePhi_nonpos {d q : ℕ} (hq : 2 ≤ q) {ρ : Fin q → ℝ} {Q : Fin q → Fin q → ℝ}
    (hρ_nn : ∀ a, 0 ≤ ρ a) (hρ_sum : ∑ a : Fin q, ρ a = 1)
    (hQ_nn : ∀ a b, 0 ≤ Q a b) (hQ_symm : ∀ a b, Q a b = Q b a) (hQ_diag : ∀ a, Q a a = 0)
    (hQ_row : ∀ a, ∑ b : Fin q, Q a b = ρ a) :
    coloringRatePhi (d := d) ρ Q ≤ 0 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkl_nn : ∀ {ι : Type} [Fintype ι] (p r : ι → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ r i) →
      ∑ i, p i = 1 → ∑ i, r i = 1 → (∀ i, r i = 0 → p i = 0) →
      0 ≤ ∑ i, p i * Real.log (p i / r i) := fun p r hp hr hp1 hr1 hsupp ↦ by
    have hpt (i) : p i - r i ≤ p i * Real.log (p i / r i) := by
      by_cases hpi : p i = 0
      · simp [hpi, hr i]
      have hp_pos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
      have hr_pos : 0 < r i := lt_of_le_of_ne (hr i) fun h ↦ hpi (hsupp i h.symm)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hr_pos hp_pos)
      rw [Real.log_div hr_pos.ne' hp_pos.ne'] at hlog
      rw [Real.log_div hp_pos.ne' hr_pos.ne']
      have hm := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne'] at hm; linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [Finset.sum_sub_distrib, hp1, hr1, sub_self] at hsum; exact hsum
  have hρ_le_half (a : Fin q) : ρ a ≤ 1 / 2 := by
    have hle : ρ a ≤ ∑ b ∈ Finset.univ.erase a, ρ b := by
      rw [← hQ_row a, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hQ_diag a, zero_add]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [hQ_symm a b, ← hQ_row b]
      exact Finset.single_le_sum (fun c _ ↦ hQ_nn b c) (Finset.mem_univ a)
    have htot := Finset.add_sum_erase Finset.univ ρ (Finset.mem_univ a)
    linarith
  set Zρ : ℝ := 1 - ∑ a : Fin q, ρ a ^ 2
  have hZρ_pos : 0 < Zρ := by
    have hsq : ∑ a : Fin q, ρ a ^ 2 ≤ (1 / 2 : ℝ) * ∑ a : Fin q, ρ a := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ ↦ by nlinarith [hρ_nn a, hρ_le_half a]
    dsimp only [Zρ]; linarith
  have hZρ_le : Zρ ≤ 1 - 1 / (q : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
      (fun _ ↦ (1 : ℝ)) ρ
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hρ_sum] at hcs
    have : 1 / (q : ℝ) ≤ ∑ a : Fin q, ρ a ^ 2 := by
      rw [div_le_iff₀ hq0]; linarith
    dsimp only [Zρ]; linarith
  let Qstar (p : Fin q × Fin q) : ℝ := if p.1 = p.2 then 0 else ρ p.1 * ρ p.2 / Zρ
  have hQs_sum : ∑ p : Fin q × Fin q, Qstar p = 1 := by
    rw [Fintype.sum_prod_type]
    have hrow (a : Fin q) : ∑ b : Fin q, Qstar (a, b) = (ρ a * (1 - ρ a)) / Zρ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [Qstar, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl fun b hb ↦ ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hb)),
        ← Finset.sum_div, ← Finset.mul_sum]
      have := Finset.add_sum_erase Finset.univ ρ (Finset.mem_univ a)
      congr 2; linarith
    simp_rw [hrow, ← Finset.sum_div, mul_sub, mul_one, ← sq, Finset.sum_sub_distrib, hρ_sum]
    exact div_self hZρ_pos.ne'
  have hQ_sum : ∑ p : Fin q × Fin q, Q p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [hQ_row, hρ_sum]
  have hsupp : ∀ p : Fin q × Fin q, Qstar p = 0 → Q p.1 p.2 = 0 := fun ⟨a, b⟩ h ↦ by
    by_cases hab : a = b; · rw [hab, hQ_diag]
    simp only [Qstar, hab, ↓reduceIte, div_eq_zero_iff, mul_eq_zero, hZρ_pos.ne', or_false] at h
    rcases h with ha | hb
    · exact le_antisymm (by
        rw [← ha, ← hQ_row a]
        exact Finset.single_le_sum (fun c _ ↦ hQ_nn a c) (Finset.mem_univ b)) (hQ_nn a b)
    · exact le_antisymm (by
        rw [hQ_symm a b, ← hb, ← hQ_row b]
        exact Finset.single_le_sum (fun c _ ↦ hQ_nn b c) (Finset.mem_univ a)) (hQ_nn a b)
  have hklQ := hkl_nn (ι := Fin q × Fin q) (fun p ↦ Q p.1 p.2) Qstar
    (fun p ↦ hQ_nn p.1 p.2) (fun p ↦ by
      dsimp only [Qstar]; split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hρ_nn p.1) (hρ_nn p.2)) hZρ_pos.le)
    hQ_sum hQs_sum hsupp
  have hklQ_eq : ∑ p : Fin q × Fin q, Q p.1 p.2 * Real.log (Q p.1 p.2 / Qstar p) =
      (∑ a : Fin q, ∑ b : Fin q, Q a b * Real.log (Q a b)) -
        2 * (∑ a : Fin q, ρ a * Real.log (ρ a)) + Real.log Zρ := by
    rw [Fintype.sum_prod_type]
    have hpt (a b : Fin q) : Q a b * Real.log (Q a b / Qstar (a, b)) =
        Q a b * Real.log (Q a b) - Q a b * Real.log (ρ a) - Q a b * Real.log (ρ b) +
          Q a b * Real.log Zρ := by
      by_cases h0 : Q a b = 0; · simp [h0]
      have hQpos : 0 < Q a b := lt_of_le_of_ne (hQ_nn a b) (Ne.symm h0)
      have hab : a ≠ b := fun h ↦ h0 (by rw [h, hQ_diag])
      have hρa : 0 < ρ a := lt_of_lt_of_le hQpos (by
        rw [← hQ_row a]; exact Finset.single_le_sum (fun c _ ↦ hQ_nn a c) (Finset.mem_univ b))
      have hρb : 0 < ρ b := lt_of_lt_of_le hQpos (by
        rw [← hQ_row b, hQ_symm a b]
        exact Finset.single_le_sum (fun c _ ↦ hQ_nn b c) (Finset.mem_univ a))
      have hQs_pos : 0 < Qstar (a, b) := by simp only [Qstar, hab, ↓reduceIte]; positivity
      rw [Real.log_div hQpos.ne' hQs_pos.ne']
      simp only [Qstar, hab, ↓reduceIte]
      rw [Real.log_div (mul_pos hρa hρb).ne' hZρ_pos.ne', Real.log_mul hρa.ne' hρb.ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ a : Fin q, ∑ b : Fin q, Q a b * Real.log (ρ a) =
        ∑ a : Fin q, ρ a * Real.log (ρ a) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, hQ_row a]
    have h2 : ∑ a : Fin q, ∑ b : Fin q, Q a b * Real.log (ρ b) =
        ∑ a : Fin q, ρ a * Real.log (ρ a) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by
        simp_rw [hQ_symm _ b, ← Finset.sum_mul, hQ_row b]
    have h3 : ∑ a : Fin q, ∑ b : Fin q, Q a b * Real.log Zρ = Real.log Zρ := by
      simp_rw [← Finset.sum_mul, hQ_row, hρ_sum, one_mul]
    rw [h1, h2, h3]; ring
  have hklρ := hkl_nn ρ (fun _ ↦ 1 / (q : ℝ)) hρ_nn (fun _ ↦ by positivity) hρ_sum
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hq0.ne']) (fun _ h ↦ False.elim ((div_pos one_pos hq0).ne' h))
  have hklρ_eq : ∑ a : Fin q, ρ a * Real.log (ρ a / (1 / (q : ℝ))) =
      (∑ a : Fin q, ρ a * Real.log (ρ a)) + Real.log (q : ℝ) := by
    have hpt (a : Fin q) : ρ a * Real.log (ρ a / (1 / (q : ℝ))) =
        ρ a * Real.log (ρ a) + ρ a * Real.log (q : ℝ) := by
      by_cases h0 : ρ a = 0; · simp [h0]
      have hpos : 0 < ρ a := lt_of_le_of_ne (hρ_nn a) (Ne.symm h0)
      rw [one_div, div_inv_eq_mul, Real.log_mul hpos.ne' hq0.ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hρ_sum, one_mul]
  rw [hklQ_eq] at hklQ; rw [hklρ_eq] at hklρ
  have hlogZ : Real.log Zρ ≤ Real.log (1 - 1 / (q : ℝ)) := Real.log_le_log hZρ_pos hZρ_le
  unfold coloringRatePhi coloringBethePhi
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  nlinarith

/-- Hakimi's multigraph realization lemma: any nonnegative integer sequence `r : Fin q → ℕ` with
even total sum and `∀ a, 2 * r a ≤ ∑ b, r b` is the degree sequence of a symmetric zero-diagonal
nonnegative integer matrix `E`. -/
theorem exists_loopless_multigraph_of_degrees {q : ℕ} :
    ∀ (K : ℕ) (r : Fin q → ℕ), ∑ a : Fin q, r a = K → Even K → (∀ a, 2 * r a ≤ K) →
      ∃ E : Fin q → Fin q → ℕ, (∀ a b, E a b = E b a) ∧ (∀ a, E a a = 0) ∧
        (∀ a, ∑ b : Fin q, E a b = r a) := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro r hsum heven hmax
    by_cases hK0 : K = 0
    · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ rfl, fun a ↦ ?_⟩
      have h0 : r a = 0 := by
        have := Finset.single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
        omega
      simp [h0]
    · have hK2 : 2 ≤ K := by rcases heven with ⟨t, rfl⟩; omega
      have hq_pos : 0 < q := by
        by_contra h0; push Not at h0
        have : q = 0 := by omega
        subst this; simp at hsum; omega
      have hne_univ : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq_pos⟩, Finset.mem_univ _⟩
      obtain ⟨a₁, _, ha₁⟩ := Finset.exists_max_image Finset.univ r hne_univ
      have hra1_pos : 1 ≤ r a₁ := by
        by_contra h0; push Not at h0
        have hall0 : ∀ x : Fin q, r x = 0 := fun x ↦ by have := ha₁ x (Finset.mem_univ x); omega
        have : ∑ x : Fin q, r x = 0 := Finset.sum_eq_zero fun x _ ↦ hall0 x
        omega
      have hne_er : (Finset.univ.erase a₁ : Finset (Fin q)).Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h1 : ∑ x : Fin q, r x = r a₁ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁), hempty, Finset.sum_empty, add_zero]
        have := hmax a₁; omega
      obtain ⟨a₂, ha₂_mem, ha₂⟩ := Finset.exists_max_image (Finset.univ.erase a₁) r hne_er
      have ha12 : a₁ ≠ a₂ := (Finset.ne_of_mem_erase ha₂_mem).symm
      have hra2_pos : 1 ≤ r a₂ := by
        by_contra h0; push Not at h0
        have hall0 : ∀ x ∈ Finset.univ.erase a₁, r x = 0 := fun x hx ↦ by
          have := ha₂ x hx; omega
        have h1 : ∑ x : Fin q, r x = r a₁ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁), Finset.sum_eq_zero hall0, add_zero]
        have := hmax a₁; omega
      let r' (x : Fin q) : ℕ := if x = a₁ ∨ x = a₂ then r x - 1 else r x
      have hsum' : ∑ x : Fin q, r' x = K - 2 := by
        have h1 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ a₁)
        have h2 := Finset.add_sum_erase (Finset.univ.erase a₁) r ha₂_mem
        have h1' := Finset.add_sum_erase Finset.univ r' (Finset.mem_univ a₁)
        have h2' := Finset.add_sum_erase (Finset.univ.erase a₁) r' ha₂_mem
        have heq : ∑ x ∈ (Finset.univ.erase a₁).erase a₂, r' x =
            ∑ x ∈ (Finset.univ.erase a₁).erase a₂, r x := Finset.sum_congr rfl fun x hx ↦ by
          simp [r', Finset.ne_of_mem_erase hx, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)]
        have hr1 : r' a₁ = r a₁ - 1 := by simp [r']
        have hr2 : r' a₂ = r a₂ - 1 := by simp [r']
        omega
      have heven' : Even (K - 2) := by rcases heven with ⟨t, rfl⟩; exact ⟨t - 1, by omega⟩
      have hmax' : ∀ x : Fin q, 2 * r' x ≤ K - 2 := fun x ↦ by
        by_cases hx1 : x = a₁
        · rw [hx1]; simp only [r', true_or, ↓reduceIte]; have := hmax a₁; omega
        by_cases hx2 : x = a₂
        · rw [hx2]; simp only [r', or_true, ↓reduceIte]; have := hmax a₂; omega
        simp only [r', hx1, hx2, or_self, ↓reduceIte]
        have hx_le2 : r x ≤ r a₂ := ha₂ x (Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩)
        have h2_le1 : r a₂ ≤ r a₁ := ha₁ a₂ (Finset.mem_univ a₂)
        have h3sum : r a₁ + r a₂ + r x ≤ K := by
          have hsub : ({a₁, a₂, x} : Finset (Fin q)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := r) hsub fun _ _ _ ↦ Nat.zero_le _
          rw [Finset.sum_insert (by simp [ha12, Ne.symm hx1]),
            Finset.sum_insert (by simp [Ne.symm hx2]), Finset.sum_singleton] at hle
          omega
        rcases heven with ⟨t, rfl⟩; omega
      obtain ⟨E', hsymm', hdiag', hrow'⟩ := ih (K - 2) (by omega) r' hsum' heven' hmax'
      refine ⟨fun a b ↦ E' a b + (if (a = a₁ ∧ b = a₂) ∨ (a = a₂ ∧ b = a₁) then 1 else 0),
        fun a b ↦ by
          dsimp only; rw [hsymm' a b]
          by_cases h : (a = a₁ ∧ b = a₂) ∨ (a = a₂ ∧ b = a₁)
          · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          · have h' : ¬ ((b = a₁ ∧ a = a₂) ∨ (b = a₂ ∧ a = a₁)) := by tauto
            simp [h, h'],
        fun a ↦ by
          dsimp only
          have hne : ¬ ((a = a₁ ∧ a = a₂) ∨ (a = a₂ ∧ a = a₁)) := fun h ↦
            ha12 (h.elim (fun ⟨h1, h2⟩ ↦ h1.symm.trans h2) (fun ⟨h1, h2⟩ ↦ h2.symm.trans h1))
          simp [hdiag' a, hne],
        fun a ↦ ?_⟩
      dsimp only; rw [Finset.sum_add_distrib, hrow' a]
      by_cases ha1 : a = a₁
      · rw [ha1]
        rw [show (∑ b : Fin q, if (a₁ = a₁ ∧ b = a₂) ∨ (a₁ = a₂ ∧ b = a₁) then 1 else 0) = 1 by
          rw [Finset.sum_eq_single a₂ (fun b _ hb ↦ by simp [hb, ha12])
            (fun h ↦ False.elim (h (Finset.mem_univ a₂)))]; simp]
        simp only [r', true_or, ↓reduceIte]; omega
      by_cases ha2 : a = a₂
      · rw [ha2]
        rw [show (∑ b : Fin q, if (a₂ = a₁ ∧ b = a₂) ∨ (a₂ = a₂ ∧ b = a₁) then 1 else 0) = 1 by
          rw [Finset.sum_eq_single a₁ (fun b _ hb ↦ by simp [hb, ha12.symm])
            (fun h ↦ False.elim (h (Finset.mem_univ a₁)))]; simp]
        simp only [r', or_true, ↓reduceIte]; omega
      rw [Finset.sum_eq_zero fun b _ ↦ by simp [ha1, ha2], add_zero]
      simp [r', ha1, ha2]

private lemma near_uniform_edge_dev {d q n Rval : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hn : 2 * q * q ≤ n) (hd_div : d ≤ d * (n / q) / (q - 1))
    (hRab : Rval ≤ (q - 1) * d + (q - 1) + d) :
    let b₀ := d * (n / q) / (q - 1) - d
    |(((b₀ + Rval : ℕ) : ℝ) / ((d * n : ℕ) : ℝ)) - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≤
      ((q * d + 2 * q : ℕ) : ℝ) / ((d * n : ℕ) : ℝ) := by
  intro b₀
  have hSpos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hdm : (q : ℝ) * ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n q
  have hrlt : ((n % q : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast Nat.mod_lt n (by omega)
  have hmodR : ((q : ℝ) - 1) * ((d * (n / q) / (q - 1) : ℕ) : ℝ) +
      ((d * (n / q) % (q - 1) : ℕ) : ℝ) = ((d * (n / q) : ℕ) : ℝ) := by
    rw [← hq1_cast]; exact_mod_cast Nat.div_add_mod (d * (n / q)) (q - 1)
  have hmltR : ((d * (n / q) % (q - 1) : ℕ) : ℝ) < (q : ℝ) - 1 := by
    rw [← hq1_cast]; exact_mod_cast Nat.mod_lt (d * (n / q)) (by omega : 0 < q - 1)
  have hdiv1 : ((d * (n / q) : ℕ) : ℝ) / ((q : ℝ) - 1) - 1 ≤ ((d * (n / q) / (q - 1) : ℕ) : ℝ) ∧
      ((d * (n / q) / (q - 1) : ℕ) : ℝ) ≤ ((d * (n / q) : ℕ) : ℝ) / ((q : ℝ) - 1) :=
    ⟨by rw [sub_le_iff_le_add, div_le_iff₀ hq1_pos]; nlinarith,
     by rw [le_div_iff₀ hq1_pos]; linarith [Nat.cast_nonneg (α := ℝ) (d * (n / q) % (q - 1))]⟩
  have hdiff_dn : ((d * n : ℕ) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) -
      ((d * (n / q) : ℕ) : ℝ) / ((q : ℝ) - 1) ≤ (d : ℝ) := by
    rw [show ((d * n : ℕ) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) -
        ((d * (n / q) : ℕ) : ℝ) / ((q : ℝ) - 1) =
        (d : ℝ) * ((n % q : ℕ) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) by
      push_cast; field_simp [hq_pos.ne', hq1_pos.ne']; linarith,
      div_le_iff₀ (mul_pos hq_pos hq1_pos)]
    have h1 := mul_le_mul_of_nonneg_left hrlt.le (show 0 ≤ (d : ℝ) by linarith)
    have h2 : (d : ℝ) * (q : ℝ) ≤ (d : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) := by
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) * (q : ℝ) by positivity]
    linarith
  have hdn_ge : ((d * (n / q) : ℕ) : ℝ) / ((q : ℝ) - 1) ≤
      ((d * n : ℕ) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
    rw [div_le_div_iff₀ hq1_pos (mul_pos hq_pos hq1_pos)]; push_cast
    have hnn := mul_nonneg (show 0 ≤ (d : ℝ) * ((q : ℝ) - 1) by positivity)
      (Nat.cast_nonneg (α := ℝ) (n % q))
    rw [← hdm]; linarith [show (d : ℝ) * ((q : ℝ) * ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ)) *
      ((q : ℝ) - 1) = (d : ℝ) * ((n / q : ℕ) : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) +
      (d : ℝ) * ((q : ℝ) - 1) * ((n % q : ℕ) : ℝ) by ring]
  have hb_cast : (b₀ : ℝ) = ((d * (n / q) / (q - 1) : ℕ) : ℝ) - (d : ℝ) := by
    dsimp only [b₀]; rw [Nat.cast_sub hd_div]
  have hR_hi : (Rval : ℝ) ≤ (q : ℝ) * (d : ℝ) + (q : ℝ) := by
    have h1 : (q - 1) * d + d = q * d := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    exact_mod_cast (by omega : Rval ≤ q * d + q)
  have hqd_cast : ((q * d + 2 * q : ℕ) : ℝ) = (q : ℝ) * (d : ℝ) + 2 * (q : ℝ) := by
    push_cast; ring
  have h2d_le : 2 * (d : ℝ) + 1 ≤ (q : ℝ) * (d : ℝ) + 2 * (q : ℝ) := by nlinarith
  rw [abs_le, le_div_iff₀ hSpos, ← neg_div, div_le_iff₀ hSpos,
    show (((b₀ + Rval : ℕ) : ℝ) / ((d * n : ℕ) : ℝ) - 1 / ((q : ℝ) * ((q : ℝ) - 1))) *
      ((d * n : ℕ) : ℝ) = (b₀ : ℝ) + (Rval : ℝ) - ((d * n : ℕ) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
      by rw [Nat.cast_add]; field_simp [hSpos.ne', hq_pos.ne', hq1_pos.ne']]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) Rval]

/-- Existence of a feasible proper integer profile `(vCount, E)` within `O(1)` of the uniform
profile `(n/q, dn/(q(q-1)))` for all admissible `n ≥ 2 * q * q`. -/
theorem exists_near_uniform_proper_profile {d q n : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hn : 2 * q * q ≤ n) (hS : Even (d * n)) :
    ∃ (vCount : Fin q → ℕ) (E : Fin q → Fin q → ℕ),
      IsFeasibleProfile n d q vCount E ∧ (∀ a, E a a = 0) ∧
      (∀ a, |(vCount a : ℝ) / (n : ℝ) - 1 / (q : ℝ)| ≤ 1 / (n : ℝ)) ∧
      (∀ a b, a ≠ b →
        |(E a b : ℝ) / ((d * n : ℕ) : ℝ) - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≤
          ((q * d + 2 * q : ℕ) : ℝ) / ((d * n : ℕ) : ℝ)) := by
  let m₀ := n / q; let rem := n % q
  let vCount (a : Fin q) : ℕ := m₀ + if a.1 < rem then 1 else 0
  have hv_sum : ∑ a : Fin q, vCount a = n := by
    simp only [vCount, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.card_filter]
    have hcard : #(Finset.univ.filter fun a : Fin q ↦ a.1 < rem) = rem := by
      have hrem_lt : rem < q := Nat.mod_lt n (by omega)
      let e : {a : Fin q // a.1 < rem} ≃ Fin rem :=
        ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, ha⟩, fun x ↦ ⟨⟨x.1, lt_trans x.2 hrem_lt⟩, x.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
    rw [hcard]; exact Nat.div_add_mod n q
  have hm₀_ge : 2 * q ≤ m₀ := by
    have : q * (2 * q) ≤ n := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hd_div_ge : d ≤ d * m₀ / (q - 1) := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have : q - 1 ≤ m₀ := by omega
    exact Nat.mul_le_mul_left d this
  let b₀ : ℕ := d * m₀ / (q - 1) - d
  let r (a : Fin q) : ℕ := d * vCount a - (q - 1) * b₀
  have hdv_ge (a : Fin q) : (q - 1) * b₀ + (q - 1) * d ≤ d * vCount a := by
    have h1 : (q - 1) * (d * m₀ / (q - 1)) ≤ d * m₀ := Nat.mul_div_le (d * m₀) (q - 1)
    have h2 : (q - 1) * b₀ + (q - 1) * d = (q - 1) * (d * m₀ / (q - 1)) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hd_div_ge]
    have h3 : m₀ ≤ vCount a := Nat.le_add_right _ _
    nlinarith
  have hr_bounds (a : Fin q) : (q - 1) * d ≤ r a ∧ r a ≤ (q - 1) * d + (q - 1) + d := by
    have hge := hdv_ge a
    have hlt : d * m₀ < (q - 1) * (d * m₀ / (q - 1) + 1) := by
      have := Nat.lt_div_mul_add (a := d * m₀) (b := q - 1) (by omega)
      nlinarith
    have hv_le : vCount a ≤ m₀ + 1 := by dsimp only [vCount]; split_ifs <;> omega
    have h1 : d * vCount a ≤ d * m₀ + d := by
      have := Nat.mul_le_mul_left d hv_le; linarith
    have h2 : (q - 1) * b₀ + (q - 1) * d = (q - 1) * (d * m₀ / (q - 1)) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hd_div_ge]
    have h3 : (q - 1) * (d * m₀ / (q - 1) + 1) = (q - 1) * b₀ + (q - 1) * d + (q - 1) := by
      linarith [h2, mul_add (q - 1) (d * m₀ / (q - 1)) 1]
    dsimp only [r]; constructor <;> omega
  have hr_sum : ∑ a : Fin q, r a = d * n - q * (q - 1) * b₀ := by
    have hadd : (∑ a : Fin q, r a) + q * (q - 1) * b₀ = d * n := by
      calc (∑ a : Fin q, r a) + q * (q - 1) * b₀
          = ∑ a : Fin q, (r a + (q - 1) * b₀) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_assoc]
        _ = ∑ a : Fin q, d * vCount a := Finset.sum_congr rfl fun a _ ↦
              Nat.sub_add_cancel (by have := hdv_ge a; omega)
        _ = d * n := by rw [← Finset.mul_sum, hv_sum]
    omega
  have hr_even : Even (∑ a : Fin q, r a) := by
    rw [hr_sum]
    have hqq : Even (q * (q - 1)) := by
      rcases Nat.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by rw [show 2 * t + 1 - 1 = 2 * t by omega]; ring⟩
    obtain ⟨t₁, ht₁⟩ := hS; obtain ⟨t₂, ht₂⟩ := hqq
    have hle : q * (q - 1) * b₀ ≤ d * n := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q)))
        (fun a _ ↦ (by have := hdv_ge a; omega : (q - 1) * b₀ ≤ d * vCount a))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum,
        hv_sum] at this; nlinarith
    have htb : q * (q - 1) * b₀ = t₂ * b₀ + t₂ * b₀ := by rw [ht₂]; ring
    exact ⟨t₁ - t₂ * b₀, by rw [ht₁, htb]; omega⟩
  have hr_max : ∀ a : Fin q, 2 * r a ≤ ∑ b : Fin q, r b := fun a ↦ by
    have hlo : (q - 1) * ((q - 1) * d) ≤ ∑ b ∈ Finset.univ.erase a, r b := by
      calc (q - 1) * ((q - 1) * d) = ∑ _b ∈ Finset.univ.erase a, (q - 1) * d := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ b ∈ Finset.univ.erase a, r b := Finset.sum_le_sum fun b _ ↦ (hr_bounds b).1
    have htot := Finset.add_sum_erase Finset.univ r (Finset.mem_univ a)
    have hhi := (hr_bounds a).2
    have hq1 : 2 ≤ q - 1 := by omega
    have hqd : (q - 1) + d ≤ (q - 1) * d := by nlinarith
    have hq2 : 2 * ((q - 1) * d) ≤ (q - 1) * ((q - 1) * d) := by nlinarith
    omega
  obtain ⟨R, hR_symm, hR_diag, hR_row⟩ := exists_loopless_multigraph_of_degrees (∑ a, r a) r rfl
    hr_even hr_max
  let E (a b : Fin q) : ℕ := if a = b then 0 else b₀ + R a b
  have hfeas : IsFeasibleProfile n d q vCount E := by
    refine ⟨hv_sum, fun a b ↦ ?_, fun a ↦ ?_, fun a ↦ by simp [E]⟩
    · by_cases hab : a = b; · simp [E, hab]
      simp [E, hab, Ne.symm hab, hR_symm a b]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [E, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl fun b hb ↦ ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hb)),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        show ∑ b ∈ Finset.univ.erase a, R a b = r a by
          have := Finset.add_sum_erase Finset.univ (R a) (Finset.mem_univ a)
          rw [hR_diag a, zero_add, hR_row a] at this; exact this]
      have := hdv_ge a; dsimp only [r]; omega
  refine ⟨vCount, E, hfeas, fun a ↦ by simp [E], fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv1 : (m₀ : ℝ) ≤ (vCount a : ℝ) ∧ (vCount a : ℝ) ≤ (m₀ : ℝ) + 1 := by
      dsimp only [vCount]; split_ifs <;> [exact ⟨by push_cast; linarith, by push_cast; linarith⟩;
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩]
    have hdiv : (n : ℝ) / (q : ℝ) - 1 ≤ (m₀ : ℝ) ∧ (m₀ : ℝ) ≤ (n : ℝ) / (q : ℝ) := by
      have hdm : (q : ℝ) * (m₀ : ℝ) + (rem : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.div_add_mod n q
      have hrlt : (rem : ℝ) < (q : ℝ) := by exact_mod_cast Nat.mod_lt n (by omega)
      constructor
      · rw [sub_le_iff_le_add, div_le_iff₀ hq_pos]; nlinarith
      · rw [le_div_iff₀ hq_pos]; linarith [Nat.cast_nonneg (α := ℝ) rem]
    rw [abs_le, le_div_iff₀ hn_pos, ← neg_div, div_le_iff₀ hn_pos]
    have heq : ((vCount a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) * (n : ℝ) =
        (vCount a : ℝ) - (n : ℝ) / (q : ℝ) := by field_simp [hn_pos.ne', hq_pos.ne']
    rw [heq]; constructor <;> linarith
  · have hRab : R a b ≤ (q - 1) * d + (q - 1) + d :=
      (Finset.single_le_sum (f := R a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)).trans
        ((hR_row a).le.trans (hr_bounds a).2)
    simpa [E, hab] using near_uniform_edge_dev hd hq hn hd_div_ge hRab

/-- The finite set of empirical spin profiles achieved by proper pairing--coloring pairs. -/
@[expose] def properProfilesFinset (d n q : ℕ) :
    Finset ((Fin q → ℕ) × (Fin q → Fin q → ℕ)) :=
  (properPairingColoringsFinset d n q).image fun p ↦ spinProfile p.2 p.1

/-- Marginal probability of a profile `τ` under the quenched coloring law `ℙ_col`. -/
@[expose] noncomputable def quenchedProfileProb (d n q : ℕ)
    (τ : (Fin q → ℕ) × (Fin q → Fin q → ℕ)) : ℝ :=
  ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
    quenchedColoringPMF d n q p

/-- Marginal probability of a profile `τ` under the planted pairing law `ℚ̂_n`. -/
@[expose] noncomputable def plantedProfileProb (d n q : ℕ)
    (τ : (Fin q → ℕ) × (Fin q → Fin q → ℕ)) : ℝ :=
  ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
    plantedColoringPairingPMF d n q p

/-- Polynomial upper bound `#(properProfilesFinset d n q) ≤ (n + 1)^q * (d * n + 1)^(q * q)`. -/
theorem card_properProfilesFinset_le (d n q : ℕ) :
    #(properProfilesFinset d n q) ≤ (n + 1) ^ q * (d * n + 1) ^ (q * q) := by
  let Target := (Fin q → Fin (n + 1)) × (Fin q → Fin q → Fin (d * n + 1))
  have hcardT : Fintype.card Target = (n + 1) ^ q * (d * n + 1) ^ (q * q) := by
    simp only [Target, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
  rw [← hcardT, ← Finset.card_univ]
  have hbound (τ : (Fin q → ℕ) × (Fin q → Fin q → ℕ)) (hτ : τ ∈ properProfilesFinset d n q) :
      (∀ a, τ.1 a < n + 1) ∧ (∀ a b, τ.2 a b < d * n + 1) := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hτ
    dsimp only [spinProfile, vertexSpinCount, halfEdgeEdgeCount]
    refine ⟨fun a ↦ Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)),
      fun a b ↦ Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (by
        rw [SimpleGraph.card_halfEdge]; simp [mul_comm]))⟩
  let f (τ : (Fin q → ℕ) × (Fin q → Fin q → ℕ)) : Target :=
    (fun a ↦ ⟨min (τ.1 a) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
     fun a b ↦ ⟨min (τ.2 a b) (d * n), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  refine Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ ?_
  have hb1 := hbound τ₁ hτ₁; have hb2 := hbound τ₂ hτ₂
  refine Prod.ext (funext fun a ↦ ?_) (funext fun a ↦ funext fun b ↦ ?_)
  · have := congrArg (fun x : Target ↦ (x.1 a).1) heq
    dsimp only [f] at this
    rw [Nat.min_eq_left (Nat.le_of_lt_succ (hb1.1 a)),
      Nat.min_eq_left (Nat.le_of_lt_succ (hb2.1 a))] at this; exact this
  · have := congrArg (fun x : Target ↦ (x.2 a b).1) heq
    dsimp only [f] at this
    rw [Nat.min_eq_left (Nat.le_of_lt_succ (hb1.2 a b)),
      Nat.min_eq_left (Nat.le_of_lt_succ (hb2.2 a b))] at this; exact this

/-- Uniform Stirling asymptotic for the expected number of proper colorings realizing a feasible
proper profile `(vCount, E)`. -/
theorem log_profile_expected_bounds {d q n : ℕ} (hd : 1 ≤ d) (_hq : 2 ≤ q) (hn : 1 ≤ n)
    (hS : Even (d * n)) {vCount : Fin q → ℕ} {E : Fin q → Fin q → ℕ}
    (hfeas : IsFeasibleProfile n d q vCount E) (hdiag : ∀ a, E a a = 0) :
    let cnt := #((properPairingColoringsFinset d n q).filter
      fun p ↦ spinProfile p.2 p.1 = (vCount, E))
    let ρ : Fin q → ℝ := fun a ↦ (vCount a : ℝ) / (n : ℝ)
    let Q : Fin q → Fin q → ℝ := fun a b ↦ (E a b : ℝ) / ((d * n : ℕ) : ℝ)
    0 < cnt ∧
      |Real.log ((cnt : ℝ) / (((d * n - 1)‼ : ℕ) : ℝ)) -
        ((n : ℝ) * coloringBethePhi d q + (n : ℝ) * coloringRatePhi (d := d) ρ Q)| ≤
        (2 + 2 * (q : ℝ) + (q : ℝ) ^ 2) * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2) := by
  intro cnt ρ Q
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have hcnt_eq : cnt = #(((Finset.univ : Finset (Fin n → Fin q)) ×ˢ
      SimpleGraph.pairingFinset (RegHalfEdge d n)).filter
        fun p ↦ spinProfile p.1 p.2 = (vCount, E)) :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1⟩,
        (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2, Finset.mem_univ _⟩, fun h heq ↦ by
          have hE0 : halfEdgeEdgeCount (fun x ↦ p.1 x.1) p.2 (p.1 h.1) (p.1 h.1) = 0 := by
            have := congrFun (congrFun (Prod.mk.inj (Finset.mem_filter.mp hp).2).2 (p.1 h.1))
              (p.1 h.1)
            exact this.trans (hdiag (p.1 h.1))
          have hpos : 0 < halfEdgeEdgeCount (fun x ↦ p.1 x.1) p.2 (p.1 h.1) (p.1 h.1) :=
            Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, heq.symm⟩⟩
          omega⟩, (Finset.mem_filter.mp hp).2⟩, Prod.swap_swap p⟩)
  have hmul := card_profile_pairs_mul d vCount E hfeas
  rw [← hcnt_eq, show (∏ a : Fin q, (E a a)‼) = 1 from Finset.prod_eq_one fun a _ ↦ by
    simp [hdiag a], mul_one] at hmul
  have hcnt_pos : 0 < cnt := by
    by_contra h0; push Not at h0
    have h0' : cnt = 0 := by omega
    rw [h0', zero_mul] at hmul
    exact (mul_ne_zero (Nat.factorial_ne_zero n)
      (Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.factorial_ne_zero _)) hmul.symm
  refine ⟨hcnt_pos, ?_⟩
  have hmulR : (cnt : ℝ) * ((∏ a : Fin q, ((vCount a)! : ℝ)) *
      ∏ p ∈ strictUpperPairs q, ((E p.1 p.2)! : ℝ)) =
      (n ! : ℝ) * ∏ a : Fin q, ((d * vCount a)! : ℝ) := by exact_mod_cast hmul
  have hlog_cnt : Real.log ((cnt : ℝ) / (((d * n - 1)‼ : ℕ) : ℝ)) =
      Real.log (n ! : ℝ) + (∑ a : Fin q, Real.log ((d * vCount a)! : ℝ)) -
        Real.log (((d * n - 1)‼ : ℕ) : ℝ) - (∑ a : Fin q, Real.log ((vCount a)! : ℝ)) -
        ∑ p ∈ strictUpperPairs q, Real.log ((E p.1 p.2)! : ℝ) := by
    have h1 := congrArg Real.log hmulR
    rw [Real.log_mul (Nat.cast_ne_zero.mpr hcnt_pos.ne')
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr
        (Nat.factorial_ne_zero _)) (Finset.prod_ne_zero_iff.mpr fun p _ ↦ Nat.cast_ne_zero.mpr
        (Nat.factorial_ne_zero _))),
      Real.log_mul (Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr
        (Nat.factorial_ne_zero _)) (Finset.prod_ne_zero_iff.mpr fun p _ ↦ Nat.cast_ne_zero.mpr
        (Nat.factorial_ne_zero _)),
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      Real.log_prod fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
      Real.log_prod fun p _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
      Real.log_prod fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)] at h1
    rw [Real.log_div (Nat.cast_ne_zero.mpr hcnt_pos.ne')
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos _)))]
    linarith
  let st (k : ℕ) : ℝ := (k : ℝ) * Real.log (k : ℝ) - (k : ℝ)
  have hE_sum : ∑ p ∈ strictUpperPairs q, (E p.1 p.2 : ℝ) = ((d * n : ℕ) : ℝ) / 2 := by
    have htot : ∑ a : Fin q, ∑ b : Fin q, (E a b : ℝ) = ((d * n : ℕ) : ℝ) := by
      simp_rw [← Nat.cast_sum, hfeas.2.2.1, ← Finset.mul_sum, hfeas.1]
    have hsplit : ∑ a : Fin q, ∑ b : Fin q, (E a b : ℝ) =
        2 * ∑ p ∈ strictUpperPairs q, (E p.1 p.2 : ℝ) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin q × Fin q ↦ p.1 = p.2),
        Finset.sum_eq_zero (fun p hp ↦ by
          have : p.1 = p.2 := (Finset.mem_filter.mp hp).2
          rw [this, hdiag]; simp), zero_add,
        ← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin q × Fin q ↦ p.1 < p.2)]
      have hlt : ((Finset.univ.filter fun p : Fin q × Fin q ↦ ¬ p.1 = p.2).filter
          fun p ↦ p.1 < p.2) = strictUpperPairs q := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, strictUpperPairs]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne_of_lt h, h⟩⟩
      have hgt : ∑ p ∈ ((Finset.univ.filter fun p : Fin q × Fin q ↦ ¬ p.1 = p.2).filter
            fun p ↦ ¬ p.1 < p.2), (E p.1 p.2 : ℝ) =
          ∑ p ∈ strictUpperPairs q, (E p.1 p.2 : ℝ) :=
        Finset.sum_bij (fun p _ ↦ p.swap)
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hp).2)
              (Ne.symm (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)⟩)
          (fun _ _ _ _ h ↦ Prod.swap_injective h)
          (fun p hp ↦ ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ne_of_gt (Finset.mem_filter.mp hp).2⟩,
            not_lt.mpr (le_of_lt (Finset.mem_filter.mp hp).2)⟩, Prod.swap_swap p⟩)
          (fun p _ ↦ by dsimp only [Prod.swap]; rw [hfeas.2.1 p.2 p.1])
      rw [hlt, hgt]; ring
    linarith
  have hE_log : ∑ p ∈ strictUpperPairs q, (E p.1 p.2 : ℝ) * Real.log (E p.1 p.2 : ℝ) =
      ((d * n : ℕ) : ℝ) / 2 * Real.log ((d * n : ℕ) : ℝ) +
        ((d * n : ℕ) : ℝ) / 2 * ∑ a : Fin q, ∑ b : Fin q, Q a b * Real.log (Q a b) := by
    have hsplit : ∑ a : Fin q, ∑ b : Fin q, (E a b : ℝ) * Real.log (E a b : ℝ) =
        2 * ∑ p ∈ strictUpperPairs q, (E p.1 p.2 : ℝ) * Real.log (E p.1 p.2 : ℝ) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin q × Fin q ↦ p.1 = p.2),
        Finset.sum_eq_zero (fun p hp ↦ by
          have : p.1 = p.2 := (Finset.mem_filter.mp hp).2
          rw [this, hdiag]; simp), zero_add,
        ← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin q × Fin q ↦ p.1 < p.2)]
      have hlt : ((Finset.univ.filter fun p : Fin q × Fin q ↦ ¬ p.1 = p.2).filter
          fun p ↦ p.1 < p.2) = strictUpperPairs q := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, strictUpperPairs]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne_of_lt h, h⟩⟩
      have hgt : ∑ p ∈ ((Finset.univ.filter fun p : Fin q × Fin q ↦ ¬ p.1 = p.2).filter
            fun p ↦ ¬ p.1 < p.2), (E p.1 p.2 : ℝ) * Real.log (E p.1 p.2 : ℝ) =
          ∑ p ∈ strictUpperPairs q, (E p.1 p.2 : ℝ) * Real.log (E p.1 p.2 : ℝ) :=
        Finset.sum_bij (fun p _ ↦ p.swap)
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hp).2)
              (Ne.symm (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)⟩)
          (fun _ _ _ _ h ↦ Prod.swap_injective h)
          (fun p hp ↦ ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ne_of_gt (Finset.mem_filter.mp hp).2⟩,
            not_lt.mpr (le_of_lt (Finset.mem_filter.mp hp).2)⟩, Prod.swap_swap p⟩)
          (fun p _ ↦ by dsimp only [Prod.swap]; rw [hfeas.2.1 p.2 p.1])
      rw [hlt, hgt]; ring
    have hexp : ∑ a : Fin q, ∑ b : Fin q, (E a b : ℝ) * Real.log (E a b : ℝ) =
        ((d * n : ℕ) : ℝ) * Real.log ((d * n : ℕ) : ℝ) +
          ((d * n : ℕ) : ℝ) * ∑ a : Fin q, ∑ b : Fin q, Q a b * Real.log (Q a b) := by
      have hterm (a b : Fin q) : (E a b : ℝ) * Real.log (E a b : ℝ) =
          (E a b : ℝ) * Real.log ((d * n : ℕ) : ℝ) +
            ((d * n : ℕ) : ℝ) * (Q a b * Real.log (Q a b)) := by
          by_cases h0 : E a b = 0; · simp [h0, Q]
          have hpos : (0 : ℝ) < (E a b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          dsimp only [Q]; rw [Real.log_div hpos.ne' hS_pos.ne']
          field_simp [hS_pos.ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 1; simp_rw [← Nat.cast_sum, hfeas.2.2.1, ← Finset.mul_sum, hfeas.1]
    linarith
  have hlead_eq : st n + (∑ a : Fin q, st (d * vCount a)) -
      (((d * n : ℕ) : ℝ) / 2 * Real.log ((d * n : ℕ) : ℝ) - ((d * n : ℕ) : ℝ) / 2) -
      (∑ a : Fin q, st (vCount a)) - (∑ p ∈ strictUpperPairs q, st (E p.1 p.2)) =
      (n : ℝ) * coloringBethePhi d q + (n : ℝ) * coloringRatePhi (d := d) ρ Q := by
    have hv_sumR : ∑ a : Fin q, (vCount a : ℝ) = (n : ℝ) := by exact_mod_cast hfeas.1
    have hdv_log : ∑ a : Fin q, ((d * vCount a : ℕ) : ℝ) * Real.log ((d * vCount a : ℕ) : ℝ) =
        ((d * n : ℕ) : ℝ) * Real.log (d : ℝ) + (d : ℝ) * ∑ a : Fin q, (vCount a : ℝ) *
          Real.log (vCount a : ℝ) := by
      have ht (a : Fin q) : ((d * vCount a : ℕ) : ℝ) * Real.log ((d * vCount a : ℕ) : ℝ) =
          (d : ℝ) * (vCount a : ℝ) * Real.log (d : ℝ) +
            (d : ℝ) * ((vCount a : ℝ) * Real.log (vCount a : ℝ)) := by
        by_cases h0 : vCount a = 0; · simp [h0]
        rw [Nat.cast_mul, Real.log_mul hd_pos.ne' (Nat.cast_ne_zero.mpr h0)]; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hv_sumR]
      push_cast; ring
    have hv_log : ∑ a : Fin q, (vCount a : ℝ) * Real.log (vCount a : ℝ) =
        (n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * ∑ a : Fin q, ρ a * Real.log (ρ a) := by
      have ht (a : Fin q) : (vCount a : ℝ) * Real.log (vCount a : ℝ) =
          (vCount a : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (ρ a * Real.log (ρ a)) := by
        by_cases h0 : vCount a = 0; · simp [h0, ρ]
        have hpos : (0 : ℝ) < (vCount a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        dsimp only [ρ]; rw [Real.log_div hpos.ne' hn_pos.ne']; field_simp [hn_pos.ne']; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hv_sumR]
    simp only [st, Finset.sum_sub_distrib, hdv_log, hE_sum, hE_log, hv_sumR]
    have hS_sum : ∑ a : Fin q, ((d * vCount a : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) := by
      simp_rw [Nat.cast_mul, ← Finset.mul_sum, hv_sumR]
    rw [hS_sum, hv_log, Nat.cast_mul, Real.log_mul hd_pos.ne' hn_pos.ne']
    unfold coloringRatePhi; ring
  have hst_bd : ∀ k : ℕ, k ≤ d * n →
      |Real.log (k ! : ℝ) - st k| ≤ Real.log (((d * n : ℕ) : ℝ) + 1) + 2 := fun k hk ↦ by
    have hlo := log_factorial_ge k; have hhi := log_factorial_le k
    have hlog : Real.log ((k : ℝ) + 1) ≤ Real.log (((d * n : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    rw [abs_le]; constructor <;> linarith
  have hdiff_eq : Real.log ((cnt : ℝ) / (((d * n - 1)‼ : ℕ) : ℝ)) -
      ((n : ℝ) * coloringBethePhi d q + (n : ℝ) * coloringRatePhi (d := d) ρ Q) =
      (Real.log (n ! : ℝ) - st n) +
      (∑ a : Fin q, (Real.log ((d * vCount a)! : ℝ) - st (d * vCount a))) -
      (Real.log (((d * n - 1)‼ : ℕ) : ℝ) -
        (((d * n : ℕ) : ℝ) / 2 * Real.log ((d * n : ℕ) : ℝ) - ((d * n : ℕ) : ℝ) / 2)) -
      (∑ a : Fin q, (Real.log ((vCount a)! : ℝ) - st (vCount a))) -
      (∑ p ∈ strictUpperPairs q, (Real.log ((E p.1 p.2)! : ℝ) - st (E p.1 p.2))) := by
    rw [hlog_cnt, ← hlead_eq]; simp only [Finset.sum_sub_distrib]; ring
  set B := Real.log (((d * n : ℕ) : ℝ) + 1) + 2
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ Real.log (((d * n : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith [hS_pos])
    positivity
  have h1 : |Real.log (n ! : ℝ) - st n| ≤ B := hst_bd n (Nat.le_mul_of_pos_left n (by omega))
  have h2 : |∑ a : Fin q, (Real.log ((d * vCount a)! : ℝ) - st (d * vCount a))| ≤ (q : ℝ) * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ hst_bd (d * vCount a)
      (Nat.mul_le_mul_left d ((Finset.single_le_sum (f := vCount) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ a)).trans_eq hfeas.1))).trans (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  have h3 : |Real.log (((d * n - 1)‼ : ℕ) : ℝ) -
      (((d * n : ℕ) : ℝ) / 2 * Real.log ((d * n : ℕ) : ℝ) - ((d * n : ℕ) : ℝ) / 2)| ≤ B :=
    log_doubleFactorial_bounds hS (by nlinarith)
  have h4 : |∑ a : Fin q, (Real.log ((vCount a)! : ℝ) - st (vCount a))| ≤ (q : ℝ) * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ hst_bd (vCount a)
      (((Finset.single_le_sum (f := vCount) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans_eq
        hfeas.1).trans (Nat.le_mul_of_pos_left n (by omega)))).trans (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  have h5 : |∑ p ∈ strictUpperPairs q, (Real.log ((E p.1 p.2)! : ℝ) - st (E p.1 p.2))| ≤
      (q : ℝ) ^ 2 * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦ hst_bd (E p.1 p.2) (by
      have h1' : E p.1 p.2 ≤ d * vCount p.1 :=
        (Finset.single_le_sum (f := E p.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2)).trans_eq
          (hfeas.2.2.1 p.1)
      exact h1'.trans (Nat.mul_le_mul_left d ((Finset.single_le_sum (f := vCount)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.1)).trans_eq hfeas.1)))).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      have hcard : #(strictUpperPairs q) ≤ q * q :=
        (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin])
      exact_mod_cast hcard.trans_eq (sq q).symm))
  rw [hdiff_eq, abs_le]
  have ⟨h1l, h1u⟩ := abs_le.mp h1; have ⟨h2l, h2u⟩ := abs_le.mp h2
  have ⟨h3l, h3u⟩ := abs_le.mp h3; have ⟨h4l, h4u⟩ := abs_le.mp h4
  have ⟨h5l, h5u⟩ := abs_le.mp h5
  constructor <;> linarith

/-- Cardinality of `pairingFinset (RegHalfEdge d n)` equals `(d * n - 1)‼` when `Even (d * n)`. -/
theorem card_pairingFinset_regHalfEdge {d n : ℕ} (hS : Even (d * n)) :
    #(SimpleGraph.pairingFinset (RegHalfEdge d n)) = (d * n - 1)‼ := by
  have hcard : Fintype.card (RegHalfEdge d n) = 2 * (d * n / 2) := by
    rw [SimpleGraph.card_halfEdge]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n d]
    obtain ⟨k, hk⟩ := hS; omega
  simpa [show 2 * (d * n / 2) = d * n by obtain ⟨k, hk⟩ := hS; omega] using
    SimpleGraph.card_pairingFinset hcard

/-- Every proper pairing--coloring pair realizes a feasible proper profile with zero diagonal. -/
theorem isFeasibleProfile_of_proper {d n q : ℕ} {m : RegPairing d n} {σ : Fin n → Fin q}
    (hm : SimpleGraph.IsPairing m) (hprop : IsProperPairingColoring m σ) :
    IsFeasibleProfile n d q (spinProfile σ m).1 (spinProfile σ m).2 ∧
      ∀ a, (spinProfile σ m).2 a a = 0 := by
  have hdiag : ∀ a, (spinProfile σ m).2 a a = 0 := fun a ↦
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun h _ ⟨h1, h2⟩ ↦
      hprop h (h1.trans h2.symm))
  refine ⟨⟨?_, fun a b ↦ halfEdgeEdgeCount_symm hm σ a b, ?_,
      fun a ↦ by rw [hdiag a]; exact ⟨0, rfl⟩⟩, hdiag⟩
  · simp only [spinProfile, vertexSpinCount]
    rw [← Finset.card_eq_sum_card_fiberwise (f := σ) (fun _ _ ↦ Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · intro a; simp only [spinProfile, halfEdgeEdgeCount, vertexSpinCount]
    rw [show ∑ b : Fin q, #(Finset.univ.filter fun h : RegHalfEdge d n ↦
          σ h.1 = a ∧ σ (m h).1 = b) =
        #(Finset.univ.filter fun h : RegHalfEdge d n ↦ σ h.1 = a) by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun h : RegHalfEdge d n ↦ σ (m h).1)
        (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card (by ext h; simp),
      show (Finset.univ.filter fun h : RegHalfEdge d n ↦ σ h.1 = a) =
        (Finset.univ.filter fun v : Fin n ↦ σ v = a).sigma (fun _ ↦ Finset.univ) by
        ext ⟨v, k⟩; simp,
      Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin, mul_comm]

private lemma near_uniform_rate_lower {d q n : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hn : max (2 * q * q) (2 * q * q * (q * d + 2 * q) + 2) ≤ n)
    {v₀ : Fin q → ℕ} {E₀ : Fin q → Fin q → ℕ} (hfeas₀ : IsFeasibleProfile n d q v₀ E₀)
    (hdiag₀ : ∀ a, E₀ a a = 0)
    (hv₀ : ∀ a, |(v₀ a : ℝ) / (n : ℝ) - 1 / (q : ℝ)| ≤ 1 / (n : ℝ))
    (hE₀ : ∀ a b, a ≠ b →
      |(E₀ a b : ℝ) / ((d * n : ℕ) : ℝ) - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≤
        ((q * d + 2 * q : ℕ) : ℝ) / ((d * n : ℕ) : ℝ)) :
    let L_lip : ℝ := Real.log (2 * (q : ℝ) ^ 2) + 2
    let C_rate : ℝ := (d : ℝ) * (q : ℝ) * L_lip +
      (d : ℝ) * (q : ℝ) ^ 2 * L_lip * ((q * d + 2 * q : ℕ) : ℝ);
    -C_rate / (n : ℝ) ≤ coloringRatePhi (d := d)
      (fun a ↦ (v₀ a : ℝ) / (n : ℝ)) (fun a b ↦ (E₀ a b : ℝ) / ((d * n : ℕ) : ℝ)) := by
  intro L_lip C_rate
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hn2 : 2 ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hS_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have hL_pos : 0 < L_lip :=
    add_pos_of_nonneg_of_pos (Real.log_nonneg (by nlinarith)) (by norm_num)
  have hlip_xlogx (u v : ℝ) (hu : 1 / (2 * (q : ℝ) ^ 2) ≤ u) (hv : 1 / (2 * (q : ℝ) ^ 2) ≤ v)
      (hu1 : u ≤ 1) (hv1 : v ≤ 1) : |u * Real.log u - v * Real.log v| ≤ L_lip * |u - v| := by
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu
    have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv
    have hlog_bd (x : ℝ) (hx1 : 1 / (2 * (q : ℝ) ^ 2) ≤ x) (hx2 : x ≤ 1) :
        |Real.log x + 1| ≤ L_lip := by
      have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx1
      have hlo : -Real.log (2 * (q : ℝ) ^ 2) ≤ Real.log x := by
        rw [← Real.log_inv, ← one_div]; exact Real.log_le_log (by positivity) hx1
      have hhi : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hx2
      dsimp only [L_lip]; rw [abs_le]; constructor <;> linarith
    obtain ⟨hlo1, _⟩ := xlogx_step_bounds hv_pos (show 0 < v + (u - v) by linarith)
    obtain ⟨hlo2, _⟩ := xlogx_step_bounds hu_pos (show 0 < u + (v - u) by linarith)
    rw [show v + (u - v) = u by ring] at hlo1; rw [show u + (v - u) = v by ring] at hlo2
    have h1 : |((u - v) * (Real.log v + 1))| ≤ L_lip * |u - v| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hlog_bd v hv hv1) (abs_nonneg _)
    have h2 : |((v - u) * (Real.log u + 1))| ≤ L_lip * |u - v| := by
      rw [abs_mul, abs_sub_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hlog_bd u hu hu1) (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
  have hρ_lo (a : Fin q) : 1 / (2 * (q : ℝ) ^ 2) ≤ (v₀ a : ℝ) / (n : ℝ) ∧
      (v₀ a : ℝ) / (n : ℝ) ≤ 1 := by
    have h1 := (abs_le.mp (hv₀ a)).1
    have hn_big : 2 * (q : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : 2 * q ^ 2 ≤ n := by have := le_trans (le_max_left _ _) hn; nlinarith
      exact_mod_cast this
    have hinv : 1 / (n : ℝ) ≤ 1 / (2 * (q : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hn_big
    have hqq : 2 * (1 / (2 * (q : ℝ) ^ 2)) ≤ 1 / (q : ℝ) := by field_simp [hq0.ne']; nlinarith
    exact ⟨by linarith, (div_le_one hn_pos).mpr (by
      exact_mod_cast (Finset.single_le_sum (f := v₀) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ a)).trans_eq hfeas₀.1)⟩
  have hQ_lo (a b : Fin q) (hab : a ≠ b) :
      1 / (2 * (q : ℝ) ^ 2) ≤ (E₀ a b : ℝ) / ((d * n : ℕ) : ℝ) ∧
        (E₀ a b : ℝ) / ((d * n : ℕ) : ℝ) ≤ 1 := by
    have h1 := (abs_le.mp (hE₀ a b hab)).1
    have hbd_n : ((q * d + 2 * q : ℕ) : ℝ) / ((d * n : ℕ) : ℝ) ≤ 1 / (2 * (q : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hS_pos (by positivity), one_mul]
      have hn' : 2 * q * q * (q * d + 2 * q) ≤ n :=
        le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right _ _) hn)
      exact_mod_cast (by nlinarith : (q * d + 2 * q) * (2 * q ^ 2) ≤ d * n)
    have hqq : 1 / (2 * (q : ℝ) ^ 2) + 1 / (2 * (q : ℝ) ^ 2) ≤ 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
      rw [show 1 / (2 * (q : ℝ) ^ 2) + 1 / (2 * (q : ℝ) ^ 2) = 1 / ((q : ℝ) ^ 2) by ring]
      exact one_div_le_one_div_of_le (mul_pos hq0 hq1) (by nlinarith)
    exact ⟨by linarith, (div_le_one hS_pos).mpr (by
      exact_mod_cast ((Finset.single_le_sum (f := E₀ a) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ b)).trans_eq (hfeas₀.2.2.1 a)).trans (Nat.mul_le_mul_left d
        ((Finset.single_le_sum (f := v₀) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ a)).trans_eq hfeas₀.1)))⟩
  have hdiff_v : |∑ a : Fin q, ((v₀ a : ℝ) / (n : ℝ) * Real.log ((v₀ a : ℝ) / (n : ℝ)) -
      (1 / (q : ℝ)) * Real.log (1 / (q : ℝ)))| ≤ (q : ℝ) * L_lip / (n : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦
      (hlip_xlogx _ _ (hρ_lo a).1 (by field_simp [hq0.ne']; nlinarith) (hρ_lo a).2
        (div_le_one hq0 |>.mpr (by linarith))).trans
        (mul_le_mul_of_nonneg_left (hv₀ a) hL_pos.le)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring_nf; exact le_rfl
  have hdiff_e : |∑ a : Fin q, ∑ b : Fin q,
      ((E₀ a b : ℝ) / ((d * n : ℕ) : ℝ) * Real.log ((E₀ a b : ℝ) / ((d * n : ℕ) : ℝ)) -
        (if a = b then (0 : ℝ) else 1 / ((q : ℝ) * ((q : ℝ) - 1))) *
          Real.log (if a = b then 0 else 1 / ((q : ℝ) * ((q : ℝ) - 1))))| ≤
      (q : ℝ) ^ 2 * L_lip * ((q * d + 2 * q : ℕ) : ℝ) / ((d * n : ℕ) : ℝ) := by
    let B : ℝ := L_lip * (((q * d + 2 * q : ℕ) : ℝ) / ((d * n : ℕ) : ℝ))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ∑ _b : Fin q, B)
      fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ ↦ B)
        fun b _ ↦ ?_)).trans ?_)
    · by_cases hab : a = b
      · subst hab; rw [hdiag₀, Nat.cast_zero, zero_div, zero_mul, ite_eq_left rfl, zero_mul,
          sub_self, abs_zero]; dsimp only [B]; positivity
      · simp only [hab, ↓reduceIte]
        exact (hlip_xlogx _ _ (hQ_lo a b hab).1 (one_div_le_one_div_of_le (mul_pos hq0 hq1)
          (by nlinarith)) (hQ_lo a b hab).2 ((div_le_one (mul_pos hq0 hq1)).mpr
          (by nlinarith))).trans (mul_le_mul_of_nonneg_left (hE₀ a b hab) hL_pos.le)
    · simp only [B, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring_nf; exact le_rfl
  have hphi_sub : coloringRatePhi (d := d) (fun a ↦ (v₀ a : ℝ) / (n : ℝ))
        (fun a b ↦ (E₀ a b : ℝ) / ((d * n : ℕ) : ℝ)) =
      ((d : ℝ) - 1) * (∑ a : Fin q, ((v₀ a : ℝ) / (n : ℝ) * Real.log ((v₀ a : ℝ) / (n : ℝ)) -
        (1 / (q : ℝ)) * Real.log (1 / (q : ℝ)))) -
      ((d : ℝ) / 2) * (∑ a : Fin q, ∑ b : Fin q,
        ((E₀ a b : ℝ) / ((d * n : ℕ) : ℝ) * Real.log ((E₀ a b : ℝ) / ((d * n : ℕ) : ℝ)) -
          (if a = b then (0 : ℝ) else 1 / ((q : ℝ) * ((q : ℝ) - 1))) *
            Real.log (if a = b then 0 else 1 / ((q : ℝ) * ((q : ℝ) - 1))))) := by
    have h0 := coloringRatePhi_uniform (d := d) (by omega : 2 ≤ q)
    unfold coloringRatePhi at h0 ⊢; simp_rw [Finset.sum_sub_distrib]; linarith
  rw [hphi_sub]
  have hdn_div : ((d : ℝ) / 2) * ((q : ℝ) ^ 2 * L_lip * ((q * d + 2 * q : ℕ) : ℝ) /
      ((d * n : ℕ) : ℝ)) ≤ (d : ℝ) * (q : ℝ) ^ 2 * L_lip * ((q * d + 2 * q : ℕ) : ℝ) / (n : ℝ) := by
    have hnn_term : 0 ≤ (q : ℝ) ^ 2 * L_lip * ((q * d + 2 * q : ℕ) : ℝ) := by positivity
    rw [Nat.cast_mul]; field_simp [hd_pos.ne', hn_pos.ne']; nlinarith
  have hdv_div : ((d : ℝ) - 1) * ((q : ℝ) * L_lip / (n : ℝ)) ≤
      (d : ℝ) * (q : ℝ) * L_lip / (n : ℝ) := by
    rw [show (d : ℝ) * (q : ℝ) * L_lip / (n : ℝ) = (d : ℝ) * ((q : ℝ) * L_lip / (n : ℝ)) by ring]
    have : 0 ≤ (q : ℝ) * L_lip / (n : ℝ) := by positivity
    linarith
  have ha : -(((d : ℝ) - 1) * ((q : ℝ) * L_lip / (n : ℝ))) ≤
      ((d : ℝ) - 1) * ∑ a : Fin q, ((v₀ a : ℝ) / (n : ℝ) * Real.log ((v₀ a : ℝ) / (n : ℝ)) -
        1 / (q : ℝ) * Real.log (1 / (q : ℝ))) := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hdiff_v).1 (show 0 ≤ (d : ℝ) - 1 by linarith)
    linarith
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp hdiff_e).2 (show 0 ≤ (d : ℝ) / 2 by positivity)
  dsimp only [C_rate]; rw [neg_div, add_div]; linarith

/-- **First-moment asymptotic (`eq:hard-coloring-type-law`)**: for `d, q ≥ 3`,
`log 𝔼_{CM}[Z(m)] = n * φ_{d,q}(0) + O(log n)` along `admissibleFilter d`. -/
theorem log_expected_coloringCount_asymptotic {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q) :
    ∃ C > 0, ∀ᶠ n in admissibleFilter d,
      0 < ∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n ∧
      |Real.log (∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n) -
        (n : ℝ) * coloringBethePhi d q| ≤ C * Real.log (n : ℝ) + C := by
  set M_st : ℝ := 2 + 2 * (q : ℝ) + (q : ℝ) ^ 2
  set L_lip : ℝ := Real.log (2 * (q : ℝ) ^ 2) + 2
  have hL_pos : 0 < L_lip :=
    add_pos_of_nonneg_of_pos (Real.log_nonneg (by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith)) (by norm_num)
  have hlogd : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith)
  set C_rate : ℝ := (d : ℝ) * (q : ℝ) * L_lip +
    (d : ℝ) * (q : ℝ) ^ 2 * L_lip * ((q * d + 2 * q : ℕ) : ℝ)
  set C_tot : ℝ := M_st + (q : ℝ) + (q : ℝ) ^ 2 + M_st * (Real.log ((d : ℝ) + 1) + 2) +
    ((q : ℝ) + (q : ℝ) ^ 2) * Real.log ((d : ℝ) + 1) + C_rate + 1
  refine ⟨C_tot, by positivity, ?_⟩
  have hN0 : ∀ᶠ n in admissibleFilter d,
      max (2 * q * q) (2 * q * q * (q * d + 2 * q) + 2) ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop _)
  filter_upwards [hN0, Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall
    fun _ h ↦ h)] with n hn hadm
  have hS : Even (d * n) := hadm.2.2
  have hn2 : 2 ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_dn : Real.log (((d * n : ℕ) : ℝ) + 1) ≤ Real.log (n : ℝ) + Real.log ((d : ℝ) + 1) := by
    calc Real.log (((d * n : ℕ) : ℝ) + 1) ≤ Real.log (((d : ℝ) + 1) * (n : ℝ)) :=
          Real.log_le_log (by positivity) (by
            push_cast; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)])
      _ = Real.log (n : ℝ) + Real.log ((d : ℝ) + 1) := by
          rw [Real.log_mul (by positivity) hn_pos.ne']; ring
  have hEZ_eq : ∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n =
      ∑ τ ∈ properProfilesFinset d n q,
        (#((properPairingColoringsFinset d n q).filter fun p ↦ spinProfile p.2 p.1 = τ) : ℝ) /
          (((d * n - 1)‼ : ℕ) : ℝ) := by
    rw [integral_coloringCountPairing_cmMeasure, ← Finset.sum_div, ← Nat.cast_sum,
      ← Finset.card_eq_sum_card_fiberwise (t := properProfilesFinset d n q)
        (f := fun p : RegPairing d n × (Fin n → Fin q) ↦ spinProfile p.2 p.1)
        (fun p hp ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
    congr 1; exact_mod_cast card_pairingFinset_regHalfEdge hS
  obtain ⟨v₀, E₀, hfeas₀, hdiag₀, hv₀, hE₀⟩ := exists_near_uniform_proper_profile hd hq
    (le_trans (le_max_left _ _) hn) hS
  obtain ⟨hcnt₀_pos, hcnt₀_bd⟩ := log_profile_expected_bounds (by omega) (by omega) (by omega) hS
    hfeas₀ hdiag₀
  have hτ₀_mem : (v₀, E₀) ∈ properProfilesFinset d n q := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hcnt₀_pos
    exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hEZ_pos : 0 < ∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n := by
    rw [hEZ_eq]
    exact lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hcnt₀_pos)
      (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)))
      (Finset.single_le_sum (f := fun τ ↦
        (#((properPairingColoringsFinset d n q).filter fun p ↦ spinProfile p.2 p.1 = τ) : ℝ) /
          (((d * n - 1)‼ : ℕ) : ℝ)) (fun _ _ ↦ by positivity) hτ₀_mem)
  refine ⟨hEZ_pos, ?_⟩
  have hEZ_upper : Real.log (∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n) ≤
      (n : ℝ) * coloringBethePhi d q + M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2) +
        ((q : ℝ) + (q : ℝ) ^ 2) * Real.log (((d * n : ℕ) : ℝ) + 1) := by
    have hterm_le : ∀ τ ∈ properProfilesFinset d n q,
        (#((properPairingColoringsFinset d n q).filter fun p ↦ spinProfile p.2 p.1 = τ) : ℝ) /
          (((d * n - 1)‼ : ℕ) : ℝ) ≤
        Real.exp ((n : ℝ) * coloringBethePhi d q +
          M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2)) := fun τ hτ ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hτ
      obtain ⟨hfeas_τ, hdiag_τ⟩ := isFeasibleProfile_of_proper
        (SimpleGraph.mem_pairingFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (Finset.mem_filter.mp hp).2
      obtain ⟨hcp, hbd⟩ := log_profile_expected_bounds (by omega) (by omega) (by omega) hS
        hfeas_τ hdiag_τ
      have hrate_np : coloringRatePhi (d := d)
          (fun a ↦ ((spinProfile p.2 p.1).1 a : ℝ) / (n : ℝ))
          (fun a b ↦ ((spinProfile p.2 p.1).2 a b : ℝ) / ((d * n : ℕ) : ℝ)) ≤ 0 :=
        coloringRatePhi_nonpos (by omega) (fun _ ↦ by positivity)
          (by rw [← Finset.sum_div, ← Nat.cast_sum, hfeas_τ.1, div_self hn_pos.ne'])
          (fun _ _ ↦ by positivity) (fun a b ↦ by rw [hfeas_τ.2.1 a b])
          (fun a ↦ by simp [hdiag_τ a]) (fun a ↦ by
            rw [← Finset.sum_div, ← Nat.cast_sum, hfeas_τ.2.2.1 a]; push_cast
            field_simp [hd_pos.ne', hn_pos.ne'])
      rw [← Real.exp_log (div_pos (Nat.cast_pos.mpr hcp)
        (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)))]
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hbd).2])
    have hsum_le : ∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n ≤
        (#(properProfilesFinset d n q) : ℝ) *
          Real.exp ((n : ℝ) * coloringBethePhi d q +
            M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2)) := by
      rw [hEZ_eq]
      exact (Finset.sum_le_sum hterm_le).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard_le : (#(properProfilesFinset d n q) : ℝ) ≤
        (((d * n : ℕ) : ℝ) + 1) ^ (q + q * q) := by
      have h1 := card_properProfilesFinset_le d n q
      have h2 : (n + 1) ^ q * (d * n + 1) ^ (q * q) ≤ (d * n + 1) ^ (q + q * q) := by
        rw [pow_add]; exact Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_mul_of_pos_left n (by omega)) 1) q)
      exact_mod_cast h1.trans h2
    have hcard_pos : (0 : ℝ) < (#(properProfilesFinset d n q) : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(v₀, E₀), hτ₀_mem⟩)
    calc Real.log (∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n)
        ≤ Real.log ((#(properProfilesFinset d n q) : ℝ) *
            Real.exp ((n : ℝ) * coloringBethePhi d q +
              M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2))) := Real.log_le_log hEZ_pos hsum_le
      _ = Real.log (#(properProfilesFinset d n q) : ℝ) +
            ((n : ℝ) * coloringBethePhi d q + M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2)) := by
          rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ ((q : ℝ) + (q : ℝ) ^ 2) * Real.log (((d * n : ℕ) : ℝ) + 1) +
            ((n : ℝ) * coloringBethePhi d q + M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2)) := by
          gcongr
          calc Real.log (#(properProfilesFinset d n q) : ℝ)
              ≤ Real.log ((((d * n : ℕ) : ℝ) + 1) ^ (q + q * q)) :=
                Real.log_le_log hcard_pos hcard_le
            _ = ((q : ℝ) + (q : ℝ) ^ 2) * Real.log (((d * n : ℕ) : ℝ) + 1) := by
                rw [Real.log_pow]; push_cast; ring
      _ = _ := by ring
  have hrate₀_ge := near_uniform_rate_lower hd hq hn hfeas₀ hdiag₀ hv₀ hE₀
  have hEZ_lower : (n : ℝ) * coloringBethePhi d q - C_rate -
      M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2) ≤
      Real.log (∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n) := by
    have h1 : (#((properPairingColoringsFinset d n q).filter
          fun p ↦ spinProfile p.2 p.1 = (v₀, E₀)) : ℝ) / (((d * n - 1)‼ : ℕ) : ℝ) ≤
        ∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n := by
      rw [hEZ_eq]
      exact Finset.single_le_sum (f := fun τ ↦
        (#((properPairingColoringsFinset d n q).filter fun p ↦ spinProfile p.2 p.1 = τ) : ℝ) /
          (((d * n - 1)‼ : ℕ) : ℝ)) (fun _ _ ↦ by positivity) hτ₀_mem
    have hlog1 := Real.log_le_log (div_pos (Nat.cast_pos.mpr hcnt₀_pos)
      (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))) h1
    have hnr : -C_rate ≤ (n : ℝ) * coloringRatePhi (d := d) (fun a ↦ (v₀ a : ℝ) / (n : ℝ))
        (fun a b ↦ (E₀ a b : ℝ) / ((d * n : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hrate₀_ge hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    linarith [(abs_le.mp hcnt₀_bd).1]
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hM_nn : 0 ≤ M_st := by positivity
  have hq2_nn : 0 ≤ (q : ℝ) + (q : ℝ) ^ 2 := by positivity
  have hCrate_nn : 0 ≤ C_rate := by positivity
  have hM_le : M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2) ≤
      M_st * Real.log (n : ℝ) + M_st * (Real.log ((d : ℝ) + 1) + 2) := by
    have := mul_le_mul_of_nonneg_left (show Real.log (((d * n : ℕ) : ℝ) + 1) + 2 ≤
      Real.log (n : ℝ) + (Real.log ((d : ℝ) + 1) + 2) by linarith) hM_nn
    linarith
  have hq_le : ((q : ℝ) + (q : ℝ) ^ 2) * Real.log (((d * n : ℕ) : ℝ) + 1) ≤
      ((q : ℝ) + (q : ℝ) ^ 2) * Real.log (n : ℝ) +
        ((q : ℝ) + (q : ℝ) ^ 2) * Real.log ((d : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hlog_dn hq2_nn; linarith
  have hcoef1 : M_st + ((q : ℝ) + (q : ℝ) ^ 2) ≤ C_tot := by
    have h1 := mul_nonneg hM_nn (show 0 ≤ Real.log ((d : ℝ) + 1) + 2 by linarith)
    have h2 := mul_nonneg hq2_nn hlogd
    dsimp only [C_tot]; linarith
  have hcoef2 : (M_st + ((q : ℝ) + (q : ℝ) ^ 2)) * Real.log (n : ℝ) ≤ C_tot * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hcoef1 hlog_n_nn
  have hconst_le : M_st * (Real.log ((d : ℝ) + 1) + 2) +
      ((q : ℝ) + (q : ℝ) ^ 2) * Real.log ((d : ℝ) + 1) + C_rate ≤ C_tot := by
    dsimp only [C_tot]; linarith
  have hM_log_le : M_st * Real.log (n : ℝ) ≤ C_tot * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog_n_nn
  rw [abs_le]; constructor
  · linarith [mul_nonneg hq2_nn hlogd]
  · linarith

/-- Corollary of `log_expected_coloringCount_asymptotic`:
`(1 / n) * log 𝔼_{CM}[Z] → φ_{d,q}(0)` along `admissibleFilter d`. -/
theorem expected_coloringCount_log_tendsto {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        Real.log (∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n))
      (admissibleFilter d) (𝓝 (coloringBethePhi d q)) := by
  obtain ⟨C, hC, hasymp⟩ := log_expected_coloringCount_asymptotic hd hq
  have hzero : Tendsto (fun n : ℕ ↦ (C * Real.log (n : ℝ) + C) / (n : ℝ))
      (admissibleFilter d) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_neg_one, div_eq_mul_inv] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ ↦ C * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul C
    have h3 : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h23 : Tendsto (fun n : ℕ ↦ C * (Real.log (n : ℝ) / (n : ℝ)) + C / (n : ℝ))
        atTop (𝓝 0) := by simpa using h2.add h3
    exact (h23.congr fun n ↦ by ring).mono_left inf_le_left
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hasymp, hzero.eventually (Iio_mem_nhds hε),
    Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)] with n h1 h2 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, show (1 / (n : ℝ)) * Real.log _ - coloringBethePhi d q =
      (Real.log _ - (n : ℝ) * coloringBethePhi d q) / (n : ℝ) by field_simp [hn_pos.ne'],
    abs_div, abs_of_pos hn_pos]
  exact ((div_le_div_iff_of_pos_right hn_pos).mpr h1.2).trans_lt h2

private lemma neg_coloringRatePhi_le_M {d q n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n)
    {m : RegPairing d n} {σ : Fin n → Fin q}
    (hfeas : IsFeasibleProfile n d q (spinProfile σ m).1 (spinProfile σ m).2) :
    -coloringRatePhi (d := d) (fun a ↦ ((spinProfile σ m).1 a : ℝ) / (n : ℝ))
      (fun a b ↦ ((spinProfile σ m).2 a b : ℝ) / ((d * n : ℕ) : ℝ)) ≤
      ((d : ℝ) - 1) * (q : ℝ) + ((d : ℝ) / 2) * (q : ℝ) ^ 2 + |coloringBethePhi d q| + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxlog (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : -1 ≤ x * Real.log x ∧ x * Real.log x ≤ 0 := by
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)⟩
    by_cases h0 : x = 0; · simp [h0]
    have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog hpos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne'] at hm; linarith
  have hQ_le1 (a b : Fin q) : ((spinProfile σ m).2 a b : ℝ) / ((d * n : ℕ) : ℝ) ≤ 1 := by
    simpa [edgeColorFreq, spinProfile, Nat.cast_mul] using (edgeColorFreq_bounds m σ a b).2
  have hv_lo : -(q : ℝ) ≤ ∑ a : Fin q,
      ((spinProfile σ m).1 a : ℝ) / (n : ℝ) * Real.log (((spinProfile σ m).1 a : ℝ) / (n : ℝ)) := by
    calc -(q : ℝ) = ∑ _a : Fin q, (-1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun a _ ↦ (hxlog _ (by positivity) ((div_le_one hn_pos).mpr
          (by exact_mod_cast (Finset.single_le_sum (f := (spinProfile σ m).1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans_eq hfeas.1))).1
  have hq_hi : ∑ a : Fin q, ∑ b : Fin q,
      ((spinProfile σ m).2 a b : ℝ) / ((d * n : ℕ) : ℝ) *
        Real.log (((spinProfile σ m).2 a b : ℝ) / ((d * n : ℕ) : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦
      (hxlog _ (by positivity) (hQ_le1 a b)).2
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  unfold coloringRatePhi; dsimp only
  have h1 := mul_le_mul_of_nonneg_left hv_lo hd1
  have h2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (d : ℝ) / 2 by positivity) hq_hi
  have h3 : (0 : ℝ) ≤ ((d : ℝ) / 2) * (q : ℝ) ^ 2 := by positivity
  linarith [le_abs_self (coloringBethePhi d q), neg_le_abs (coloringBethePhi d q)]

/-- **Color-profile entropy bound (`eq:hard-coloring-type-entropy`)**: under `IsColorableWHP` and
`IsReplicaSymmetric`, `(1/n) * 𝔼_{ℙ_col}[-log ℚ̂_n(𝒯)] → 0` along `admissibleFilter d`. -/
theorem profile_neg_log_planted_tendsto_zero {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hcol : IsColorableWHP d q) (hrs : IsReplicaSymmetric (pottsKernel d q) d 0) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∫ p, (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)))
          ∂quenchedColoringMeasure d n q)
      (admissibleFilter d) (𝓝 0) := by
  obtain ⟨C₀, hC₀, hasymp⟩ := log_expected_coloringCount_asymptotic hd hq
  obtain ⟨cstar, hcstar, hcp⟩ := exists_simpleColorableProb_lower hd (by omega) hcol
  have hnn : ∀ᶠ n : ℕ in admissibleFilter d, 0 ≤ (1 / (n : ℝ)) *
      ∫ p, (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)))
        ∂quenchedColoringMeasure d n q := by
    filter_upwards [Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)]
      with n _
    rw [integral_quenchedColoringMeasure]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ ?_)
    by_cases hp : p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2
    · have hp_mem : p ∈ properPairingColoringsFinset d n q := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).1,
          Finset.mem_univ _⟩, hp.2⟩
      have hprob_le : plantedProfileProb d n q (spinProfile p.2 p.1) ≤ 1 := by
        unfold plantedProfileProb
        calc _ ≤ ∑ r : RegPairing d n × (Fin n → Fin q), plantedColoringPairingPMF d n q r :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦
                plantedColoringPairingPMF_nonneg d n q r
          _ = 1 := sum_plantedColoringPairingPMF ⟨p, hp_mem⟩
      have hprob_pos : 0 < plantedProfileProb d n q (spinProfile p.2 p.1) := by
        unfold plantedProfileProb
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun r _ ↦
          plantedColoringPairingPMF_nonneg d n q r) (Finset.mem_filter.mpr ⟨hp_mem, rfl⟩))
        simp only [plantedColoringPairingPMF, hp_mem, ↓reduceIte]
        exact one_div_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, hp_mem⟩))
      exact mul_nonneg (quenchedColoringPMF_nonneg d n q p)
        (neg_nonneg.mpr (Real.log_nonpos hprob_pos.le hprob_le))
    · simp [quenchedColoringPMF, hp]
  rw [Metric.tendsto_nhds]; intro ε hε
  let M_rate : ℝ := ((d : ℝ) - 1) * (q : ℝ) + ((d : ℝ) / 2) * (q : ℝ) ^ 2 +
    |coloringBethePhi d q| + 1
  have hM_pos : 0 < M_rate := by
    have : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    positivity
  let Uq : Fin q → ℝ := fun _ ↦ 1 / (q : ℝ)
  let P₀ : Fin q → Fin q → ℝ := fun a b ↦ if a = b then 0 else 1 / ((q : ℝ) * ((q : ℝ) - 1))
  have hnhds : ∀ᶠ x : (Fin q → ℝ) × (Fin q → Fin q → ℝ) in 𝓝 (Uq, P₀),
      |coloringRatePhi (d := d) x.1 x.2| < ε / 3 := by
    have h0 : coloringRatePhi (d := d) Uq P₀ = 0 := coloringRatePhi_uniform (by omega)
    have ht := ((coloringRatePhi_continuous d q).continuousAt (x := (Uq, P₀))).tendsto
    rw [h0] at ht
    exact ht.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < ε / 3)) |>.mono fun x hx ↦ by
      simpa [Real.dist_eq] using hx
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hδ_ball⟩ := hnhds
  have hedg := (hard_coloring_edge_type hd hq hcol hrs (δ / 2) (half_pos hδ)).eventually
    (Iio_mem_nhds (div_pos (show 0 < ε / 3 by linarith) hM_pos))
  set M_st : ℝ := 2 + 2 * (q : ℝ) + (q : ℝ) ^ 2
  have herr_small : ∀ᶠ n : ℕ in admissibleFilter d,
      (C₀ * Real.log (n : ℝ) + C₀ + M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2)) / (n : ℝ) <
        ε / 3 := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_neg_one, div_eq_mul_inv] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ ↦ ((C₀ + M_st) * (Real.log (n : ℝ) / (n : ℝ)) +
        (C₀ + M_st * (Real.log ((d : ℝ) + 1) + 2)) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using ((h1.comp tendsto_natCast_atTop_atTop).const_mul (C₀ + M_st)).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [(h2.mono_left inf_le_left).eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)),
      Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)] with n hn_lim hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_dn : Real.log (((d * n : ℕ) : ℝ) + 1) ≤
        Real.log (n : ℝ) + Real.log ((d : ℝ) + 1) := by
      calc Real.log (((d * n : ℕ) : ℝ) + 1) ≤ Real.log (((d : ℝ) + 1) * (n : ℝ)) :=
            Real.log_le_log (by positivity) (by
              push_cast; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1])
        _ = Real.log (n : ℝ) + Real.log ((d : ℝ) + 1) := by
            rw [Real.log_mul (by positivity) hn_pos.ne']; ring
    refine lt_of_le_of_lt ?_ hn_lim
    rw [show (C₀ + M_st) * (Real.log (n : ℝ) / (n : ℝ)) +
        (C₀ + M_st * (Real.log ((d : ℝ) + 1) + 2)) / (n : ℝ) =
        (C₀ * Real.log (n : ℝ) + C₀ +
          M_st * (Real.log (n : ℝ) + Real.log ((d : ℝ) + 1) + 2)) / (n : ℝ) by
      field_simp [hn_pos.ne']; ring]
    gcongr
  filter_upwards [hnn, hasymp, hcp, hedg, herr_small,
    Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1),
    Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)]
    with n hnn_n has_n hcn hedg_n herr_n hn1 hadm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
    have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
        (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
      lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
    by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
  let badSet : Set (RegPairing d n × (Fin n → Fin q)) :=
    {p | (∃ a : Fin q, |(vertexSpinCount p.2 a : ℝ) / (n : ℝ) - 1 / (q : ℝ)| ≥ δ / 2) ∨
      (∃ a b : Fin q, a ≠ b ∧
        |edgeColorFreq p.1 p.2 a b - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≥ δ / 2)}
  classical
  have hpt_bd (p : RegPairing d n × (Fin n → Fin q))
      (hp : p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2) :
      -Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)) / (n : ℝ) ≤
        (if p ∈ badSet then M_rate else ε / 3) +
          (C₀ * Real.log (n : ℝ) + C₀ +
            M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2)) / (n : ℝ) := by
    obtain ⟨hfeas_p, hdiag_p⟩ := isFeasibleProfile_of_proper
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).2.isPairing hp.2
    obtain ⟨hcp, hbd⟩ := log_profile_expected_bounds (by omega) (by omega) hn1 hadm.2.2 hfeas_p
      hdiag_p
    have hprob_eq : plantedProfileProb d n q (spinProfile p.2 p.1) =
        ((#((properPairingColoringsFinset d n q).filter fun r ↦
            spinProfile r.2 r.1 = spinProfile p.2 p.1) : ℝ) / (((d * n - 1)‼ : ℕ) : ℝ)) /
          (∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n) := by
      unfold plantedProfileProb
      rw [Finset.sum_congr (g := fun _ ↦ 1 / (#(properPairingColoringsFinset d n q) : ℝ)) rfl
          fun r hr ↦ by simp only [plantedColoringPairingPMF, (Finset.mem_filter.mp hr).1,
            ↓reduceIte],
        Finset.sum_const, nsmul_eq_mul, mul_one_div, integral_coloringCountPairing_cmMeasure]
      have hcardP : (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) =
          (((d * n - 1)‼ : ℕ) : ℝ) := by exact_mod_cast card_pairingFinset_regHalfEdge hadm.2.2
      rw [hcardP]
      have hprop_ne : (#(properPairingColoringsFinset d n q) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
        (properPairingColoringsFinset_nonempty_of_simpleColorable hne).card_pos.ne'
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos _)), hprop_ne]
    have hneg_log : -Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)) ≤
        -(n : ℝ) * coloringRatePhi (d := d) (fun a ↦ ((spinProfile p.2 p.1).1 a : ℝ) / (n : ℝ))
          (fun a b ↦ ((spinProfile p.2 p.1).2 a b : ℝ) / ((d * n : ℕ) : ℝ)) +
          C₀ * Real.log (n : ℝ) + C₀ + M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2) := by
      rw [hprob_eq, Real.log_div (div_pos (Nat.cast_pos.mpr hcp)
        (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))).ne' has_n.1.ne']
      linarith [(abs_le.mp has_n.2).2, (abs_le.mp hbd).1]
    have hrate_bd : -coloringRatePhi (d := d) (fun a ↦ ((spinProfile p.2 p.1).1 a : ℝ) / (n : ℝ))
        (fun a b ↦ ((spinProfile p.2 p.1).2 a b : ℝ) / ((d * n : ℕ) : ℝ)) ≤
        if p ∈ badSet then M_rate else ε / 3 := by
      by_cases hbad : p ∈ badSet
      · rw [ite_eq_left hbad]; exact neg_coloringRatePhi_le_M hd hn1 hfeas_p
      · rw [ite_eq_right hbad]
        have hdist_lt : dist (fun a ↦ ((spinProfile p.2 p.1).1 a : ℝ) / (n : ℝ),
            fun a b ↦ ((spinProfile p.2 p.1).2 a b : ℝ) / ((d * n : ℕ) : ℝ)) (Uq, P₀) < δ := by
          simp only [badSet, Set.mem_ofPred_eq, not_or, not_exists, not_le, not_and] at hbad
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · rw [dist_pi_lt_iff hδ]; intro a
            rw [Real.dist_eq]; exact lt_trans (hbad.1 a) (half_lt_self hδ)
          · rw [dist_pi_lt_iff hδ]; intro a; rw [dist_pi_lt_iff hδ]; intro b
            by_cases hab : a = b
            · subst hab; simp [P₀, hdiag_p a, hδ]
            · simp only [P₀, hab, ↓reduceIte, Real.dist_eq]
              exact lt_trans (hbad.2 a b hab) (half_lt_self hδ)
        exact (neg_le_abs _).trans (le_of_lt (hδ_ball hdist_lt))
    rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
    have := mul_le_mul_of_nonneg_left hrate_bd hn_pos.le
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_n]
  have hsum_bd : (1 / (n : ℝ)) * ∫ p, (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)))
        ∂quenchedColoringMeasure d n q ≤
      M_rate * (quenchedColoringMeasure d n q).real badSet + ε / 3 +
        (C₀ * Real.log (n : ℝ) + C₀ + M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2)) / (n : ℝ) := by
    rw [integral_quenchedColoringMeasure, Finset.mul_sum]
    have hle1 : ∑ p, (1 / (n : ℝ)) * (quenchedColoringPMF d n q p *
          (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)))) ≤
        ∑ p, quenchedColoringPMF d n q p * ((if p ∈ badSet then M_rate else ε / 3) +
          (C₀ * Real.log (n : ℝ) + C₀ +
            M_st * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2)) / (n : ℝ)) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hp : p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2
      · rw [show (1 / (n : ℝ)) * (quenchedColoringPMF d n q p *
            (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)))) =
            quenchedColoringPMF d n q p *
              (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)) / (n : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left (hpt_bd p hp) (quenchedColoringPMF_nonneg d n q p)
      · simp [quenchedColoringPMF, hp]
    refine hle1.trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_quenchedColoringPMF hne, one_mul]
    gcongr
    have hsplit : ∑ p, quenchedColoringPMF d n q p * (if p ∈ badSet then M_rate else ε / 3) ≤
        M_rate * (∑ p ∈ Finset.univ.filter (· ∈ badSet), quenchedColoringPMF d n q p) + ε / 3 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ badSet)]
      have h1 : ∑ p ∈ Finset.univ.filter (· ∈ badSet),
            quenchedColoringPMF d n q p * (if p ∈ badSet then M_rate else ε / 3) =
          M_rate * ∑ p ∈ Finset.univ.filter (· ∈ badSet), quenchedColoringPMF d n q p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp ↦ by
          simp [(Finset.mem_filter.mp hp).2, mul_comm]
      have h2 : ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ p ∈ badSet),
            quenchedColoringPMF d n q p * (if p ∈ badSet then M_rate else ε / 3) ≤ ε / 3 := by
        calc _ = ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ p ∈ badSet),
                  quenchedColoringPMF d n q p * (ε / 3) :=
                Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
          _ = (∑ p ∈ Finset.univ.filter (fun p ↦ ¬ p ∈ badSet),
                quenchedColoringPMF d n q p) * (ε / 3) := (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ p, quenchedColoringPMF d n q p) * (ε / 3) :=
              mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _) fun p _ _ ↦ quenchedColoringPMF_nonneg d n q p)
                (by positivity)
          _ = ε / 3 := by rw [sum_quenchedColoringPMF hne, one_mul]
      linarith
    rwa [← quenchedColoringMeasure_real badSet] at hsplit
  have hM_bad : M_rate * (quenchedColoringMeasure d n q).real badSet < ε / 3 := by
    have := (lt_div_iff₀ hM_pos).mp hedg_n; linarith
  linarith

end ProfileEntropy

end Papers.arxiv_2610_40510

