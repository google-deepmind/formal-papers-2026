module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Manji-Jung, "The real roots of the
   Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France",
   arXiv:2612.15830 (v1), https://arxiv.org/abs/2612.15830. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2612_15830.Chebyshev
public import Papers.arxiv_2612_15830.Common
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Positive `y` (Section 4)

* `u_identity`: if `s² = 2` and `s u² + (y + 3) u + s = 0`, then
  `u^n (u² - 1) P_n(y) = s^n ((1 + s u)^{n+2} - u^n (u + s)^{n+2})`.
* `lemma6_odd`, `lemma6_even`, `lemma6_simple`, `lemma6`: Lemma 6.

The paper parametrizes `y > 0` by the dominant characteristic root `ρ₁ ∈ (1, 2)`; we use the
equivalent parameter `v ∈ (0, 1/√2)` with `√2 v² - (y + 3) v + √2 = 0`. See README.md.
-/

public section

namespace Papers.arxiv_2612_15830

open Polynomial Filter Topology

/-- The real polynomial `P_n` is nonzero. -/
lemma PR_ne_zero (n : ℕ) : PR n ≠ 0 := by
  intro h
  have h0 := eval_PR_at_zero n
  rw [h, eval_zero] at h0
  exact zero_ne_one h0

/-- A closed form for `P_n(y)` along the conic `s u² + (y + 3) u + s = 0`. -/
lemma u_identity {y s u : ℝ} (hs : s ^ 2 = 2) (hu : y * u = -3 * u - s * (u ^ 2 + 1))
    (n : ℕ) :
    u ^ n * (u ^ 2 - 1) * (PR n).eval y =
      s ^ n * ((1 + s * u) ^ (n + 2) - u ^ n * (u + s) ^ (n + 2)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [eval_PR_zero]
    linear_combination (-(u ^ 2 - 1)) * hs
  | one =>
    rw [eval_PR_one]
    linear_combination (u ^ 2 - 1) * hu + (-u * (s ^ 2 - 1) * (u ^ 2 - 1)) * hs
  | more n ih0 ih1 =>
    rw [eval_PR_rec]
    linear_combination u * (1 - y) * ih1 + 2 * y * u ^ 2 * ih0
      + s ^ n * (1 + s * u) ^ (n + 2) * ((-s ^ 2 * u - s + 2 * u) * hu
          + (-u * (s ^ 2 * u - s * u ^ 2 + s - 3 * u)) * hs)
      - s ^ n * u ^ n * (u + s) ^ (n + 2) * ((-u * (s ^ 2 + s * u - 2)) * hu
          + (-u * (s ^ 2 * u + s * u ^ 2 - s - 3 * u)) * hs)

/-- The parameter relation `y (-v) = 3 v - √2 (v² + 1)`. -/
def vRel (y v : ℝ) : Prop := y * (-v) = -3 * (-v) - √2 * ((-v) ^ 2 + 1)

/-- Every `y > 0` has a parameter `v ∈ (0, 1/√2)`. -/
lemma exists_v {y : ℝ} (hy : 0 < y) : ∃ v, 0 < v ∧ √2 * v < 1 ∧ vRel y v := by
  have hs := sqrt_two_sq
  have hs0 : 0 < √2 := by positivity
  set r := √((y + 3) ^ 2 - 8) with hr_def
  have hr : r ^ 2 = (y + 3) ^ 2 - 8 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hra : r < y + 3 := by nlinarith
  have hr1 : y + 1 < r := by nlinarith
  refine ⟨(y + 3 - r) * √2 / 4, by positivity, by nlinarith, ?_⟩
  unfold vRel
  linear_combination (√2 * (y + 3 - r) ^ 2 / 16) * hs + (√2 / 8) * hr

/-- `y` is determined by its parameter `v ≠ 0`. -/
lemma vRel_unique {y₁ y₂ v : ℝ} (hv : v ≠ 0) (h₁ : vRel y₁ v) (h₂ : vRel y₂ v) : y₁ = y₂ := by
  unfold vRel at h₁ h₂
  have h : (y₁ - y₂) * v = 0 := by linear_combination -h₁ + h₂
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · exact absurd h hv

/-- The function whose zeros on `(0, 1/√2)` are the positive roots, for `n` even. -/
noncomputable def H (n : ℕ) (v : ℝ) : ℝ :=
  (1 - √2 * v) ^ (n + 2) - v ^ n * (√2 - v) ^ (n + 2)

lemma identity_even {n : ℕ} (hn : Even n) {y v : ℝ} (h : vRel y v) :
    v ^ n * (v ^ 2 - 1) * (PR n).eval y = √2 ^ n * H n v := by
  have := u_identity sqrt_two_sq h n
  rw [hn.neg_pow, neg_sq] at this
  rw [H, this]
  ring

lemma identity_odd {n : ℕ} (hn : Odd n) {y v : ℝ} (h : vRel y v) :
    -(v ^ n * (v ^ 2 - 1) * (PR n).eval y) =
      √2 ^ n * ((1 - √2 * v) ^ (n + 2) + v ^ n * (√2 - v) ^ (n + 2)) := by
  have := u_identity sqrt_two_sq h n
  rw [hn.neg_pow, neg_sq] at this
  linear_combination this

/-- **Lemma 6, odd case.** For odd `n`, `P_n` has no root `y > 0`. -/
theorem lemma6_odd (n : ℕ) (hn : Odd n) (y : ℝ) (hy : 0 < y) : ¬ (PR n).IsRoot y := by
  intro hroot
  obtain ⟨v, hv0, hv1, hrel⟩ := exists_v hy
  have h := identity_odd hn hrel
  rw [hroot.eq_zero, mul_zero, neg_zero] at h
  have hs0 : 0 < √2 := by positivity
  have h1 : 0 < 1 - √2 * v := by linarith
  have h2 : 0 < √2 - v := by nlinarith [one_lt_sqrt_two]
  have : 0 < √2 ^ n * ((1 - √2 * v) ^ (n + 2) + v ^ n * (√2 - v) ^ (n + 2)) := by positivity
  linarith

/-- Two zeros of `H n` in `(0, 1/√2)` coincide (strict monotonicity of the ratio). -/
lemma H_zero_lt {n : ℕ} {v₁ v₂ : ℝ} (h1 : 0 < v₁) (h12 : v₁ < v₂) (h2 : √2 * v₂ < 1)
    (hH1 : H n v₁ = 0) (hH2 : H n v₂ = 0) : False := by
  have hs := sqrt_two_sq
  have hs1 := one_lt_sqrt_two
  unfold H at hH1 hH2
  have ha2 : 0 < 1 - √2 * v₂ := by linarith
  have hb1 : 0 < √2 - v₁ := by nlinarith
  have hb2 : 0 < √2 - v₂ := by nlinarith
  have hcross : (1 - √2 * v₂) * (√2 - v₁) < (1 - √2 * v₁) * (√2 - v₂) := by nlinarith
  have hpow := pow_lt_pow_left₀ hcross (by positivity) (n := n + 2) (by omega)
  rw [mul_pow, mul_pow, sub_eq_zero.mp hH1, sub_eq_zero.mp hH2] at hpow
  have hX : 0 < (√2 - v₁) ^ (n + 2) * (√2 - v₂) ^ (n + 2) := by positivity
  have hle : v₁ ^ n ≤ v₂ ^ n := pow_le_pow_left₀ h1.le h12.le n
  nlinarith

lemma H_continuous (n : ℕ) : Continuous (H n) := by
  unfold H
  fun_prop

/-- `H n` has a zero in `(0, 1/√2)` for `n ≥ 1`. -/
lemma exists_H_zero {n : ℕ} (hn : 1 ≤ n) : ∃ v, 0 < v ∧ √2 * v < 1 ∧ H n v = 0 := by
  have hs := sqrt_two_sq
  have hs0 : 0 < √2 := by positivity
  have h0 : H n 0 = 1 := by
    rw [H, mul_zero, sub_zero, one_pow, zero_pow (by omega), zero_mul, sub_zero]
  have hhalf : H n (√2 / 2) < 0 := by
    have e : 1 - √2 * (√2 / 2) = 0 := by linear_combination (-1 / 2 : ℝ) * hs
    rw [H, e, zero_pow (by omega), zero_sub, neg_lt_zero]
    have : 0 < √2 - √2 / 2 := by linarith
    positivity
  obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := intermediate_value_Ioo' (by positivity : (0 : ℝ) ≤ √2 / 2)
    (H_continuous n).continuousOn (show (0 : ℝ) ∈ Set.Ioo (H n (√2 / 2)) (H n 0) by
      rw [h0]
      exact ⟨hhalf, one_pos⟩)
  exact ⟨v, hv0, by nlinarith, hv⟩

/-- The value of `y` with parameter `v`. -/
noncomputable def yOf (v : ℝ) : ℝ := (√2 * (v ^ 2 + 1) - 3 * v) / v

lemma vRel_yOf {v : ℝ} (hv : v ≠ 0) : vRel (yOf v) v := by
  unfold vRel yOf
  field_simp
  ring

lemma yOf_pos {v : ℝ} (hv0 : 0 < v) (hv1 : √2 * v < 1) : 0 < yOf v := by
  have hs := sqrt_two_sq
  have hs0 : 0 < √2 := by positivity
  have h1 : 0 < √2 / 2 - v := by nlinarith
  have h2 : 0 < √2 - v := by nlinarith [one_lt_sqrt_two]
  have hprod : 0 < √2 * ((√2 / 2 - v) * (√2 - v)) := by positivity
  have hnum : 0 < √2 * (v ^ 2 + 1) - 3 * v := by
    have e : √2 * (v ^ 2 + 1) - 3 * v = √2 * ((√2 / 2 - v) * (√2 - v)) := by
      linear_combination (3 * v / 2 - √2 / 2) * hs
    rw [e]
    exact hprod
  exact div_pos hnum hv0

lemma v_sq_sub_one_ne {v : ℝ} (hv0 : 0 < v) (hv1 : √2 * v < 1) : v ^ 2 - 1 ≠ 0 := by
  have hs1 := one_lt_sqrt_two
  have : v < 1 := by nlinarith
  nlinarith

/-- **Lemma 6, even case (existence and uniqueness).** For even `n ≥ 2`, `P_n` has exactly one
root `y > 0`. -/
theorem lemma6_even (n : ℕ) (hn2 : 2 ≤ n) (hn : Even n) : ∃! y : ℝ, 0 < y ∧ (PR n).IsRoot y := by
  obtain ⟨v, hv0, hv1, hH⟩ := exists_H_zero (by omega : 1 ≤ n)
  refine ⟨yOf v, ⟨yOf_pos hv0 hv1, ?_⟩, ?_⟩
  · have h := identity_even hn (vRel_yOf hv0.ne')
    rw [hH, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (pow_ne_zero _ hv0.ne') (v_sq_sub_one_ne hv0 hv1))
  · rintro y ⟨hy, hroot⟩
    obtain ⟨w, hw0, hw1, hrel⟩ := exists_v hy
    have h := identity_even hn hrel
    rw [hroot.eq_zero, mul_zero] at h
    have hHw : H n w = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by positivity))
    have hwv : w = v := by
      rcases lt_trichotomy w v with hlt | heq | hgt
      · exact (H_zero_lt hw0 hlt hv1 hHw hH).elim
      · exact heq
      · exact (H_zero_lt hv0 hgt hw1 hH hHw).elim
    subst hwv
    exact vRel_unique hw0.ne' hrel (vRel_yOf hw0.ne')

/-- The derivative of `H n` at a zero in `(0, 1/√2)` is nonzero (here `n = k + 1`). -/
lemma H_hasDerivAt_ne {k : ℕ} {v : ℝ} (hv0 : 0 < v) (hv1 : √2 * v < 1) (hH : H (k + 1) v = 0) :
    ∃ D, HasDerivAt (H (k + 1)) D v ∧ D ≠ 0 := by
  have hs := sqrt_two_sq
  have h1 := (((hasDerivAt_id' v).const_mul √2).const_sub 1).pow (k + 1 + 2)
  have h2 := (hasDerivAt_pow (k + 1) v).mul (((hasDerivAt_id' v).const_sub √2).pow (k + 1 + 2))
  refine ⟨_, by unfold H; exact h1.sub h2, ?_⟩
  rw [show k + 1 + 2 - 1 = k + 2 by omega, show k + 1 - 1 = k by omega]
  push_cast
  unfold H at hH
  have hroot : (1 - √2 * v) ^ (k + 3) = v ^ (k + 1) * (√2 - v) ^ (k + 3) := by
    linear_combination hH
  have ha : 0 < 1 - √2 * v := by linarith
  have hb : 0 < √2 - v := by nlinarith [one_lt_sqrt_two]
  have key : (1 - √2 * v) * ((k + 1 + 2) * (1 - √2 * v) ^ (k + 2) * -(√2 * 1) -
      ((k + 1) * v ^ k * (√2 - v) ^ (k + 1 + 2) +
        v ^ (k + 1) * ((k + 1 + 2) * (√2 - v) ^ (k + 2) * -1))) =
      -((k + 3) * v ^ (k + 1) * (√2 - v) ^ (k + 2)) -
        (k + 1) * v ^ k * (1 - √2 * v) * (√2 - v) ^ (k + 3) := by
    linear_combination (-(k + 3) * √2) * hroot - (k + 3) * v ^ (k + 1) * (√2 - v) ^ (k + 2) * hs
  intro hD
  rw [Pi.pow_apply] at hD
  rw [hD, mul_zero] at key
  have : 0 < (k + 3) * v ^ (k + 1) * (√2 - v) ^ (k + 2) +
      (k + 1) * v ^ k * (1 - √2 * v) * (√2 - v) ^ (k + 3) := by positivity
  linarith

/-- **Lemma 6, simplicity.** For even `n ≥ 2`, the positive root of `P_n` is simple. -/
theorem lemma6_simple (n : ℕ) (hn2 : 2 ≤ n) (hn : Even n) (y : ℝ) (hy : 0 < y)
    (hroot : (PR n).IsRoot y) : (PR n).rootMultiplicity y = 1 := by
  refine rootMultiplicity_eq_one (PR_ne_zero n) hroot ?_
  obtain ⟨v, hv0, hv1, hrel⟩ := exists_v hy
  have hyv : y = yOf v := vRel_unique hv0.ne' hrel (vRel_yOf hv0.ne')
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := identity_even hn hrel
  rw [hroot.eq_zero, mul_zero] at h
  have hHv : H (k + 1) v = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by positivity))
  obtain ⟨D, hD, hD0⟩ := H_hasDerivAt_ne hv0 hv1 hHv
  have hy' : HasDerivAt yOf _ v :=
    ((((hasDerivAt_pow 2 v).add_const 1).const_mul √2).sub
      ((hasDerivAt_id' v).const_mul 3)).div (hasDerivAt_id' v) hv0.ne'
  have hm := (hasDerivAt_pow (k + 1) v).mul ((hasDerivAt_pow 2 v).sub_const 1)
  rw [hyv]
  refine derivative_eval_ne_zero_of_param (F := fun w => √2 ^ (k + 1) * H (k + 1) w) ?_ hy' hm
    (hD.const_mul _) (hyv ▸ hroot.eq_zero) (mul_ne_zero (by positivity) hD0)
  filter_upwards [lt_mem_nhds hv0] with w hw
  rw [mul_comm]
  exact identity_even hn (vRel_yOf hw.ne')

/-- **Lemma 6.** For `y > 0`, `P_n` has exactly one root, which is simple, if `n ≥ 2` is even,
and no root if `n` is odd. -/
theorem lemma6 (n : ℕ) :
    (2 ≤ n → Even n → (∃! y : ℝ, 0 < y ∧ (PR n).IsRoot y) ∧
      ∀ y : ℝ, 0 < y → (PR n).IsRoot y → (PR n).rootMultiplicity y = 1) ∧
    (Odd n → ∀ y : ℝ, 0 < y → ¬ (PR n).IsRoot y) :=
  ⟨fun hn2 hn => ⟨lemma6_even n hn2 hn, lemma6_simple n hn2 hn⟩, lemma6_odd n⟩

end Papers.arxiv_2612_15830
