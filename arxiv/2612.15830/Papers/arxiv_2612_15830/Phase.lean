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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Int.Interval

/-!
# The phase on `(L, R)` (Section 3)

We parametrize `(L, R)` by `y(φ) = -3 - 2√2 cos φ`, `φ ∈ (0, π)`, so that `φ = 3π/4` is `y = -1`.
With `ρ(φ) = √(3 + 2√2 cos φ) > 0` and `α(φ) = arctan(sin φ / (√2 + cos φ))` we prove
`P_n(y(φ)) sin φ = √2^n ρ^{n+2} sin Ψ_n(φ)`, where `Ψ_n(φ) = φ - (n + 2) α(φ)` is the phase,
`Ψ_n' = (1 - n (1 + √2 cos φ))/(3 + 2√2 cos φ)`. Hence `Ψ_n` decreases on `[0, φ*]` and increases
on `[φ*, π]`, with `Ψ_n(0) = 0`, `Ψ_n(3π/4) = (1 - n)π/4`, `Ψ_n(π) = π` and
`-nπ/4 < Ψ_n(φ*) < (1 - n)π/4`. Counting the multiples of `π` gives the counts of Theorem 1 on
`(L, -1)`, at `-1` and on `(-1, R)`, and the roots there are simple.

This replaces the two-branch analysis of Lemmas 4 and 5 of the paper by an equivalent single
phase function; see README.md.
-/

public section

namespace Papers.arxiv_2612_15830

open Polynomial Real

/-- The parametrization `y(φ) = -3 - 2√2 cos φ`. -/
noncomputable def yP (φ : ℝ) : ℝ := -3 - 2 * √2 * cos φ

/-- `g(φ) = sin φ / (√2 + cos φ)`. -/
noncomputable def gP (φ : ℝ) : ℝ := sin φ / (√2 + cos φ)

/-- `α(φ) = arctan g(φ)`. -/
noncomputable def alphaP (φ : ℝ) : ℝ := arctan (gP φ)

/-- `ρ(φ) = √(3 + 2√2 cos φ)`. -/
noncomputable def rhoP (φ : ℝ) : ℝ := √(3 + 2 * √2 * cos φ)

/-- The phase `Ψ_n(φ) = φ - (n + 2) α(φ)`. -/
noncomputable def Psi (n : ℕ) (φ : ℝ) : ℝ := φ - ((n : ℝ) + 2) * alphaP φ

/-- `A_k(φ) = ρ^k sin(φ - k α)`. -/
noncomputable def Aq (k : ℕ) (φ : ℝ) : ℝ := rhoP φ ^ k * sin (φ - k * alphaP φ)

/-- `B_k(φ) = ρ^k cos(φ - k α)`. -/
noncomputable def Bq (k : ℕ) (φ : ℝ) : ℝ := rhoP φ ^ k * cos (φ - k * alphaP φ)

lemma sqrt_two_add_cos_pos (φ : ℝ) : 0 < √2 + cos φ := by
  linarith [neg_one_le_cos φ, one_lt_sqrt_two]

lemma three_add_cos_pos (φ : ℝ) : 0 < 3 + 2 * √2 * cos φ := by
  have h : 0 ≤ (cos φ + 1) * √2 := mul_nonneg (by linarith [neg_one_le_cos φ]) (sqrt_nonneg 2)
  linarith [sqrt_two_lt_three_halves]

lemma rhoP_pos (φ : ℝ) : 0 < rhoP φ := sqrt_pos.mpr (three_add_cos_pos φ)

lemma gP_mul (φ : ℝ) : gP φ * (√2 + cos φ) = sin φ :=
  div_mul_cancel₀ _ (sqrt_two_add_cos_pos φ).ne'

lemma one_add_gP_sq (φ : ℝ) :
    (1 + gP φ ^ 2) * ((√2 + cos φ) * (√2 + cos φ)) = 3 + 2 * √2 * cos φ := by
  have hg := gP_mul φ
  linear_combination (gP φ * (√2 + cos φ) + sin φ) * hg + sqrt_two_sq + sin_sq_add_cos_sq φ

lemma rhoP_eq (φ : ℝ) : rhoP φ = √(1 + gP φ ^ 2) * (√2 + cos φ) := by
  rw [rhoP, ← one_add_gP_sq, sqrt_mul (by positivity),
    sqrt_mul_self (sqrt_two_add_cos_pos φ).le]

lemma rhoP_mul_cos (φ : ℝ) : rhoP φ * cos (alphaP φ) = √2 + cos φ := by
  have h : 0 < √(1 + gP φ ^ 2) := sqrt_pos.mpr (by positivity)
  rw [rhoP_eq, alphaP, cos_arctan]
  field_simp

lemma rhoP_mul_sin (φ : ℝ) : rhoP φ * sin (alphaP φ) = sin φ := by
  have h : 0 < √(1 + gP φ ^ 2) := sqrt_pos.mpr (by positivity)
  rw [rhoP_eq, alphaP, sin_arctan, ← gP_mul φ]
  field_simp

lemma Aq_succ (k : ℕ) (φ : ℝ) :
    Aq (k + 1) φ = (√2 + cos φ) * Aq k φ - sin φ * Bq k φ := by
  have h1 := rhoP_mul_cos φ
  have h2 := rhoP_mul_sin φ
  have e : φ - ((k + 1 : ℕ) : ℝ) * alphaP φ = (φ - k * alphaP φ) - alphaP φ := by
    push_cast
    ring
  unfold Aq Bq
  rw [e, sin_sub, pow_succ]
  linear_combination (rhoP φ ^ k * sin (φ - k * alphaP φ)) * h1 -
    (rhoP φ ^ k * cos (φ - k * alphaP φ)) * h2

lemma Bq_succ (k : ℕ) (φ : ℝ) :
    Bq (k + 1) φ = (√2 + cos φ) * Bq k φ + sin φ * Aq k φ := by
  have h1 := rhoP_mul_cos φ
  have h2 := rhoP_mul_sin φ
  have e : φ - ((k + 1 : ℕ) : ℝ) * alphaP φ = (φ - k * alphaP φ) - alphaP φ := by
    push_cast
    ring
  unfold Aq Bq
  rw [e, cos_sub, pow_succ]
  linear_combination (rhoP φ ^ k * cos (φ - k * alphaP φ)) * h1 +
    (rhoP φ ^ k * sin (φ - k * alphaP φ)) * h2

lemma Aq_two_step (k : ℕ) (φ : ℝ) :
    Aq (k + 2) φ = 2 * (√2 + cos φ) * Aq (k + 1) φ - (3 + 2 * √2 * cos φ) * Aq k φ := by
  have h1 := Aq_succ (k + 1) φ
  have h2 := Bq_succ k φ
  have h3 := Aq_succ k φ
  linear_combination h1 - sin φ * h2 - (√2 + cos φ) * h3 - Aq k φ * sqrt_two_sq -
    Aq k φ * sin_sq_add_cos_sq φ

lemma Aq_zero (φ : ℝ) : Aq 0 φ = sin φ := by simp [Aq]

lemma Bq_zero (φ : ℝ) : Bq 0 φ = cos φ := by simp [Bq]

lemma Aq_one (φ : ℝ) : Aq 1 φ = √2 * sin φ := by
  have h := Aq_succ 0 φ
  rw [Aq_zero, Bq_zero] at h
  linear_combination h

lemma Aq_two (φ : ℝ) : Aq 2 φ = sin φ := by
  have h := Aq_two_step 0 φ
  rw [zero_add, zero_add] at h
  linear_combination h + 2 * (√2 + cos φ) * Aq_one φ - (3 + 2 * √2 * cos φ) * Aq_zero φ +
    2 * sin φ * sqrt_two_sq

lemma Aq_three (φ : ℝ) : Aq 3 φ = sin φ * (-√2 - 2 * cos φ) := by
  have h := Aq_two_step 1 φ
  linear_combination h + 2 * (√2 + cos φ) * Aq_two φ - (3 + 2 * √2 * cos φ) * Aq_one φ -
    2 * cos φ * sin φ * sqrt_two_sq

lemma yP_eq (φ : ℝ) : yP φ = -3 - 2 * √2 * cos φ := by rw [yP]

/-- The identity `P_n(y(φ)) sin φ = √2^n A_{n+2}(φ)`. -/
lemma eval_yP_mul_sin_Aq (n : ℕ) (φ : ℝ) :
    (PR n).eval (yP φ) * sin φ = √2 ^ n * Aq (n + 2) φ := by
  have hs := sqrt_two_sq
  have hy := yP_eq φ
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [eval_PR_zero, show (0 : ℕ) + 2 = 2 from rfl, Aq_two]
    ring
  | one =>
    rw [eval_PR_one, show (1 : ℕ) + 2 = 3 from rfl, Aq_three, hy]
    linear_combination sin φ * hs
  | more n ih0 ih1 =>
    have e := eval_PR_rec n (yP φ)
    have h : Aq (n + 4) φ = 2 * (√2 + cos φ) * Aq (n + 3) φ -
        (3 + 2 * √2 * cos φ) * Aq (n + 2) φ := Aq_two_step (n + 2) φ
    rw [show n + 1 + 2 = n + 3 from rfl] at ih1
    rw [show n + 2 + 2 = n + 4 from rfl]
    linear_combination sin φ * e + (1 - yP φ) * ih1 + 2 * yP φ * ih0 - √2 ^ (n + 2) * h +
      (-2 * √2 ^ (n + 1) * Aq (n + 3) φ + √2 ^ n * Aq (n + 2) φ * (3 + 2 * √2 * cos φ)) * hs +
      (-√2 ^ (n + 1) * Aq (n + 3) φ + 2 * √2 ^ n * Aq (n + 2) φ) * hy

/-- Phase form of `P_n` on `(L, R)`: `P_n(y(φ)) sin φ = √2^n ρ^{n+2} sin Ψ_n(φ)`. -/
theorem eval_yP_mul_sin (n : ℕ) (φ : ℝ) :
    (PR n).eval (yP φ) * sin φ = √2 ^ n * rhoP φ ^ (n + 2) * sin (Psi n φ) := by
  rw [eval_yP_mul_sin_Aq, Aq, Psi, mul_assoc]
  push_cast
  ring_nf

/-- For `φ ∈ (0, π)`, `y(φ)` is a root of `P_n` iff `sin Ψ_n(φ) = 0`. -/
lemma isRoot_yP_iff (n : ℕ) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) :
    (PR n).IsRoot (yP φ) ↔ sin (Psi n φ) = 0 := by
  obtain ⟨h0, hπ⟩ := hφ
  have hsin : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 hπ
  have hpos : 0 < √2 ^ n * rhoP φ ^ (n + 2) := by
    have := rhoP_pos φ
    positivity
  have e := eval_yP_mul_sin n φ
  rw [IsRoot.def]
  constructor
  · intro h
    rw [h, zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hpos.ne'
  · intro h
    rw [h, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hsin.ne'

/-! ### The derivative of the phase -/

lemma gP_hasDerivAt (φ : ℝ) :
    HasDerivAt gP ((cos φ * (√2 + cos φ) - sin φ * -sin φ) / (√2 + cos φ) ^ 2) φ := by
  unfold gP
  exact (hasDerivAt_sin φ).div ((hasDerivAt_cos φ).const_add √2)
    (sqrt_two_add_cos_pos φ).ne'

lemma Psi_hasDerivAt (n : ℕ) (φ : ℝ) :
    HasDerivAt (Psi n) ((1 - n * (1 + √2 * cos φ)) / (3 + 2 * √2 * cos φ)) φ := by
  have hc := sqrt_two_add_cos_pos φ
  have h3 := three_add_cos_pos φ
  have key := one_add_gP_sq φ
  have hpos : 0 < 1 + gP φ ^ 2 := by positivity
  have h := (hasDerivAt_id φ).sub ((gP_hasDerivAt φ).arctan.const_mul ((n : ℝ) + 2))
  unfold Psi alphaP
  have h3' := h3.ne'
  have hinv : 1 / (1 + gP φ ^ 2) = (√2 + cos φ) ^ 2 / (3 + 2 * √2 * cos φ) := by
    rw [div_eq_div_iff hpos.ne' h3', ← key]
    ring
  have hnum : cos φ * (√2 + cos φ) - sin φ * -sin φ = 1 + √2 * cos φ := by
    linear_combination sin_sq_add_cos_sq φ
  have hq : (√2 + cos φ) ^ 2 / (3 + 2 * √2 * cos φ) * ((1 + √2 * cos φ) / (√2 + cos φ) ^ 2) =
      (1 + √2 * cos φ) / (3 + 2 * √2 * cos φ) := by
    rw [div_mul_div_comm, mul_comm ((√2 + cos φ) ^ 2),
      mul_div_mul_right _ _ (pow_ne_zero 2 hc.ne')]
  refine h.congr_deriv ?_
  rw [hinv, hnum, hq, eq_div_iff h3', sub_mul, mul_assoc ((n : ℝ) + 2), div_mul_cancel₀ _ h3']
  ring

/-! ### The turning point `φ*` and the monotonicity of the phase -/

/-- `t_n = (1 - n)/(n √2)`, the value of `cos φ` where `Ψ_n' = 0`. -/
noncomputable def tStar (n : ℕ) : ℝ := (1 - n) / (n * √2)

/-- The turning point `φ* = arccos t_n` of the phase. -/
noncomputable def phiStar (n : ℕ) : ℝ := arccos (tStar n)

lemma natCast_mul_sqrt_two_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (n : ℝ) * √2 :=
  mul_pos (Nat.cast_pos.mpr (by omega)) (by positivity)

lemma tStar_nonpos {n : ℕ} (hn : 1 ≤ n) : tStar n ≤ 0 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonpos_iff.mpr (Or.inr ⟨by linarith, (natCast_mul_sqrt_two_pos hn).le⟩)

lemma neg_half_sqrt_two_lt_tStar {n : ℕ} (hn : 1 ≤ n) : -(√2 / 2) < tStar n := by
  have e : -(√2 / 2) * ((n : ℝ) * √2) = -n := by
    linear_combination (-(n : ℝ) / 2) * sqrt_two_sq
  rw [tStar, lt_div_iff₀ (natCast_mul_sqrt_two_pos hn), e]
  linarith

lemma cos_three_quarter_pi : cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]

lemma sin_three_quarter_pi : sin (3 * π / 4) = √2 / 2 := by
  rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]

lemma three_quarter_pi_pos : 0 < 3 * π / 4 := by positivity

lemma three_quarter_pi_lt_pi : 3 * π / 4 < π := by linarith [pi_pos]

lemma cos_phiStar {n : ℕ} (hn : 1 ≤ n) : cos (phiStar n) = tStar n := by
  have h := neg_half_sqrt_two_lt_tStar hn
  exact cos_arccos (by linarith [sqrt_two_lt_three_halves]) (by linarith [tStar_nonpos hn])

lemma phiStar_nonneg (n : ℕ) : 0 ≤ phiStar n := arccos_nonneg _

lemma phiStar_le_pi (n : ℕ) : phiStar n ≤ π := arccos_le_pi _

lemma phiStar_lt {n : ℕ} (hn : 1 ≤ n) : phiStar n < 3 * π / 4 := by
  have h := arccos_lt_arccos (neg_one_le_cos (3 * π / 4))
    (by rw [cos_three_quarter_pi]; exact neg_half_sqrt_two_lt_tStar hn)
    (by linarith [tStar_nonpos hn])
  rwa [arccos_cos three_quarter_pi_pos.le three_quarter_pi_lt_pi.le] at h

lemma pi_div_two_le_phiStar {n : ℕ} (hn : 1 ≤ n) : π / 2 ≤ phiStar n :=
  not_lt.mp fun h => absurd (arccos_lt_pi_div_two.mp h) (not_lt.mpr (tStar_nonpos hn))

lemma num_neg_of_tStar_lt {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : tStar n < c) :
    1 - n * (1 + √2 * c) < 0 := by
  rw [tStar, div_lt_iff₀ (natCast_mul_sqrt_two_pos hn)] at hc
  linarith

lemma num_pos_of_lt_tStar {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c < tStar n) :
    0 < 1 - n * (1 + √2 * c) := by
  rw [tStar, lt_div_iff₀ (natCast_mul_sqrt_two_pos hn)] at hc
  linarith

lemma Psi_continuous (n : ℕ) : Continuous (Psi n) :=
  continuous_iff_continuousAt.mpr fun φ => (Psi_hasDerivAt n φ).continuousAt

lemma Psi_strictAntiOn {n : ℕ} (hn : 1 ≤ n) : StrictAntiOn (Psi n) (Set.Icc 0 (phiStar n)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (Psi_continuous n).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨hx0, hx1⟩ := hx
  have hcos := strictAntiOn_cos ⟨hx0.le, (hx1.trans_le (phiStar_le_pi n)).le⟩
    ⟨phiStar_nonneg n, phiStar_le_pi n⟩ hx1
  rw [cos_phiStar hn] at hcos
  rw [(Psi_hasDerivAt n x).deriv]
  exact div_neg_of_neg_of_pos (num_neg_of_tStar_lt hn hcos) (three_add_cos_pos x)

lemma Psi_strictMonoOn {n : ℕ} (hn : 1 ≤ n) : StrictMonoOn (Psi n) (Set.Icc (phiStar n) π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (Psi_continuous n).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨hx0, hx1⟩ := hx
  have hcos := strictAntiOn_cos ⟨phiStar_nonneg n, phiStar_le_pi n⟩
    ⟨((phiStar_nonneg n).trans_lt hx0).le, hx1.le⟩ hx0
  rw [cos_phiStar hn] at hcos
  rw [(Psi_hasDerivAt n x).deriv]
  exact div_pos (num_pos_of_lt_tStar hn hcos) (three_add_cos_pos x)

/-! ### Values of the phase -/

lemma Psi_zero (n : ℕ) : Psi n 0 = 0 := by simp [Psi, alphaP, gP]

lemma Psi_pi (n : ℕ) : Psi n π = π := by simp [Psi, alphaP, gP]

lemma gP_three_quarter_pi : gP (3 * π / 4) = 1 := by
  have hne : √2 + -(√2 / 2) ≠ 0 := by
    have h := one_lt_sqrt_two
    intro h'
    linarith
  rw [gP, sin_three_quarter_pi, cos_three_quarter_pi, div_eq_one_iff_eq hne]
  ring

lemma Psi_three_quarter_pi (n : ℕ) :
    Psi n (3 * π / 4) = ((1 - (n : ℤ) : ℤ) : ℝ) * π / 4 := by
  rw [Psi, alphaP, gP_three_quarter_pi, arctan_one]
  push_cast
  ring

lemma alphaP_phiStar_lt {n : ℕ} (hn : 1 ≤ n) : alphaP (phiStar n) < π / 4 := by
  rw [alphaP, ← arctan_one]
  apply arctan_strictMono
  have hc := sqrt_two_add_cos_pos (phiStar n)
  rw [gP, div_lt_one hc]
  have hs : 0 ≤ sin (phiStar n) :=
    sin_nonneg_of_nonneg_of_le_pi (phiStar_nonneg n) (phiStar_le_pi n)
  have h2 := sin_sq_add_cos_sq (phiStar n)
  rw [cos_phiStar hn] at h2 hc ⊢
  have h3 : 0 < (tStar n + √2 / 2) ^ 2 := pow_pos (by linarith [neg_half_sqrt_two_lt_tStar hn]) 2
  by_contra hle
  have h1 : (√2 + tStar n) ^ 2 ≤ sin (phiStar n) ^ 2 := pow_le_pow_left₀ hc.le (not_lt.mp hle) 2
  nlinarith [sqrt_two_sq]

lemma Psi_phiStar_lower {n : ℕ} (hn : 1 ≤ n) :
    ((-(n : ℤ) : ℤ) : ℝ) * π / 4 < Psi n (phiStar n) := by
  have hα := mul_lt_mul_of_pos_left (alphaP_phiStar_lt hn) (by positivity : (0 : ℝ) < n + 2)
  have hφ := pi_div_two_le_phiStar hn
  rw [Psi]
  push_cast
  linarith

lemma Psi_phiStar_upper {n : ℕ} (hn : 1 ≤ n) :
    Psi n (phiStar n) < ((1 - (n : ℤ) : ℤ) : ℝ) * π / 4 := by
  rw [← Psi_three_quarter_pi]
  exact Psi_strictMonoOn hn ⟨le_rfl, phiStar_le_pi n⟩
    ⟨(phiStar_lt hn).le, three_quarter_pi_lt_pi.le⟩ (phiStar_lt hn)

/-- `sin x ≠ 0` strictly between two consecutive multiples of `π/4`. -/
lemma sin_ne_zero_of_mem (m m' : ℤ) (hm : m' = m + 1) {x : ℝ} (h1 : (m : ℝ) * π / 4 < x)
    (h2 : x < (m' : ℝ) * π / 4) : sin x ≠ 0 := by
  rw [Ne, sin_eq_zero_iff]
  rintro ⟨k, rfl⟩
  have a := (lt_int_mul_pi_iff k m).mp h1
  have b := (int_mul_pi_lt_iff k m').mp h2
  omega

lemma int_mul_pi_eq_iff (k m : ℤ) : (k : ℝ) * π = m * π / 4 ↔ 4 * k = m := by
  rw [eq_div_iff four_ne_zero, mul_right_comm, mul_left_inj' pi_ne_zero, mul_comm]
  constructor <;> intro h <;> exact_mod_cast h

lemma sin_Psi_phiStar_ne_zero {n : ℕ} (hn : 1 ≤ n) : sin (Psi n (phiStar n)) ≠ 0 :=
  sin_ne_zero_of_mem (-(n : ℤ)) (1 - n) (by ring) (Psi_phiStar_lower hn) (Psi_phiStar_upper hn)

lemma sin_Psi_ne_zero_of_mem_Ico {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (phiStar n) (3 * π / 4)) : sin (Psi n x) ≠ 0 := by
  obtain ⟨hx1, hx2⟩ := hx
  have hxπ : x ≤ π := (hx2.trans three_quarter_pi_lt_pi).le
  have lo : Psi n (phiStar n) ≤ Psi n x :=
    (Psi_strictMonoOn hn).monotoneOn ⟨le_rfl, phiStar_le_pi n⟩ ⟨hx1, hxπ⟩ hx1
  have hi : Psi n x < Psi n (3 * π / 4) := Psi_strictMonoOn hn ⟨hx1, hxπ⟩
    ⟨(phiStar_lt hn).le, three_quarter_pi_lt_pi.le⟩ hx2
  rw [Psi_three_quarter_pi] at hi
  exact sin_ne_zero_of_mem (-(n : ℤ)) (1 - n) (by ring) ((Psi_phiStar_lower hn).trans_le lo) hi

/-! ### The parametrization `y(φ)` -/

lemma yP_zero : yP 0 = L := by
  rw [yP, cos_zero, L]
  ring

lemma yP_pi : yP π = R := by
  rw [yP, cos_pi, R]
  ring

lemma yP_three_quarter_pi : yP (3 * π / 4) = -1 := by
  rw [yP, cos_three_quarter_pi]
  linear_combination sqrt_two_sq

lemma yP_continuous : Continuous yP := by
  unfold yP
  fun_prop

lemma yP_strictMonoOn : StrictMonoOn yP (Set.Icc 0 π) := by
  intro a ha b hb hab
  have h := mul_lt_mul_of_pos_left (strictAntiOn_cos ha hb hab) (by positivity : (0 : ℝ) < 2 * √2)
  rw [yP, yP]
  linarith

lemma yP_image_Ioo_zero_pi : yP '' Set.Ioo 0 π = Set.Ioo L R := by
  rw [image_Ioo_of_strictMonoOn pi_pos.le yP_continuous.continuousOn yP_strictMonoOn, yP_zero,
    yP_pi]

/-! ### Counting the roots on `(L, -1)`, at `-1` and on `(-1, R)` -/

lemma encard_int_Ico (a b : ℤ) : {k : ℤ | a ≤ k ∧ k < b}.encard = ((b - a).toNat : ℕ∞) := by
  have h : {k : ℤ | a ≤ k ∧ k < b} = ↑(Finset.Ico a b) := by
    ext k
    simp
  rw [h, Set.encard_coe_eq_coe_finsetCard, Int.card_Ico]

lemma int_mul_pi_neg_iff (k : ℤ) : (k : ℝ) * π < 0 ↔ k < 0 := by
  have h := int_mul_pi_lt_iff k 0
  rw [Int.cast_zero, zero_mul, zero_div] at h
  rw [h]
  omega

lemma set_eq_first {n : ℕ} (hn : 1 ≤ n) :
    {k : ℤ | Psi n (phiStar n) < k * π ∧ (k : ℝ) * π < 0} =
      {k : ℤ | -(((n : ℤ) - 1) / 4) ≤ k ∧ k < 0} := by
  ext k
  simp only [Set.mem_ofPred_eq, int_mul_pi_neg_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have a := (lt_int_mul_pi_iff k (-(n : ℤ))).mp ((Psi_phiStar_lower hn).trans h1)
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(Psi_phiStar_upper hn).trans_le (not_lt.mp fun hc => ?_), h2⟩
    have a := (int_mul_pi_lt_iff k (1 - n)).mp hc
    omega

lemma encard_zeros_Ioo_zero_phiStar {n : ℕ} (hn : 1 ≤ n) :
    {φ | φ ∈ Set.Ioo 0 (phiStar n) ∧ sin (Psi n φ) = 0}.encard =
      ((((n : ℤ) - 1) / 4).toNat : ℕ∞) := by
  have hanti := Psi_strictAntiOn hn
  rw [encard_sin_eq_zero (hanti.injOn.mono Set.Ioo_subset_Icc_self)
    (image_Ioo_of_strictAntiOn (phiStar_nonneg n) (Psi_continuous n).continuousOn hanti),
    Psi_zero, set_eq_first hn, encard_int_Ico, zero_sub, neg_neg]

/-- **Theorem 1, the interval `(L, -1)`.** For `n ≥ 1` the number of roots of `P_n` in `(L, -1)`
is `⌊(n - 1)/4⌋`. -/
theorem encard_roots_Ioo_L_neg_one {n : ℕ} (hn : 1 ≤ n) :
    {y | y ∈ Set.Ioo L (-1) ∧ (PR n).IsRoot y}.encard = ((((n : ℤ) - 1) / 4).toNat : ℕ∞) := by
  have hmono : StrictMonoOn yP (Set.Icc 0 (3 * π / 4)) :=
    yP_strictMonoOn.mono (Set.Icc_subset_Icc_right three_quarter_pi_lt_pi.le)
  have himg : yP '' Set.Ioo 0 (3 * π / 4) = Set.Ioo L (-1) := by
    rw [image_Ioo_of_strictMonoOn three_quarter_pi_pos.le yP_continuous.continuousOn hmono,
      yP_zero, yP_three_quarter_pi]
  have hset : {x | x ∈ Set.Ioo 0 (3 * π / 4) ∧ (PR n).IsRoot (yP x)} =
      {φ | φ ∈ Set.Ioo 0 (phiStar n) ∧ sin (Psi n φ) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h0, h1⟩, hr⟩
      have hs := (isRoot_yP_iff n ⟨h0, h1.trans three_quarter_pi_lt_pi⟩).mp hr
      exact ⟨⟨h0, not_le.mp fun hc => sin_Psi_ne_zero_of_mem_Ico hn ⟨hc, h1⟩ hs⟩, hs⟩
    · rintro ⟨⟨h0, h1⟩, hs⟩
      have h1' : x < 3 * π / 4 := h1.trans (phiStar_lt hn)
      exact ⟨⟨h0, h1'⟩, (isRoot_yP_iff n ⟨h0, h1'.trans three_quarter_pi_lt_pi⟩).mpr hs⟩
  rw [← himg, encard_image_filter (hmono.injOn.mono Set.Ioo_subset_Icc_self), hset,
    encard_zeros_Ioo_zero_phiStar hn]

/-- **Theorem 1, the point `-1`.** `-1` is a root of `P_n` iff `n ≡ 1 (mod 4)`. -/
theorem isRoot_neg_one_iff (n : ℕ) : (PR n).IsRoot (-1) ↔ (n : ℤ) % 4 = 1 := by
  rw [← yP_three_quarter_pi, isRoot_yP_iff n ⟨three_quarter_pi_pos, three_quarter_pi_lt_pi⟩,
    Psi_three_quarter_pi, sin_eq_zero_iff]
  simp only [int_mul_pi_eq_iff]
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro h
    exact ⟨(1 - n) / 4, by omega⟩

lemma set_eq_second (n : ℕ) :
    {k : ℤ | ((1 - (n : ℤ) : ℤ) : ℝ) * π / 4 < k * π ∧ (k : ℝ) * π < π} =
      {k : ℤ | (1 - (n : ℤ)) / 4 + 1 ≤ k ∧ k < 1} := by
  have e : ((4 : ℤ) : ℝ) * π / 4 = π := by
    push_cast
    ring
  ext k
  have h2 : (k : ℝ) * π < π ↔ k < 1 := by
    have h := int_mul_pi_lt_iff k 4
    rw [e] at h
    rw [h]
    omega
  simp only [Set.mem_ofPred_eq]
  rw [lt_int_mul_pi_iff, h2]
  omega

/-- **Theorem 1, the interval `(-1, R)`.** For `n ≥ 1` the number of roots of `P_n` in `(-1, R)`
is `⌈(n - 1)/4⌉ = -⌊(1 - n)/4⌋`. -/
theorem encard_roots_Ioo_neg_one_R {n : ℕ} (hn : 1 ≤ n) :
    {y | y ∈ Set.Ioo (-1) R ∧ (PR n).IsRoot y}.encard = ((-((1 - (n : ℤ)) / 4)).toNat : ℕ∞) := by
  have hle : 3 * π / 4 ≤ π := three_quarter_pi_lt_pi.le
  have hmono : StrictMonoOn yP (Set.Icc (3 * π / 4) π) :=
    yP_strictMonoOn.mono (Set.Icc_subset_Icc_left three_quarter_pi_pos.le)
  have himg : yP '' Set.Ioo (3 * π / 4) π = Set.Ioo (-1) R := by
    rw [image_Ioo_of_strictMonoOn hle yP_continuous.continuousOn hmono, yP_three_quarter_pi,
      yP_pi]
  have hset : {x | x ∈ Set.Ioo (3 * π / 4) π ∧ (PR n).IsRoot (yP x)} =
      {φ | φ ∈ Set.Ioo (3 * π / 4) π ∧ sin (Psi n φ) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hx =>
      isRoot_yP_iff n ⟨three_quarter_pi_pos.trans hx.left, hx.right⟩
  have hP : StrictMonoOn (Psi n) (Set.Icc (3 * π / 4) π) :=
    (Psi_strictMonoOn hn).mono (Set.Icc_subset_Icc_left (phiStar_lt hn).le)
  rw [← himg, encard_image_filter (hmono.injOn.mono Set.Ioo_subset_Icc_self), hset,
    encard_sin_eq_zero (hP.injOn.mono Set.Ioo_subset_Icc_self)
      (image_Ioo_of_strictMonoOn hle (Psi_continuous n).continuousOn hP),
    Psi_three_quarter_pi, Psi_pi, set_eq_second, encard_int_Ico]
  congr 2
  ring

/-! ### Simplicity of the roots in `(L, R)` -/

lemma yP_hasDerivAt (φ : ℝ) : HasDerivAt yP (-(2 * √2 * -sin φ)) φ := by
  unfold yP
  exact ((hasDerivAt_cos φ).const_mul (2 * √2)).const_sub (-3)

lemma rhoP_hasDerivAt (φ : ℝ) : ∃ r, HasDerivAt rhoP r φ := by
  unfold rhoP
  exact ⟨_, (((hasDerivAt_cos φ).const_mul (2 * √2)).const_add 3).sqrt
    (three_add_cos_pos φ).ne'⟩

lemma Psi_deriv_ne_zero {n : ℕ} (hn : 1 ≤ n) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π)
    (hs : sin (Psi n φ) = 0) : (1 - n * (1 + √2 * cos φ)) / (3 + 2 * √2 * cos φ) ≠ 0 := by
  obtain ⟨h0, hπ⟩ := hφ
  refine div_ne_zero (fun hnum => ?_) (three_add_cos_pos φ).ne'
  have hc : cos φ = tStar n := by
    rw [tStar, eq_div_iff (natCast_mul_sqrt_two_pos hn).ne']
    linear_combination (-1 : ℝ) * hnum
  have he : φ = phiStar n := injOn_cos ⟨h0.le, hπ.le⟩ ⟨phiStar_nonneg n, phiStar_le_pi n⟩
    (hc.trans (cos_phiStar hn).symm)
  rw [he] at hs
  exact sin_Psi_phiStar_ne_zero hn hs

/-- The roots of `P_n` in `(L, R)` are simple: the derivative does not vanish there. -/
theorem derivative_eval_ne_zero_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : y ∈ Set.Ioo L R) (hroot : (PR n).IsRoot y) : (PR n).derivative.eval y ≠ 0 := by
  rw [← yP_image_Ioo_zero_pi] at hy
  obtain ⟨φ, hφ, rfl⟩ := hy
  have hs : sin (Psi n φ) = 0 := (isRoot_yP_iff n hφ).mp hroot
  obtain ⟨r, hr⟩ := rhoP_hasDerivAt φ
  have hF := ((hr.pow (n + 2)).const_mul (√2 ^ n)).mul (Psi_hasDerivAt n φ).sin
  refine derivative_eval_ne_zero_of_param (m := sin)
    (F := fun φ => √2 ^ n * rhoP φ ^ (n + 2) * sin (Psi n φ))
    (Filter.Eventually.of_forall fun v => eval_yP_mul_sin n v) (yP_hasDerivAt φ)
    (hasDerivAt_sin φ) hF hroot ?_
  rw [hs, mul_zero, zero_add]
  have hρ := rhoP_pos φ
  have hcos : cos (Psi n φ) ≠ 0 := by
    intro h
    have h1 := sin_sq_add_cos_sq (Psi n φ)
    rw [hs, h] at h1
    norm_num at h1
  exact mul_ne_zero (mul_pos (by positivity) (pow_pos hρ _)).ne'
    (mul_ne_zero hcos (Psi_deriv_ne_zero hn hφ hs))

end Papers.arxiv_2612_15830
