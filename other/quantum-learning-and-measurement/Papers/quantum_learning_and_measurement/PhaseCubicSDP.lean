/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PhaseCurve
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two auxiliary semidefinite constraints for the cubic program

Both 2 × 2 matrices have real entries. Saturating their determinants
recovers the objective exactly as m times the fourth power.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

private lemma saturated_psd {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (!![a, Real.sqrt (a*c); Real.sqrt (a*c), c]).PosSemidef := by
  convert posSemidef_vecMulVec_self_star ![Real.sqrt a, Real.sqrt c] using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecMulVec_apply, Real.sqrt_mul ha, Real.mul_self_sqrt ha,
      Real.mul_self_sqrt hc, mul_comm]

private lemma sdp_square_le {a b c : ℝ} (h : (!![a, b; b, c]).PosSemidef) :
    b^2 ≤ a*c := by
  have hd := h.det_nonneg
  rw [det_fin_two_of, ← sq] at hd
  exact sub_nonneg.mp hd

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
variable {X D Z : Mat n} {m : ℕ} {t₁ t₂ : ℝ}

/-- Linear objective t₂ with two extra positive semidefinite constraints. -/
def cubicSDP (V : Submodule ℝ (Mat n)) (m : ℕ) (X D Z : Mat n) (t₁ t₂ : ℝ) : Prop :=
  let t₀ := (D*Z).trace.im
  let y := scaledLoss m X Z
  cross V Z ∧ y ≤ 1/2 ∧ 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧
    (!![t₀,t₁;t₁,1-y/3]).PosSemidef ∧ (!![t₁,t₂;t₂,1-y/3]).PosSemidef

lemma cubicSDP.bound (h : cubicSDP V m X D Z t₁ t₂) :
    m * t₂^4 ≤ rScore m X D Z := by
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := h
  have hu := sdp_square_le h₁
  have hv := pow_le_pow_left₀ (sq_nonneg t₂) (sdp_square_le h₂) 2
  rw [mul_pow] at hv
  rw [rScore, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [hv,mul_le_mul_of_nonneg_right hu (sq_nonneg (1-scaledLoss m X Z/3))]

theorem cubicSDP.saturate (hz : cross V Z) (hy : scaledLoss m X Z ≤ 1 / 2)
    (ht : 0 ≤ (D * Z).trace.im) :
    ∃ t₁ t₂, cubicSDP V m X D Z t₁ t₂ ∧ m * t₂^4 = rScore m X D Z := by
  let w := 1-scaledLoss m X Z/3
  let t₁ := Real.sqrt ((D*Z).trace.im*w)
  let t₂ := Real.sqrt (t₁*w)
  have hw : 0 ≤ w := by unfold w; linarith
  have h₁ : 0 ≤ t₁ := Real.sqrt_nonneg _
  have h₂ : 0 ≤ t₂ := Real.sqrt_nonneg _
  refine ⟨t₁,t₂,⟨hz,hy,ht,h₁,h₂,saturated_psd ht hw,saturated_psd h₁ hw⟩,?_⟩
  have he₁ : t₁^2 = (D*Z).trace.im*w := Real.sq_sqrt (mul_nonneg ht hw)
  have he₂ : t₂^2 = t₁*w := Real.sq_sqrt (mul_nonneg h₁ hw)
  rw [show t₂^4 = (t₂^2)^2 by ring, he₂, mul_pow, he₁, rScore]
  unfold w
  ring

variable [Nonempty n]

/-- A maximum exists and realizes exactly the original constrained optimum. -/
theorem R_sdp_attained (hv : traceless V) (hx : proc V X) (hd : D.IsHermitian) (hm : 1 ≤ m) :
    ∃ Z t₁ t₂, cubicSDP V m X D Z t₁ t₂ ∧
      (∀ W u₁ u₂, cubicSDP V m X D W u₁ u₂ → u₂ ≤ t₂) ∧
      R V m X D = m * t₂^4 ∧ rScore m X D Z = R V m X D := by
  obtain ⟨Z,hz,hy,he⟩ := R_attained m hv hx D
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hw : 0 < 1-scaledLoss m X Z/3 := by linarith
  have ht : 0 ≤ (D*Z).trace.im :=
    (mul_nonneg_iff_of_pos_left (mul_pos hm' (pow_pos hw 3))).mp
      ((R_nonneg m hv hx hd).trans_eq he.symm)
  obtain ⟨t₁,t₂,h,hval⟩ := cubicSDP.saturate hz hy ht
  have hopt := hval.trans he
  refine ⟨Z,t₁,t₂,h,fun W u₁ u₂ hu => ?_,hopt.symm,he⟩
  have hu' := hu.bound.trans (rScore_le_R hv hx D hu.1 hu.2.1)
  have hpow := le_of_mul_le_mul_left (hu'.trans_eq hopt.symm) hm'
  exact (pow_le_pow_iff_left₀ hu.2.2.2.2.1 h.2.2.2.2.1 (by norm_num : 4 ≠ 0)).mp hpow

/-- Every optimizer of the linear SDP objective also maximizes the
original cubic score, including when the maximum is zero. -/
theorem cubicSDP.optimal (h : cubicSDP V m X D Z t₁ t₂) (hv : traceless V)
    (hx : proc V X) (hd : D.IsHermitian) (hm : 1 ≤ m)
    (hmax : ∀ W a b, cubicSDP V m X D W a b → b ≤ t₂) :
    R V m X D = m * t₂^4 ∧ rScore m X D Z = R V m X D := by
  obtain ⟨W,a,b,hw,_,hv',_⟩ := R_sdp_attained hv hx hd hm
  have hl : R V m X D ≤ m * t₂^4 := hv'.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.2.2.2.2.1 (hmax W a b hw) 4)
      (Nat.cast_nonneg _))
  have hu := rScore_le_R hv hx D h.1 h.2.1
  exact ⟨le_antisymm hl (h.bound.trans hu), le_antisymm hu (hl.trans h.bound)⟩


end Phase
end

end Papers.quantum_learning_and_measurement
