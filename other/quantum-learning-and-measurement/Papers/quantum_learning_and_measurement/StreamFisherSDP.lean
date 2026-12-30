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

public import Papers.quantum_learning_and_measurement.StreamFisherProgram
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two auxiliary positive blocks for the heterogeneous phase program
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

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

variable {ι : Type} [Fintype ι] {n : ι → Type} [∀ i, Fintype (n i)]
variable {X D Z : ∀ i, Mat (n i)}
variable [∀ i, DecidableEq (n i)] {V : Spaces n}
variable {t₁ t₂ : ℝ}

/-- Maximizing the last off-diagonal entry realizes the fourth root of the score. -/
def phaseSDP (V : Spaces n) (X D Z : ∀ i, Mat (n i)) (t₁ t₂ : ℝ) : Prop :=
  let t₀ := listSlope D Z
  let y := listLoss X Z
  Z ∈ phaseSet V X ∧ 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧
    (!![t₀,t₁;t₁,1-y/3]).PosSemidef ∧ (!![t₁,t₂;t₂,1-y/3]).PosSemidef

lemma phaseSDP.bound (h : phaseSDP V X D Z t₁ t₂) :
    t₂^4 ≤ phaseScore X D Z := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := h
  have hu := sdp_square_le h₁
  have hv := pow_le_pow_left₀ (sq_nonneg t₂) (sdp_square_le h₂) 2
  rw [mul_pow] at hv
  rw [phaseScore]
  linarith only [hv,mul_le_mul_of_nonneg_right hu (sq_nonneg (1-listLoss X Z/3))]

theorem phaseSDP.saturate (hz : Z ∈ phaseSet V X) (ht : 0 ≤ listSlope D Z) :
    ∃ t₁ t₂, phaseSDP V X D Z t₁ t₂ ∧ t₂^4 = phaseScore X D Z := by
  let w := 1-listLoss X Z/3
  let t₁ := Real.sqrt (listSlope D Z*w)
  let t₂ := Real.sqrt (t₁*w)
  have hw : 0 ≤ w := by unfold w; linarith only [hz.2.2]
  have h₁ : 0 ≤ t₁ := Real.sqrt_nonneg _
  have h₂ : 0 ≤ t₂ := Real.sqrt_nonneg _
  refine ⟨t₁,t₂,⟨hz,ht,h₁,h₂,saturated_psd ht hw,saturated_psd h₁ hw⟩,?_⟩
  have he₁ : t₁^2 = listSlope D Z*w := Real.sq_sqrt (mul_nonneg ht hw)
  have he₂ : t₂^2 = t₁*w := Real.sq_sqrt (mul_nonneg h₁ hw)
  rw [show t₂^4 = (t₂^2)^2 by ring,he₂,mul_pow,he₁,phaseScore]
  unfold w
  ring

variable [∀ i, Nonempty (n i)]

theorem rSigma_sdp_attained (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hd : ∀ i, (D i).IsHermitian) :
    ∃ Z t₁ t₂, phaseSDP V X D Z t₁ t₂ ∧
      (∀ W u₁ u₂, phaseSDP V X D W u₁ u₂ → u₂ ≤ t₂) ∧
      rSigma V X D = t₂^4 ∧ phaseScore X D Z = rSigma V X D := by
  obtain ⟨Z,hz,he⟩ := (rSigma_greatest hv hx D).1
  have hw : 0 < 1-listLoss X Z/3 := by linarith only [hz.2.2]
  have ht : 0 ≤ listSlope D Z := (mul_nonneg_iff_of_pos_left (pow_pos hw 3)).mp
    ((rSigma_nonneg hv hx hd).trans_eq he.symm)
  obtain ⟨t₁,t₂,h,hval⟩ := phaseSDP.saturate hz ht
  have hopt := hval.trans he
  refine ⟨Z,t₁,t₂,h,fun W u₁ u₂ hu => ?_,hopt.symm,he⟩
  have hpow := (hu.bound.trans (score_le_sigma hv hx D hu.1)).trans_eq hopt.symm
  exact (pow_le_pow_iff_left₀ hu.2.2.2.1 h.2.2.2.1 (by norm_num : 4 ≠ 0)).mp hpow

/-- Every linear-objective optimizer works, also when the maximum is zero. -/
theorem phaseSDP.optimal (h : phaseSDP V X D Z t₁ t₂) (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hd : ∀ i, (D i).IsHermitian)
    (hmax : ∀ W a b, phaseSDP V X D W a b → b ≤ t₂) :
    rSigma V X D = t₂^4 ∧ phaseScore X D Z = rSigma V X D := by
  obtain ⟨W,a,b,hw,_,he,_⟩ := rSigma_sdp_attained hv hx hd
  have hl := he.trans_le (pow_le_pow_left₀ hw.2.2.2.1 (hmax W a b hw) 4)
  have hu := score_le_sigma hv hx D h.1
  exact ⟨le_antisymm hl (h.bound.trans hu),le_antisymm hu (hl.trans h.bound)⟩


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
