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

public import Papers.quantum_learning_and_measurement.LearnBridgeNoisyChange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The forward information sum for a single binary measurement
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open ProductTest Info
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (D : Setting H G) (A : Readout H F Bool) (B : BinaryDevice)

variable [FiniteDimensional ℂ H]

theorem change_one (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : 0 < B.b) (y : Bool) :
    ∑ i, Info.shift ((bits D A B (u i,a)).p y) (baseP D A B y) ≤
      16*B.κ * (bias G*a^2) +
        4*B.κ * (movement G*a) * ((1+2*movement G)*Real.log (1+a/B.ρ)) := by
  have h₁ := movement_le D hu ha
  have hc := movement_nonneg G
  have hr := B.rho_pos hb
  have hp := B.contrast
  have ha' := ha.1
  have hlog := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg ha' hr.le))
  have h₂ (i : I) := shift_components hp (positive_bit D A B hb quiet y)
    (positive_bit D A B hb (u i,a) y) hr
    (by rw [B.from_rho]; exact B.floor _ y) ha' hc (D.power_pos (u i) (√a))
    ((single_le_sum (f := fun i => D.powerMove (u i) (√a))
      (fun _ _ => D.power_pos _ _) (mem_univ i)).trans h₁)
    (norm_nonneg _) (gain_bound D A B (u i) a y)
  refine (sum_le_sum fun i _ => h₂ i).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity))
  exact (D.gaussian_bias hu ha').trans_eq (by unfold bias; ring)

/-- `forwardFactor` is given by `1 + 4*penalty G + 64*bias G + 8*movement G*(1+2*movement G)`. -/
def forwardFactor (G : ℝ) :=
  1 + 4*penalty G + 64*bias G + 8*movement G*(1+2*movement G)

theorem forwardFactor_pos (G : ℝ) : 0 < forwardFactor G := by
  have h₁ := movement_nonneg G
  have h₂ := bias_nonneg G
  have h₃ := penalty_nonneg G
  unfold forwardFactor
  positivity

theorem forward (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 < B.b) :
    ∑ i, divergence (bits D A B (u i,a)) (bits D A B quiet) ≤
      forwardFactor G * B.κ * a * Real.log (1+a/B.ρ) := by
  have hr := B.rho_pos hb
  have hk := B.contrast
  have ha' := ha.1
  have hlog := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg ha' hr.le))
  have h₁ := movement_nonneg G
  have h₂ := bias_nonneg G
  have h₃ := penalty_nonneg G
  rcases le_total a B.ρ with hr' | hr'
  · refine (forward_chi D A B hu ha hb).trans ?_
    have hd : 4*penalty G ≤ forwardFactor G := by
      unfold forwardFactor
      nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hk.le) ha') hlog)
    exact le_trans (le_of_eq (by ring : 2*penalty G * B.κ * a^2 / B.ρ =
      2*penalty G * B.κ * a * (a/B.ρ)))
      ((mul_le_mul_of_nonneg_left (log_lower_small ha' hr hr')
        (by positivity)).trans_eq (by ring))
  simp_rw [divergence_eq]
  rw [sum_comm]
  refine (sum_le_sum fun y _ => change_one D A B hu ha hb y).trans ?_
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  have hw : a ≤ 2*Real.log (1+a/B.ρ) := ha.2.trans (log_lower_large hr hr')
  have h₄ := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 32 * B.κ * bias G * a by positivity)
  have h₅ := show 0 ≤ (1+4*penalty G) * B.κ * a * Real.log (1+a/B.ρ) by positivity
  unfold forwardFactor
  linarith only [h₄,h₅]


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
