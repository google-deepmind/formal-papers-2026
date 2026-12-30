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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseBasis

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact formulas and rational enclosures for the visibility figure
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Figure


/-- `visibility` is given by `√((63:ℝ)/64)`. -/
def visibility := √((63:ℝ)/64)

theorem square : visibility^2 = 63/64 := Real.sq_sqrt (by norm_num)

theorem valid : Valid visibility :=
  ⟨by unfold visibility; positivity, by nlinarith only [square]⟩

theorem budget : loss visibility = 1/64 := by rw [loss,square];norm_num

theorem first (hm : 0 < m) (h : m ≤ 64) :
    Encoder.design m visibility = basis ∧ I m visibility = reward m visibility visibility := by
  have h' : (m:ℝ) ≤ 64 := by exact_mod_cast h
  have hp : (m:ℝ)*loss visibility ≤ 1 := by rw [budget];linarith
  exact ⟨Encoder.ordinary valid hm hp,full hp⟩

theorem contrast :
    ‖coherence (uniform 512 visibility) (fun _ => Encoder.design 512 visibility)‖ =
      ((511:ℝ)/512)^256 ∧
    ‖coherence (uniform 512 visibility) (fun _ => basis)‖ = ((63:ℝ)/64)^256 := by
  have hk := kept_sq valid (by norm_num : 0 < 512)
  rw [useLoss,budget] at hk
  norm_num at hk
  rw [(Encoder.arm valid (by decide : 0 < 512)).nominal,(basis_arm visibility).nominal,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ kept 512 visibility ^ 512),
    abs_of_nonneg (by positivity : 0 ≤ visibility ^ 512),
    show 512 = 2*256 from rfl,pow_mul,pow_mul,square,hk]
  exact ⟨rfl,rfl⟩

theorem information :
    I 512 visibility / 512 = 63*((511:ℝ)/512)^511 ∧
    reward 512 visibility visibility / 512 = 512*((63:ℝ)/64)^512 := by
  have hp : 1 ≤ ((512:ℕ):ℝ) * loss visibility := by rw [budget];norm_num
  rw [below valid (by decide) hp,dampedRate,full_reward,fullRate,budget,square]
  norm_num
  rw [show (512 : ℕ) = 511 + 1 from rfl, pow_succ _ 511]
  generalize ((63 : ℝ) / 64)^511 = a
  ring

theorem contrast_opt :
    ((511:ℝ)/512)^256 ∈ Set.Ioo (606234/1000000) (606235/1000000) := by
  constructor <;> norm_num

theorem contrast_basis :
    ((63:ℝ)/64)^256 ∈ Set.Ioo (17746/1000000) (17747/1000000) := by
  constructor <;> norm_num

theorem info_opt :
    63*((511:ℝ)/512)^511 ∈ Set.Ioo (23199063/1000000) (23199064/1000000) := by
  rw [pow_add _ 256 255]
  constructor <;> norm_num

theorem info_basis :
    512*((63:ℝ)/64)^512 ∈ Set.Ioo (161244/1000000) (161245/1000000) := by
  rw [show 512 = 256+256 from rfl,pow_add]
  constructor <;> norm_num

end Figure
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
