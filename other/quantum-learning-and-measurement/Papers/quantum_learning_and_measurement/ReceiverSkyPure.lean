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

public import Papers.quantum_learning_and_measurement.ReceiverSkyProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Operational Fisher information in a family of finite pure states
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

variable {A B F : Type*} [Fintype A] [Fintype B] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `encode` is given by `WithLp.toLp 2 (fun i => (Real.sqrt (p i) : ℂ))`. -/
def encode (p : A → ℝ) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 (fun i => (Real.sqrt (p i) : ℂ))

/-- `basis` in operational Fisher information in a family of finite pure states. -/
def basis : Instrument (EuclideanSpace ℂ A) ℂ A where
  op i := { toFun := fun v => v i
            map_add' := by intros; rfl
            map_smul' := by intros; rfl }
  total v := (EuclideanSpace.norm_sq_eq v).symm

theorem encoded_outcome {p : A → ℝ} (hp : Law p) :
    outcome basis (encode p) = p := by
  funext i
  change ‖(Real.sqrt (p i) : ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hp.1 i)]

theorem encoded_unit {p : A → ℝ} (hp : Law p) : ‖encode p‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← basis.total]
  change (∑ i, outcome basis (encode p) i) = _
  rw [encoded_outcome hp,hp.2,one_pow]

theorem encoded_chord (p q : A → ℝ) : ‖encode p-encode q‖^2 = roots p q := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(Real.sqrt (p i) : ℂ) - (Real.sqrt (q i) : ℂ)‖^2 = _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem all_instruments (M : Instrument (EuclideanSpace ℂ A) F B) (p q : A → ℝ) :
    roots (outcome M (encode p)) (outcome M (encode q)) ≤ roots p q := by
  rw [← encoded_chord p q,← M.total]
  apply Finset.sum_le_sum
  intro j _
  simp only [outcome,Real.sqrt_sq (norm_nonneg _),map_sub]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

theorem quantum_upper (M : Instrument (EuclideanSpace ℂ A) F B) {p : ℝ → A → ℝ}
    {φ I J : ℝ} (h : Info p φ I)
    (g : Info (fun x => outcome M (encode (p x))) φ J) :
    J ≤ I := by
  apply le_of_tendsto_of_tendsto' g h
  intro t
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (all_instruments M _ _) (by norm_num)) (sq_nonneg t)

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
