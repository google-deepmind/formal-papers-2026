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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockObserver

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every positive contraction is an event of a normalized experiment
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)
open Wick
variable {ι : Type} [Fintype ι] {M G : ℝ}
    (P : Spectrum ι M) (R : Receiver ι H G)
open QuantumLearning.Control.Readout (Detector effect reduced reduced_effect two two_effect)
variable {Ω : Type} [MeasurableSpace Ω] {X : Type} (D : X → Spectrum ι M)

theorem effect_order {A : Op H} (ha : A.IsPositive) (hn : ‖A‖ ≤ 1) : A ≤ 1 := by
  refine ContinuousLinearMap.le_def.mpr
    ⟨((show IsSelfAdjoint (1:Op H) from star_one _).sub ha.isSelfAdjoint).isSymmetric,fun x => ?_⟩
  have hv : ‖A x‖ ≤ ‖x‖ := (A.le_of_opNorm_le hn x).trans_eq (one_mul _)
  change 0 ≤ RCLike.re (inner ℂ (x - A x) x)
  rw [inner_sub_left,map_sub]
  change 0 ≤ RCLike.re (inner ℂ x x) - RCLike.re (inner ℂ (A x) x)
  rw [inner_self_eq_norm_sq,sq]
  exact sub_nonneg.mpr ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))))

/-- `checkEffect` is given by `two ho.nonneg (effect_order ho R.contraction)`. -/
def checkEffect (ho : R.observe.IsPositive) : Detector Bool H H :=
  two ho.nonneg (effect_order ho R.contraction)

theorem check_value (ho : R.observe.IsPositive) :
    ((checkEffect R ho).localLaw (prepared P R)).real {true} = (R.response P).re := by
  rw [Measure.real,Detector.local_apply _ _ (measurableSet_singleton true),
    ENNReal.toReal_ofReal (sq_nonneg _),← reduced_effect,checkEffect,two_effect,observed_response]

theorem realized_gap [FiniteDimensional ℂ H] (hi : ‖R.input‖ = 1)
    (ho : R.observe.IsPositive) (x y : X) :
    |(R.response (D x)).re - (R.response (D y)).re| ≤ During.operational G D x y := by
  have h := (recorded R D (checkEffect R ho) hi).bound x y (measurableSet_singleton true)
  rwa [check_value,check_value] at h

theorem operational_exact (G : ℝ) (x y : X) :
    During.operational G D x y = eventDistance G (D x) (D y) := by
  refine le_antisymm (During.operational_le G D x y) (csSup_le (Set.insert_nonempty _ _) ?_)
  rintro _ (rfl | ⟨H,hH,hI,hC,hF,R,hi,ho,rfl⟩)
  · exact During.operational_nonneg _ _ _ _
  exact realized_gap R D hi ho x y

theorem distance_exact (G : ℝ) (Q : Spectrum ι M) :
    During.distance G P Q = eventDistance G P Q := operational_exact id G P Q


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
