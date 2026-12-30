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

public import Papers.quantum_learning_and_measurement.LearnBridgeDensityOutput
public import Papers.quantum_learning_and_measurement.LearnBridgeFockDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Distance as the supremum of half trace norms of Gaussian receiver outputs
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
open QuantumLearning.Control.Density (half half_bound half_attained)
variable (Q : Spectrum ι M) [FiniteDimensional ℂ H]

theorem response_le_half (ho : R.observe.IsPositive) :
    |(R.response P).re - (R.response Q).re| ≤ half (prepared P R) (prepared Q R) := by
  rw [← observed_response,← observed_response]
  exact half_bound _ _ ((prepared_norm P R).trans (prepared_norm Q R).symm) ho R.contraction

theorem half_le_distance (hi : ‖R.input‖ = 1) :
    half (prepared P R) (prepared Q R) ≤ During.distance G P Q := by
  obtain ⟨A,ha,h⟩ := half_attained _ _ ((prepared_norm P R).trans (prepared_norm Q R).symm)
  let U := {R with observe := A, contraction := ha.norm_le}
  have he (P : Spectrum ι M) : prepared P U = prepared P R :=
    tendsto_nhds_unique (strong_vacuum P U) (strong_vacuum P R)
  have hh := U.le_eventDistance hi (ContinuousLinearMap.nonneg_iff_isPositive.mp ha.nonneg) P Q
  rw [← observed_response,← observed_response,he,he] at hh
  rw [← h,distance_exact]
  exact hh

/-- `outputs` has type `Set ℝ` in distance as the supremum of half trace norms of Gaussian
receiver outputs. -/
def outputs (G : ℝ) (P Q : Spectrum ι M) : Set ℝ :=
  insert 0 {x | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H) (R : Receiver ι H G),
    ‖R.input‖ = 1 ∧ x = half (prepared P R) (prepared Q R)}

theorem distance_trace (G : ℝ) : During.distance G P Q = sSup (outputs G P Q) := by
  have hu : During.distance G P Q ∈ upperBounds (outputs G P Q) := by
    rintro _ (rfl | ⟨H,hH,hI,hC,hF,R,hi,rfl⟩)
    · exact During.operational_nonneg _ _ _ _
    exact half_le_distance P R Q hi
  refine le_antisymm ?_ (csSup_le (Set.insert_nonempty _ _) hu)
  rw [distance_exact]
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨H,hH,hI,hC,hF,R,hi,ho,rfl⟩)
  · exact le_csSup ⟨_,hu⟩ (Set.mem_insert _ _)
  exact (response_le_half P R Q ho).trans
    (le_csSup ⟨_,hu⟩ (Or.inr ⟨H,_,_,_,inferInstance,R,hi,rfl⟩))


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
