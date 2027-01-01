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

public import Papers.quantum_learning_and_measurement.LearnBridgeEnvelope

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Construction of each pulse from its field without a propagator hypothesis
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x a : ℝ} {m n k : ℕ}
variable {M : Bath E a} {f : ℝ → ℝ} {j : Fin 3} {l r T : ℝ}

/-- `insertion` is given by `∫ t in Set.Ico l r, weighted M j f t`. -/
def insertion (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (l r : ℝ) :=
  ∫ t in Set.Ico l r, weighted M j f t

omit [CompleteSpace E] in
theorem Generator.local_integrable {F : ℝ → Op E} (h : Generator F a) (l r : ℝ) :
    IntegrableOn F (Set.Ico l r) := by
  simpa only [iter, mul_one] using h.integrable l r 0

theorem insertion_selfadjoint (M : Bath E a) (j : Fin 3) (hf : Envelope f) (l r : ℝ) :
    ContinuousLinearMap.adjoint (insertion M j f l r) = insertion M j f l r := by
  rw [← ContinuousLinearMap.star_eq_adjoint, insertion,
    star_integral (Generator.local_integrable (weighted_generator M j hf) l r)]
  exact setIntegral_congr_fun measurableSet_Ico fun t _ => weighted_star M j f t

omit [CompleteSpace E] in
theorem pulse_jet (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (l r : ℝ) :
    Jet (terms (generator M j f) l r) (insertion M j f l r) := by
  refine ⟨rfl, ?_⟩
  simp only [terms, iter, mul_one, generator, integral_smul, insertion]

/-- `makePulse` in construction of each pulse from its field without a propagator hypothesis. -/
def makePulse (M : Bath E a) (j : Fin 3) (hf : Envelope f) (side : Bool) (hlr : l ≤ r)
    (heq : a * (r - l) = R) : Pulse E R where
  side := side
  u := terms (generator M j f) l r
  D := insertion M j f l r
  control := heq ▸ (generator_limited M j hf).controlled ContinuousLinearMap.norm_id_le hlr
  jet := pulse_jet M j f l r
  hermitian := insertion_selfadjoint M j hf l r
  isometry := norm_preserving (generator_limited M j hf) (generator_skew M j f) hlr

/-- `cellPulse` has type `Pulse E (a*step T m)` in construction of each pulse from its field
without a propagator hypothesis. -/
def cellPulse (M : Bath E a) (j : Fin 3) (hf : Envelope f)
    (side : Bool) (hT : 0 < T) (i : Fin m) : Pulse E (a*step T m) :=
  makePulse M j hf side
    (show (i.val:ℝ)*step T m ≤ ((i.val:ℝ)+1)*step T m from
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (step_pos hT (Nat.zero_lt_of_lt i.isLt)).le)
    (by ring)

theorem cell_insertion (M : Bath E a) (j : Fin 3) (hf : Envelope f)
    (side : Bool) (hT : 0 < T) (i : Fin m) :
    (cellPulse M j hf side hT i).D = ∫ t in cell T i, weighted M j f t := rfl


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
