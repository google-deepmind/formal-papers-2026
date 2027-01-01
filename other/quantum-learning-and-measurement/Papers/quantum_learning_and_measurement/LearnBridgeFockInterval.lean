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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Unitary limits on arbitrary subintervals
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
namespace Tower
variable (T : Tower H a) {s : ℝ}

/-- `travel` is given by `T.propagator t * star (T.propagator s)`. -/
def travel (s t : ℝ) := T.propagator t * star (T.propagator s)

theorem at_zero : T.propagator 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  refine tendsto_nhds_unique (T.converges (le_refl 0) u) ?_
  have h (k : ℕ) : T.approx k 0 = 1 := by
    have he := (T.bounded k).integral_eq (le_refl 0)
    simp only [Set.Ico_self,setIntegral_empty] at he
    exact sub_eq_zero.mp he.symm
  simp_rw [h]
  exact tendsto_const_nhds

theorem travel_full (t : ℝ) : T.travel 0 t = T.propagator t := by
  rw [travel,T.at_zero,star_one,mul_one]

theorem travel_zero (hs : 0 ≤ s) : T.travel s s = 1 := T.right hs

theorem travel_split (ht : 0 ≤ t) (s r : ℝ) :
    T.travel s r = T.travel t r * T.travel s t := by
  simp only [travel,mul_assoc,← mul_assoc (star (T.propagator t)) (T.propagator t),
    T.left ht,one_mul]

theorem travel_adjoint (s t : ℝ) : star (T.travel s t) = T.travel t s := by
  rw [travel,star_mul,star_star,travel]

theorem travel_norm (hs : 0 ≤ s) (ht : 0 ≤ t) (v : H) : ‖T.travel s t v‖ = ‖v‖ := by
  have he : star (T.travel s t) * T.travel s t = 1 := by
    rw [T.travel_adjoint,← T.travel_split ht,T.travel_zero hs]
  have hu : ‖T.travel s t v‖^2 = ‖v‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun L : Op H => RCLike.re (inner ℂ v (L v))) he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hu

theorem finite_travel (hs : 0 ≤ s) (ht : s ≤ t) (k : ℕ) :
    evolve (T.drive k) s t = T.approx k t * star (T.approx k s) := by
  have he : T.approx k t = evolve (T.drive k) s t * T.approx k s :=
    ContinuousLinearMap.ext (evolve_split (T.bounded k) hs ht)
  rw [he,mul_assoc,show T.approx k s * star (T.approx k s) = 1 from
    unitary (T.bounded k) (T.skew k) hs,mul_one]


end Tower
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
