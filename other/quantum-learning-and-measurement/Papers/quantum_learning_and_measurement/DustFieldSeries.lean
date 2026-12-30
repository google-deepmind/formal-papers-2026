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

public import Papers.quantum_learning_and_measurement.DustFieldSnapshot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The second and fourth coefficients of the independent series calculation
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


/-- `c2` is given by `z * (a/2) + v*v + (a/2)*z`. -/
def c2 (z v a : ℂ) := z * (a/2) + v*v + (a/2)*z
/-- `c4` is given by `z*(s/24) + v*(j/6) + (a/2)*(a/2) + (j/6)*v + (s/24)*z`. -/
def c4 (z v a j s : ℂ) := z*(s/24) + v*(j/6) + (a/2)*(a/2) + (j/6)*v + (s/24)*z

theorem convolution (x : Track) (t : ℝ) (m : ℂ) :
    2*m*c2 (x.z t) (x.v t) (x.a t) = strain m x t ∧
    12*m*c4 (x.z t) (x.v t) (x.a t) (x.j t) (x.s t) = field m x t := by
  unfold c2 c4 strain field
  constructor <;> ring

/-- `series1` is given by `-3/2*(2*g)*f/q`. -/
def series1 (q g f : ℝ) := -3/2*(2*g)*f/q
/-- `series2` is given by `((-5/2)*(2*g)*series1 q g f + (-3)*k*f)/(2*q)`. -/
def series2 (q g k f : ℝ) :=
  ((-5/2)*(2*g)*series1 q g f + (-3)*k*f)/(2*q)

theorem binomial (q g k : ℝ) (hp : 0 < q) :
    series1 q g (1/(Real.sqrt q)^3) = -3*g/(Real.sqrt q)^5 ∧
    series2 q g k (1/(Real.sqrt q)^3) =
      (15*g^2/(Real.sqrt q)^7 - 3*k/(Real.sqrt q)^5)/2 := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  unfold series2 series1
  constructor
  · field_simp
    rw [he]
  · field_simp
    rw [show (Real.sqrt q)^4 = q^2 by rw [show 4 = 2*2 by decide,pow_mul,he],he]
    ring

theorem force_coefficients (m r u a f f₁ f₂ : ℝ) :
    m*r*f/2 = m*(r*f)/2 ∧
    m*((r*f₁ + u*f)/6) = m*(u*f + r*f₁)/6 ∧
    m*(r*(f₂/2)+u*f₁+(a/2)*f)/12 = m*(a*f+2*u*f₁+r*f₂)/24 := by
  refine ⟨?_,?_,?_⟩ <;> ring

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
