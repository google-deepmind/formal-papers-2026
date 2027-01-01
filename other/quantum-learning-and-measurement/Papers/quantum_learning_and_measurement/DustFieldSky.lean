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

public import Papers.quantum_learning_and_measurement.DustFieldPlanets
public import Papers.quantum_learning_and_measurement.DustFieldRelative

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Derivatives in a fixed pair of sky directions
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


/-- Abbreviation for `Fin 3 → ℂ`. -/
abbrev Basis := Fin 3 → ℂ

/-- `project` is given by `∑ i, b i * (x i t:ℂ)`. -/
def project (b : Basis) (x : XYZ) (t : ℝ) := ∑ i, b i * (x i t:ℂ)

theorem project_motion {x v : XYZ} {t : ℝ} (b : Basis) (h : Moves x v t) :
    HasDerivAt (project b x) (project b v t) t :=
  HasDerivAt.fun_sum (fun i _ => (h i).ofReal_comp.const_mul (b i))

/-- Fields of `LocalTrack` for derivatives in a fixed pair of sky directions: `position`,
`velocity`, `acceleration`, `jerk`. -/
structure LocalTrack (x : Track) (t : ℝ) : Prop where
  /-- `LocalTrack.position` has type `HasDerivAt x.z (x.v t) t`. -/
  position : HasDerivAt x.z (x.v t) t
  /-- `LocalTrack.velocity` has type `HasDerivAt x.v (x.a t) t`. -/
  velocity : HasDerivAt x.v (x.a t) t
  /-- `LocalTrack.acceleration` has type `HasDerivAt x.a (x.j t) t`. -/
  acceleration : HasDerivAt x.a (x.j t) t
  /-- `LocalTrack.jerk` has type `HasDerivAt x.j (x.s t) t`. -/
  jerk : HasDerivAt x.j (x.s t) t

variable {ι : Type*} [DecidableEq ι]

/-- `skyPath` is given by `⟨project b (x i),project b (v i),project b (planets bodies m x i),
project b (rates bodies m x v i),project b (changes bodies m x v i)⟩`. -/
def skyPath (b : Basis) (bodies : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (i : ι) : Track :=
  ⟨project b (x i),project b (v i),project b (planets bodies m x i),
    project b (rates bodies m x v i),project b (changes bodies m x v i)⟩

variable {bodies : Finset ι} {m : ι → ℝ} {x v : ι → XYZ} {t : ℝ}

theorem projected_at (b : Basis) (h : Dynamics bodies m x v t) {i : ι} (hi : i ∈ bodies) :
    LocalTrack (skyPath b bodies m x v i) t :=
  ⟨project_motion b (h.position i hi),project_motion b (h.velocity i hi),
    project_motion b (derivatives h hi).1,project_motion b (derivatives h hi).2⟩

theorem projected (b : Basis) (h : ∀ t, Dynamics bodies m x v t) {i : ι} (hi : i ∈ bodies) :
    Regular (skyPath b bodies m x v i) :=
  ⟨fun t => (projected_at b (h t) hi).position,fun t => (projected_at b (h t) hi).velocity,
    fun t => (projected_at b (h t) hi).acceleration,fun t => (projected_at b (h t) hi).jerk⟩

/-- `coefficients` is given by `(m i:ℂ)/(c^4 * (D:ℂ))`. -/
def coefficients (m : ι → ℝ) (c D : ℝ) (i : ι) : ℂ := (m i:ℂ)/(c^4 * (D:ℂ))

theorem system_radiates (b : Basis) (h : ∀ t, Dynamics bodies m x v t) (c D : ℝ) :
    Radiates (collect bodies (coefficients m c D) (skyPath b bodies m x v) moment)
      (collect bodies (coefficients m c D) (skyPath b bodies m x v) field) :=
  radiates bodies _ (fun _ hi => projected b h hi)

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
