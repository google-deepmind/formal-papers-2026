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

public import Papers.quantum_learning_and_measurement.ReceiverSkyPhaseArcs

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The dimension-independent limit for three uses of one phase
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

variable {E F H K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A fixed complex linear map before or after a phase use can be absorbed
into these two coefficients. Only the final event probability is constrained. -/
def phaseUse (L R : E →ₗ[ℂ] F) (z : ℂ) (v : E) := L v+z • R v

/-- `queryProbability` is given by `‖phaseUse U V z (phaseUse C D z (phaseUse A B z x))‖^2`. -/
def queryProbability (x : E) (A B : E →ₗ[ℂ] F) (C D : F →ₗ[ℂ] H)
    (U V : H →ₗ[ℂ] K) (z : ℂ) :=
  ‖phaseUse U V z (phaseUse C D z (phaseUse A B z x))‖^2

theorem query_shadow (x : E) (A B : E →ₗ[ℂ] F) (C D : F →ₗ[ℂ] H)
    (U V : H →ₗ[ℂ] K) : cubeShadow (queryProbability x A B C D U V) := by
  let a := C (A x)
  let b := C (B x)+D (A x)
  let c := D (B x)
  have ht (z : ℂ) :
      phaseUse C D z (phaseUse A B z x) = a+z • b+z^2 • c := by
    unfold phaseUse a b c
    simp only [map_add,map_smul,smul_add,smul_smul,pow_two]
    abel
  have he : queryProbability x A B C D U V = fun z =>
      ‖powers3 (U a) (U b+V a) (U c+V b) (V c) z‖^2 := by
    funext z
    rw [queryProbability,ht,powers3,phaseUse]
    have h : z*z^2=z^3 := by ring
    simp only [map_add,map_smul,smul_add,smul_smul,h,← pow_two]
    congr 2
    abel
  rw [he]
  exact powers3_shadow _ _ _ _

theorem three_query_bound (x : E) (A B : E →ₗ[ℂ] F) (C D : F →ₗ[ℂ] H)
    (U V : H →ₗ[ℂ] K) {a p : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hb : unitProbability (queryProbability x A B C D U V))
    (hp : separatesArcs a (queryProbability x A B C D U V) p) :
    p ≤ (1+ripple (crest a) a)/2 :=
  arc_upper ha hu hb (query_shadow _ _ _ _ _ _ _) hp

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
