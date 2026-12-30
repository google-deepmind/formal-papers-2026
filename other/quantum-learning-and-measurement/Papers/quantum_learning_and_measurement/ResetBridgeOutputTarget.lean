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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputAxes

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}
variable [DecidableEq ι]

omit [DecidableEq b] in
theorem path_channel {P : ω → Matrix b a ℂ} (hp : ∑ i, (P i)ᴴ * P i = 1) :
    CPTP (decode (output P)) := by
  rw [← picture_apply,decode_picture]
  exact ⟨Radius.Slot.applyK_positive _, channelMap_trace hp⟩

/-- `specimen` is given by `decode (outer (attach a C) (attach a C))`. -/
def specimen (a : Type) [Fintype a] [DecidableEq a] (C : Mat n) :
    Operation a (a × n × n) :=
  decode (outer (attach a C) (attach a C))

/-- `changes` is given by `decode (deriv (fun z => desired a m C u H (Pi.single j z)) 0)`. -/
def changes (a : Type) [Fintype a] [DecidableEq a] (m : ℕ) (C : Mat n)
    (u : ι ↪ Fin p) (H : ι → Mat n) (j : Fin p) : Operation a (a × n × n) :=
  decode (deriv (fun z => desired a m C u H (Pi.single j z)) 0)

theorem specimen_channel (a : Type) [Fintype a] [DecidableEq a] (hs : Suitable C H) :
    CPTP (specimen a C) := by
  have ht := target_isometry (a := a) hs.state (V := (1:Mat n)) (by simp) 1
  rw [target_one] at ht
  have hp := path_channel (P := fun _ : Unit => attach a C) (by rw [Fintype.sum_unique,ht])
  rw [output,Fintype.sum_unique] at hp
  exact hp

theorem local_target (hs : Suitable C H) (u : ι ↪ Fin p) {R : Paths n a (a × n × n) ω m}
    (he : ∀ θ, experiment R u H θ = desired a m C u H θ) :
    Local (sensor u H) (specimen a C) (changes a m C u H) (repeatOutput R) := by
  refine ⟨?_,?_⟩
  · change experiment R u H 0 = _
    rw [he,desired,sensor_zero,target_one,specimen,picture_decode]
  intro i
  change HasDerivAt (fun z => experiment R u H (Pi.single i z)) _ _
  simp only [he,changes,picture_decode]
  exact (desired_differentiable a hs m u i).hasDerivAt

omit [DecidableEq ι] in
theorem local_matches {R : Paths n a (a × n × n) ω m}
    (hl : Local (sensor u H) (specimen a C) (changes a m C u H) (repeatOutput R)) :
    Matches R C u H := by
  refine ⟨hl.1.trans ?_,fun i => (hl.2 i).deriv.trans ?_⟩
  · rw [desired,sensor_zero,target_one,specimen,picture_decode]
  exact picture_decode _

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
