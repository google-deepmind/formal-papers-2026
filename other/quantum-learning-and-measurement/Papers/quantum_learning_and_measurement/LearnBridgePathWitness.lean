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

public import Papers.quantum_learning_and_measurement.LearnBridgeBranchPrograms

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite coherent implementation of a selected event after any prefix
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}
open Readout (Budget)
open Control.Feedback (Stack exitAt enter branches exit_branches branches_small multiplex
    small_comp)
open Control.Probe (Op)
variable {I : Type} [Fintype I]

open scoped Classical in
/-- Fields of `Witness` for finite coherent implementation of a selected event after any prefix:
`R`, `Y`, `embed`, `system`, `accept`, `small`. -/
structure Witness (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- `Witness.R` has type `Type`. -/
  R : Type
  /-- `Witness.Y` has type `Type`. -/
  Y : Type
  [normR : NormedAddCommGroup R]
  [innerR : InnerProductSpace ℂ R]
  [completeR : CompleteSpace R]
  [finiteR : FiniteDimensional ℂ R]
  [normY : NormedAddCommGroup Y]
  [innerY : InnerProductSpace ℂ Y]
  [completeY : CompleteSpace Y]
  /-- `Witness.embed` has type `H →ₗᵢ[ℂ] R`. -/
  embed : H →ₗᵢ[ℂ] R
  /-- `Witness.system` has type `Program ι R`. -/
  system : Program ι R
  /-- `Witness.accept` has type `R →L[ℂ] Y`. -/
  accept : R →L[ℂ] Y
  /-- `Witness.small` has type `‖accept‖ ≤ 1`. -/
  small : ‖accept‖ ≤ 1

attribute [instance] Witness.normR Witness.innerR Witness.completeR Witness.finiteR
  Witness.normY Witness.innerY Witness.completeY

namespace Witness
variable (D : Witness ι H) (A : Budget ι G) (P : Spectrum ι M) (l r : ℝ) (v : Hold ι H)

open scoped Classical in
/-- `close` is given by `(((v.push D.embed.toContinuousLinearMap).advance D.system l r).push
D.accept)`. -/
def close := (((v.push D.embed.toContinuousLinearMap).advance D.system l r).push D.accept)

open scoped Classical in
/-- `run` is given by `value A P (D.close l r v)`. -/
def run := value A P (D.close l r v)

open scoped Classical in
/-- `single` in finite coherent implementation of a selected event after any prefix. -/
def single [FiniteDimensional ℂ H] (S : Program ι H)
    (B : H →L[ℂ] F) (hb : ‖B‖ ≤ 1) : Witness ι H where
  R := H
  Y := F
  embed := LinearIsometry.id
  system := S
  accept := B
  small := hb

open scoped Classical in
theorem single_run [FiniteDimensional ℂ H] (S : Program ι H)
    (B : H →L[ℂ] F) (hb : ‖B‖ ≤ 1) :
    (single S B hb).run A P l r v = value A P ((v.advance S l r).push B) := rfl

omit [CompleteSpace H] [Fintype ι] in
open scoped Classical in
theorem cap_le : (D.close l r v).cap ≤ v.cap := by
  change ‖D.accept‖ * (‖D.embed.toContinuousLinearMap‖ * v.cap) ≤ v.cap
  have hr := (D.embed.norm_toContinuousLinearMap_le)
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) v.nonnegative) D.small).trans
    (mul_le_of_le_one_left v.nonnegative hr)

omit [CompleteSpace H] in
open scoped Classical in
theorem run_bound : D.run A P l r v ≤ v.cap^2 * Real.exp (Receiver.growth M G) :=
  (value_bound A P _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (D.close l r v).nonnegative (D.cap_le l r v) _)
    (Real.exp_pos _).le)

omit [CompleteSpace H] in
open scoped Classical in
theorem event_gap {u : H} (hu : ‖u‖ = 1) (Q : Spectrum ι M) :
    |D.run A P 0 1 (Hold.start u) - D.run A Q 0 1 (Hold.start u)| ≤ eventDistance G P Q :=
  D.system.event_gap A P ((D.embed.norm_map u).trans hu) D.accept D.small Q


end Witness
end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
