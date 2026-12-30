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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordSilent

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}

namespace RawTest
variable (M : RawTest V k Y)

open Classical in
/-- `clean` is given by `if Silent V k (M.used y) (M.law.density y) then M.law.density y else 0`.
-/
def clean (y : Y) :=
  if Silent V k (M.used y) (M.law.density y) then M.law.density y else 0

omit [Nonempty n] in
theorem ae_clean : M.clean =ᵐ[M.law.reference] M.law.density := by
  filter_upwards [M.ae_silent] with y hy
  simp [clean,hy]

omit [Nonempty n] in
theorem clean_integrable : Integrable M.clean M.law.reference :=
  M.law.integrable.congr M.ae_clean.symm

omit [Nonempty n] in
theorem clean_psd (y : Y) : (M.clean y).PosSemidef := by
  unfold clean
  split
  · exact M.law.psd _
  · exact .zero

omit [Nonempty n] in
theorem clean_silent (y : Y) : Silent V k (M.used y) (M.clean y) := by
  unfold clean
  split
  · assumption
  · intro X _
    simp [rp]

omit [Nonempty n] in
theorem clean_total : _root_.Papers.quantum_learning_and_measurement.Phase.normalized V (∫ y,
    M.clean y ∂M.law.reference) := by
  rw [integral_congr_ae M.ae_clean,M.law.total]
  exact M.total

omit [Nonempty n] in
theorem recover (T : Batch n k) {s : Set Y} (hs : MeasurableSet s) :
    (∫ y in s, responses M.clean T y ∂M.law.reference) = rp (M.op s) (tensor T) := by
  refine Eq.trans ?_ (M.law.read (tensor T) hs)
  exact setIntegral_congr_ae hs (M.ae_clean.mono fun _ h _ => congrArg (fun A => rp A _) h)

omit [Nonempty n] in
theorem kernel : Kernel V M.law.reference (responses M.clean) M.used :=
  kernel_of_positive M.clean_integrable M.clean_psd M.clean_total M.count
    (fun _ _ ht hs y => silent_response (M.clean_silent y) ht hs)

end RawTest

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
