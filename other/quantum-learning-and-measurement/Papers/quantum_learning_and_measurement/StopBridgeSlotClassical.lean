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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotDiagonal

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {U : Mat D} {F : Operation (Slots m D) B} {H : B → Mat (Slots m D)}

variable {p : ℕ} {f : (Fin p → ℝ) → Mat D} {Z : Option (Fin p) → Mat D}

/-- `PreservesRecord` in the companion construction. -/
def PreservesRecord (S : Simulator D Unit B) (U : Mat D) (H : B → Mat (Slots m D)) :=
  ∀ (p : ℕ) (f : (Fin p → ℝ) → Mat D) (Z : Option (Fin p) → Mat D),
    Sensor f Z → f 0 = U →
    probabilities S m U U = outputLaw H f 0 ∧
      ∀ (i : Fin p) (b : B), ∃ d : ℝ,
        HasDerivAt (fun t : ℝ => probabilities S m U (f (Pi.single i t)) b) d 0 ∧
        HasDerivAt (fun t : ℝ => outputLaw H f (Pi.single i t) b) d 0

theorem classical_record {S : Simulator D Unit B}
    (h : Matches U (source ∘ S.install m U) (original (record H))) :
    PreservesRecord S U H := by
  intro p f Z hf hu
  constructor
  · funext b
    unfold probabilities outputLaw
    rw [hu,← read_record]
    exact congrArg (read b) h.1
  intro i b
  obtain ⟨d,hl,hr⟩ := read_match h hf hu i b
  simp only [read_record] at hr
  exact ⟨d,hl,hr⟩

theorem classical_literal (ht : JointTester H) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D Unit B, Fintype.card S.R ≤ Fintype.card D ∧
      (∀ C : Mat (D × D), source (S.transform C) =
        (m:ℂ)⁻¹ • ∑ i : Fin m, record H (tensor (Function.update (fun _ => choiOp U) i C))) ∧
      PreservesRecord S U H := by
  obtain ⟨S,hr,hs,hc⟩ := (tester_experiment ht).simulator hm hu
  exact ⟨S,hr,hs,classical_record hc⟩

omit [DecidableEq B] in
theorem classical_slot (ht : JointTester H) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D Unit B, Fintype.card S.R ≤ Fintype.card D ∧
      PreservesRecord S U H := by
  classical
  obtain ⟨S,hr,_,hc⟩ := classical_literal ht hm hu
  exact ⟨S,hr,hc⟩

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
