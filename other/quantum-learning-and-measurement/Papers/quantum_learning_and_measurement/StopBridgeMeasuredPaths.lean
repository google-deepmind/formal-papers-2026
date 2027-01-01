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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredComplete
public import Papers.quantum_learning_and_measurement.StopBridgeDyadPrice
public import Papers.quantum_learning_and_measurement.ResetBridgeRenewDetect

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Schedules
open QuantumLearning.Reset.Precision
variable {I : Type} {Q : I → Submodule ℝ (E → ℝ)} {S : Set (List I)} {i : I}
  {B : Declared.Blocks I E} [DecidableEq α]
/-- `expand` in the companion construction. -/
def expand (Q : I → Submodule ℝ (E → ℝ)) :
    Submodule ℝ (E → ℝ) → List I → Submodule ℝ (E → ℝ)
  | W, [] => W
  | W, i :: l => expand Q (W * Q i) l

/-- `along` is given by `⨆ l : S, expand Q W l.val`. -/
def along (Q : I → Submodule ℝ (E → ℝ)) (W : Submodule ℝ (E → ℝ))
    (S : Set (List I)) := ⨆ l : S, expand Q W l.val

theorem expand_fg (hq : ∀ i, (Q i).FG) (hw : W.FG) (l : List I) :
    (expand Q W l).FG := by
  induction l generalizing W with
  | nil => exact hw
  | cons i _ ih => exact ih (hw.mul (hq i))

theorem along_fg (hq : ∀ i, (Q i).FG) (hw : W.FG) (hs : S.Finite) :
    (along Q W S).FG := by
  let _ := hs.fintype
  exact Submodule.fg_iSup _ fun l => expand_fg hq hw l.val

theorem terminal (Q : I → Submodule ℝ (E → ℝ)) (W : Submodule ℝ (E → ℝ)) (h : [] ∈ S) :
    W ≤ along Q W S :=
  le_iSup (fun l : S => expand Q W l.val) ⟨[],h⟩

theorem advance (Q : I → Submodule ℝ (E → ℝ)) (W : Submodule ℝ (E → ℝ)) (S : Set (List I))
    (i : I) : along Q (W * Q i) (Declared.after S i) ≤ along Q W S :=
  iSup_le fun l => le_iSup (fun l : S => expand Q W l.val) ⟨i::l.val,l.prop⟩

theorem finite_after (hs : S.Finite) (i : I) : (Declared.after S i).Finite :=
  hs.preimage (show Set.InjOn (List.cons i) _ from fun _ _ _ _ h => (List.cons.inj h).2)

end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
