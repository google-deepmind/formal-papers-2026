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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotMatch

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

variable {U : Mat D} {F : Operation (Slots m D) (B × A)}

/-- `testInput` in the companion construction. -/
def testInput (B : Type) (X : Mat (A × R)) : Operation (B × A) (B × R) where
  toFun C := applyWith C X
  map_add' C E := by ext i j; simp [applyWith,add_mul,sum_add_distrib]
  map_smul' c C := by ext i j; simp [applyWith,Finset.mul_sum,mul_assoc]

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
omit [Fintype A] in
theorem through [Finite A] {H G : Mat D → Mat A} (h : Matches U H G) (T : Operation A B) :
    Matches U (T ∘ H) (T ∘ G) := by
  let _ := Fintype.ofFinite A
  refine ⟨congrArg T h.1,?_⟩
  intro E _ _ x f hf hv hd
  obtain ⟨L,hl,hr⟩ := h.2 E x f hf hv hd
  let C := (LinearMap.toContinuousLinearMap T).restrictScalars ℝ
  exact ⟨_,C.hasFDerivAt.comp x hl,C.hasFDerivAt.comp x hr⟩

omit [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] in
omit [Fintype B] in
theorem reference [Finite B] {H G : Mat D → Mat (B × A)} (h : Matches U H G) (X : Mat (A × R)) :
    Matches U (fun V => applyWith (H V) X) (fun V => applyWith (G V) X) := by
  let _ := Fintype.ofFinite B
  exact through h (testInput B X)

omit [Fintype A] [DecidableEq B] in
theorem installed {S : Simulator D A B} (hS : S.transform = average U F) :
    S.install m U = effective U F := by
  funext V
  rw [Simulator.install,← S.linear,hS]
  rfl

omit [DecidableEq B] in
theorem simultaneous {S : Simulator D A B} (hS : S.transform = average U F)
    (hm : 0 < m) (hu : Uᴴ * U = 1) :
    Matches U (S.install m U) (original F) ∧
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Mat (A × R)),
      Matches U (fun V => applyWith (S.install m U V) X)
        (fun V => applyWith (original F V) X) := by
  classical
  rw [installed hS]
  exact ⟨local_match hm hu F,fun _ _ _ X => reference (local_match hm hu F) X⟩

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
