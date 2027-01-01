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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityWidths

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
open MeasurablePolicy MeasureTheory
open QuantumLearning.Reset.Reuse.Records
variable {W : Submodule ℝ (Θ → ℝ)}
/-- `stage` is given by `coordinates (choiOp ∘ f) * W`. -/
def stage (f : Θ → Mat D) (W : Submodule ℝ (Θ → ℝ)) :=
  coordinates (choiOp ∘ f) * W

/-- `family` in the companion construction. -/
def family (f : Θ → Mat D) :
    List ℕ → Submodule ℝ (Θ → ℝ) → Submodule ℝ (Θ → ℝ)
  | [], W => stage f W
  | _::ks, W => family f ks (stage f W)

omit [DecidableEq D] in
omit [Fintype D] in
theorem stage_fg [Finite D] (f : Θ → Mat D) (hw : W.FG) : (stage f W).FG := by
  let _ := Fintype.ofFinite D
  exact (coordinates_fg _).mul hw

omit [DecidableEq D] in
omit [Fintype D] in
theorem family_fg [Finite D] (f : Θ → Mat D) (ks : List ℕ) (hw : W.FG) : (family f ks W).FG := by
  let _ := Fintype.ofFinite D
  induction ks generalizing W with
  | nil => exact stage_fg _ hw
  | cons k ks ih => exact ih (stage_fg _ hw)

omit [DecidableEq D] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem stage_mem (f : Θ → Mat D) (hx : Contains W X) (T : Operation (Entry D A) B) :
    Contains (stage f W) (evaluated f X T) :=
  ((contains (choiOp ∘ f)).tensor hx).push T

theorem Plan.contains (h : Plan f Ω ks X P) (hx : Contains W X) (y : Ω) :
    P y ∈ family f ks W := by
  induction h generalizing W with
  | @last A _ _ X C hc =>
    exact stage_mem f hx (C y) (read Unit)
  | @step A I _ _ _ k ks X C Q hc _ ih =>
    change (fun x => ∑ i, Q i y x) ∈ _
    rw [show (fun x => ∑ i, Q i y x) = ∑ i, Q i y by funext x; rw [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun i _ => ih i (stage_mem f hx (C i))

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
