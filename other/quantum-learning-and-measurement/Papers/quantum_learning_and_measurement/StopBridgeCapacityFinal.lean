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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityReadout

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
variable {M : Report (Entry D A)} {Q : M.events.X → Ω → Θ → ℝ}
variable {F : ∀ i : M.events.X, Ω → Mat (M.system i).X}
/-- `measured` is given by `rp (F i y) (evaluated f X (M.map i) θ)`. -/
def measured (f : Θ → Mat D) (X : Θ → Mat A)
    (M : Report (Entry D A)) (F : ∀ i : M.events.X, Ω → Mat (M.system i).X)
    (i : M.events.X) (y : Ω) (θ : Θ) :=
  rp (F i y) (evaluated f X (M.map i) θ)

theorem measured_integrable (hx : ∀ θ, (X θ).PosSemidef)
    (hh : ∀ i, M.events.good i → POVM (F i))
    (hm : M.Measurable (measured f X M F))
    (y : Ω) (θ : Θ) : Integrable (fun i => measured f X M F i y θ) M.events.mass := by
  have hi := (pairMap (source (f θ) (X θ))).toContinuousLinearMap.integrable_comp M.integrable
  refine hi.mono' (hm y θ) ?_
  filter_upwards [M.events.full] with i hi
  change ‖measured f X M F i y θ‖ ≤ rp (source (f θ) (X θ)) ((M.map i).pull 1)
  rw [rp_comm,rp,← (M.map i).trace_push]
  exact (MeasurablePolicy.Distribution.read (hh i hi)
    (evaluated_psd (f:=f) (M.map i) hx)).dom y θ

omit [Fintype Ω] in
theorem measured_span (f : Θ → Mat D) (X : Θ → Mat A) (M : Report (Entry D A))
    (F : ∀ i : M.events.X, Ω → Mat (M.system i).X) (i : M.events.X) (y : Ω) :
    measured f X M F i y ∈ stage f (coordinates X) :=
  (stage_mem f (contains X) (M.map i)).read (F i y)

omit [Fintype Ω] in
theorem measured_pull (f : Θ → Mat D) (X : Θ → Mat A) (M : Report (Entry D A))
    (F : ∀ i : M.events.X, Ω → Mat (M.system i).X) (i : M.events.X) (y : Ω) (θ : Θ) :
    measured f X M F i y θ = rp ((M.map i).pull (F i y)) (source (f θ) (X θ)) :=
  congrArg Complex.re ((M.map i).pairing _ _).symm

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
