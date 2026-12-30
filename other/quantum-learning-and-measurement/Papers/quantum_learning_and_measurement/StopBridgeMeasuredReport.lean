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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredOutput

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
open Phase.Certification.Integrated.Cuts.Sequential
variable [DecidableEq α] [DecidableEq β]
/-- The quantum output at one permitted duration, including an additional
classical readout. Its total trace can depend on the supplied slots. -/
structure Report (β : Type) [Fintype β] [DecidableEq β] where
  /-- `Report.events` has type `Events`. -/
  events : Events
  /-- `Report.system` has type `events.X → Register`. -/
  system : events.X → Register
  /-- `Report.map` has type `∀ i, Operation β (system i).X`. -/
  map : ∀ i, Operation β (system i).X
  /-- `Report.integrable` has type `Integrable (fun i => (map i).pull 1) events.mass`. -/
  integrable : Integrable (fun i => (map i).pull 1) events.mass

namespace Report
variable {R : Family Ω E} (M : Report β)

/-- `effect` is given by `∫ i, (M.map i).pull 1 ∂M.events.mass`. -/
def effect : Mat β := ∫ i, (M.map i).pull 1 ∂M.events.mass

/-- `output` is given by `(M.map i).push (Y x)`. -/
def output (Y : E → Mat β) (i : M.events.X) (x : E) := (M.map i).push (Y x)

/-- `expected` is given by `Aggregate M.events.mass G`. -/
def expected (G : M.events.X → Ω → E → ℝ) := Aggregate M.events.mass G

/-- `Measurable` is given by `∀ y x, AEStronglyMeasurable (fun i => G i y x) M.events.mass`. -/
def Measurable (G : M.events.X → Ω → E → ℝ) :=
  ∀ y x, AEStronglyMeasurable (fun i => G i y x) M.events.mass

theorem compress {G : M.events.X → Ω → E → ℝ} (hc : Closed R) (hr : Scalable R)
    (hm : M.Measurable G) (hx : ∀ x, (X x).PosSemidef)
    (hw : W.FG) (hs : ∀ i, M.events.good i → ∀ y, G i y ∈ W)
    (h : ∀ i, M.events.good i → Distribution (fun x => X x ⊗ₖ M.output Y i x) (G i))
    (hr' : ∀ i, M.events.good i → R (fun x => X x ⊗ₖ M.output Y i x) (G i)) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (D : Operation β B),
      D.pull 1 = M.effect ∧ R (fun x => X x ⊗ₖ D.push (Y x)) (M.expected G) :=
  Packet.compress (A:=fun i => (M.system i).X) (C:=M.map)
    hc hr M.integrable M.events.full hm hx hw hs h hr'

theorem mean (Y : E → Mat β) (x : E) :
    (∫ i, (M.output Y i x).trace.re ∂M.events.mass) = rp M.effect (Y x) := by
  let L := (pairMap (Y x)).toContinuousLinearMap
  have he (i : M.events.X) : (M.output Y i x).trace.re = L ((M.map i).pull 1) := by
    change ((M.map i).push _).trace.re = rp (Y x) _
    rw [Operation.trace_push,rp_comm]
    rfl
  simp_rw [he]
  rw [L.integral_comp_comm M.integrable,rp_comm]
  rfl

end Report
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
