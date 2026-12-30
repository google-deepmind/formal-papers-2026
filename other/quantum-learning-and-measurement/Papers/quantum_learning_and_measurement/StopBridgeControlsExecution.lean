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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsNormalization

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Real
variable {d : ℝ → ℝ} {b ε : ℝ} {μ : ℝ → Measure ℝ}
variable {Q : Event → ℝ → ℝ}
/-- `Yields` is given by `∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α) (hx :
X.PosSemidef) (_ : X.trace = 1) (Q : Event → ℝ → ℝ) (h : Readout flex B (fun _ => X) Q), μ = (laws
h fun _ => hx).measure`. -/
def Yields (flex : Bool) (B : Multiset ℕ) (μ : ℝ → Measure ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α)
    (hx : X.PosSemidef) (_ : X.trace = 1) (Q : Event → ℝ → ℝ)
    (h : Readout flex B (fun _ => X) Q), μ = (laws h fun _ => hx).measure

theorem Yields.output (h : Yields flex B μ) : Output flex B μ := by
  obtain ⟨α,_,_,X,hx,ht,Q,h,rfl⟩ := h
  have hl := laws h (fun _ => hx)
  refine ⟨fun x => hl.probability x ?_,fun q => can_iff.mp ?_⟩
  · exact (total h (fun _ => hx) x).trans (by rw [ht,Complex.one_re])
  have he : histogram hl.measure q = fun y => Q (cell q y) :=
    funext fun y => funext fun x => hl.real_eq x (cell q y)
  rw [he]
  exact ⟨α,inferInstance,inferInstance,X,hx,ht,project h q⟩

/-- `achievable` is given by `{b | ∃ μ, Yields flex B μ ∧ ∀ θ, error d μ θ ≤ b}`. -/
def achievable (d : ℝ → ℝ) (flex : Bool) (B : Multiset ℕ) :=
  {b | ∃ μ, Yields flex B μ ∧ ∀ θ, error d μ θ ≤ b}

theorem lower (h : b ∈ achievable d flex B) : Guarantees d flex B b := by
  obtain ⟨μ,hm,hb⟩ := h
  exact .inr ⟨μ,hm.output,hb⟩

theorem lower_bound (hd : Loss d) (ht : Continuous d)
    (hc : Cap B n) (h : b ∈ achievable d flex B) :
    1 / (1 + rate flex n * energy B) ≤ b :=
  (lower h).lower hd ht hc

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
