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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityPure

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
variable {H : Type} [Fintype H] {I : H → Type} [∀ h, Fintype (I h)]
  {X : H → Params p → Ket A}
/-- `evaluated` is given by `T.push (source (f θ) (X θ))`. -/
def evaluated (f : Θ → Mat D) (X : Θ → Mat A) (T : Operation (Entry D A) B)
    (θ : Θ) := T.push (source (f θ) (X θ))

/-- `amplitude` is given by `WithLp.toLp 2 (plug (T.op i) (f θ) *ᵥ (x θ).ofLp)`. -/
def amplitude (f : Θ → Mat D) (x : Θ → Ket A) (T : Operation (Entry D A) B)
    (i : T.aux) (θ : Θ) : Ket B :=
  WithLp.toLp 2 (plug (T.op i) (f θ) *ᵥ (x θ).ofLp)

/-- `branch` is given by `state (amplitude f x T i θ)`. -/
def branch (f : Θ → Mat D) (x : Θ → Ket A) (T : Operation (Entry D A) B)
    (i : T.aux) (θ : Θ) :=
  state (amplitude f x T i θ)

omit [DecidableEq A] [DecidableEq B] [DecidableEq D] [Fintype B] in
theorem refine_state (f : Θ → Mat D) (x : Θ → Ket A) (T : Operation (Entry D A) B)
    (θ : Θ) :
    evaluated f (state ∘ x) T θ = ∑ i, branch f x T i θ :=
  sum_congr rfl fun i _ => plug_state (T.op i) _ _

omit [DecidableEq A] [DecidableEq B] [DecidableEq D] in
theorem refine_mass (f : Θ → Mat D) (x : Θ → Ket A) (T : Operation (Entry D A) B)
    (θ : Θ) :
    (evaluated f (state ∘ x) T θ).trace.re = ∑ i, ‖amplitude f x T i θ‖^2 := by
  rw [refine_state,Matrix.trace_sum,Complex.re_sum]
  exact sum_congr rfl fun i _ => state_trace _

variable (C : ∀ h, I h → Operation (Entry (Direction p) A) B)

/-- `refineAmp` is given by `amplitude (Star.U p) (X z.1) (C z.1 z.2.1) z.2.2`. -/
def refineAmp (X : H → Params p → Ket A) (z : Σ h, Labels (C h)) :=
  amplitude (Star.U p) (X z.1) (C z.1 z.2.1) z.2.2

omit [DecidableEq A] in
theorem refine_query (hx : Scheduled p ks X) (hc : ∀ h, Normalized (C h))
    (hk : Fintype.card B ≤ k + 1) : Scheduled p (ks ++ [k]) (refineAmp C X) := by
  classical
  choose r L J _ h using fun a => (hc a).dilation
  have hb : finrank ℂ (Ket B) ≤ k+1 := by simpa only [Ket,finrank_euclideanSpace] using hk
  have hh := hx.call (B:=fun a => Labels (C a)) (W:=fun a => Ket (Fin (r a)))
    (fun a => encoder (h a).probe) (fun a => decoder (h a).readout) hb
  convert hh using 1
  funext z θ
  exact (instrument (h z.1) z.2 (X z.1 θ) θ).symm

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
