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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqRegister

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recording unnormalised conditional states in a single coherent control
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh

universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

open Stationary.Boson (divisor shrink shrink_small shrink_cancel)
open Stationary.Boson.Dilation (Cell Register store recover)
open Probe Setting Readout Volterra Joint Feedback
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {l b t r c : ℝ}
variable {v : ∀ x, Joint (M x).E H}

open scoped Classical in
/-- `Tracked` has type `Prop` in recording unnormalised conditional states in a single coherent
control. -/
def Tracked (M : X → Device.{u} a) (t : ℝ) (v : ∀ x, Joint (M x).E H) : Prop :=
  ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
    (_ : CompleteSpace L) (_ : FiniteDimensional ℂ L) (S : Bath L 1) (W : L →L[ℂ] H),
    ∀ x, v x = send W (outgoing (M x).bath S 0 t (atom (M x).bath.e S.e))

namespace Tracked

open scoped Classical in
/-- `idle` in recording unnormalised conditional states in a single coherent control. -/
def idle {u : H} (hu : ‖u‖ = 1) : Bath H 1 where
  e := u
  unit := hu
  field _ _ := 0
  hermitian := by simp
  bochner _ := stronglyMeasurable_const
  bound := by simp

open scoped Classical in
theorem start [FiniteDimensional ℂ H] {u : H} (hu : ‖u‖ = 1) :
    Tracked M 0 (fun x => atom (M x).bath.e u) := by
  refine ⟨H,_,_,inferInstance,inferInstance,idle hu,1,fun x => ?_⟩
  rw [send_one,outgoing,evolve,Series.value,tsum_eq_single 0]
  · rw [pow_zero,one_smul,terms,iter]
    rfl
  intro n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [terms,iter]

omit [CompleteSpace H] [CompleteSpace F] in
open scoped Classical in
theorem push (h : Tracked M t v) (W : H →L[ℂ] F) :
    Tracked M t (fun x => send W (v x)) := by
  obtain ⟨L,nL,iL,cL,dL,S,B,hv⟩ := h
  refine ⟨L,nL,iL,cL,dL,S,W.comp B,fun x => ?_⟩
  dsimp only
  rw [hv x,send_comp]

open scoped Classical in
theorem advance [FiniteDimensional ℂ H] (h : Tracked M t v) (U : Bath H 1)
    (ht : 0 ≤ t) (hr : t ≤ r) :
    Tracked M r (fun x => outgoing (M x).bath U t r (v x)) := by
  obtain ⟨L,nL,iL,cL,dL,S,W,hv⟩ := h
  refine ⟨Register L H,_,_,inferInstance,inferInstance, Whole.join S W U t,
    Stationary.Boson.Dilation.extract W,fun x => ?_⟩
  dsimp only
  rw [hv x,← Whole.evolved S W U (M x).bath ht hr,send_atom]
  rfl


end Tracked

end Subsequence
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
