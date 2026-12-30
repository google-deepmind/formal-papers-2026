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

public import Papers.quantum_learning_and_measurement.StopBridgeChordNorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {U V : Mat D}

theorem Driven.single {F : Mat D → Matrix D A ℂ} (h : Driven D A m F) :
    Driven D A (m+1) (fun V => V * F V) := by
  simpa only [pow_one] using h.power 1

theorem power_block (hm : 0 < m) (hu : Uᴴ * U = 1) :
    Driven D D m (pureGate m U) := by
  induction m,hm using Nat.le_induction with
  | base =>
      have h : Driven D D 0 (fun _ => (1:Mat D)) := .start (by simp)
      change Driven D D 1 (fun V => pureGate 1 U V)
      simpa [pureGate] using h.single
  | succ m hm ih =>
      have ha : (Uᴴ)ᴴ * Uᴴ = 1 := by
        rw [Matrix.conjTranspose_conjTranspose,mul_eq_one_comm.mp hu]
      have he : pureGate (m+1) U = fun V => V * (Uᴴ * pureGate m U V) := by
        funext V
        rw [pureGate,pureGate,Nat.add_sub_cancel,
          show (V * Uᴴ)^m = V * Uᴴ * (V * Uᴴ)^(m-1) from by
            rw [← pow_succ',Nat.sub_add_cancel hm]]
        simp only [Matrix.mul_assoc]
      rw [he]
      exact (ih.change ha).single

theorem power_chord (hm : 0 < m) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ChordBound m U V (fun t => pureGate m U (line U V t)) := by
  obtain ⟨K,hk,he⟩ := (power_block hm hu).tester
  simp_rw [← he]
  exact output_chord hk hm hu hv

theorem ChordBound.transfer {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] {f : ℝ → E}
    (h : ChordBound m U V f) (L : E →ₗ[ℂ] F) (hl : ∀ X, ‖L X‖ ≤ ‖X‖) :
    ChordBound m U V (fun t => L (f t)) := by
  obtain ⟨g,k,hg,hk⟩ := h
  let T := (LinearMap.toContinuousLinearMap L).restrictScalars ℝ
  refine ⟨L ∘ g,L ∘ k,fun t => ?_,fun t ht => ?_⟩
  · exact ⟨T.hasFDerivAt.comp_hasDerivAt t (hg t).1,
      T.hasFDerivAt.comp_hasDerivAt t (hg t).2⟩
  · exact ⟨(hl _).trans (hk t ht).1,(hl _).trans (hk t ht).2⟩

omit [DecidableEq B] in
theorem channel_chord {K : Matrix B (Slots m D × A) ℂ}
    {C : Matrix B (D × D × A) ℂ} {L : Matrix (D × D × A) A ℂ}
    (he : ChannelEcho K U L C) (hm : 0 < m) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ChordBound m U V (fun t => channelSuccess m L C U (line U V t)) :=
  (power_chord hm hu hv).transfer (successLinear C L)
    (channel_transfer_norm he.encoder he.contract)

omit [DecidableEq B] in
theorem pure_chord {K : Matrix B (Slots m D) ℂ} {W : Mat D} {C : Matrix B (D × D) ℂ}
    (he : Echo K U W C) (hm : 0 < m) (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ChordBound m U V (fun t => act C (pureKet W (pureGate m U (line U V t)))) ∧
    ChordBound m U V (fun t => echoState K (line U V t)) := by
  refine ⟨(power_chord hm hu hv).transfer (successKet C W) ?_,?_⟩
  · intro X
    change ‖act C (pureKet W X)‖ ≤ _
    rw [he.identity]
    exact he.insert_op _
  · let x := basisKet ()
    have hx : channelSlice (dummy K) x = K := by
      rw [dummy_slice]
      exact one_smul ℂ K
    have hh := (output_chord (dummy_test ht) hm hu hv).transfer (evalKet x)
      (fun Q => by
        have h := Matrix.l2_opNorm_mulVec Q x.ofLp
        rw [WithLp.toLp_ofLp,show ‖x‖ = 1 from basisKet_norm (),mul_one] at h
        exact h)
    have hl (Q : Matrix B Unit ℂ) : evalKet x Q = act Q x := rfl
    simp only [hl,channelOutput_act,hx] at hh
    exact hh

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
