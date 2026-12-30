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

public import Papers.quantum_learning_and_measurement.StopBridgeStateUpper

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
open Phase.Operations

/-- Driven in the companion construction. -/
inductive Driven (D A : Type) [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] :
    {B : Type} → [Fintype B] → [DecidableEq B] →
    ℕ → (Mat D → Matrix B A ℂ) → Prop where
  | start {B : Type} [Fintype B] [DecidableEq B] {L : Matrix B A ℂ} (hl : Lᴴ * L = 1) :
      Driven D A 0 (fun _ => L)
  | change {B R : Type} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] {k : ℕ}
      {F : Mat D → Matrix B A ℂ} (hd : Driven D A k F)
      {Q : Matrix R B ℂ} (hq : Qᴴ * Q = 1) : Driven D A k (fun V => Q * F V)
  | query {R : Type} [Fintype R] [DecidableEq R] {k : ℕ}
      {F : Mat D → Matrix (D × R) A ℂ} (hd : Driven D A k F) :
      Driven D A (k+1) (fun V => (V ⊗ₖ (1 : Mat R)) * F V)

omit [DecidableEq A] [DecidableEq B] in
lemma one_branch {K : Matrix B (Slots m D × A) ℂ}
    (h : Operations.Normal (fun _ : Unit => K)) : ChannelTest K := by
  intro x hx
  refine ⟨fun _ => Matrix.posSemidef_conjTranspose_mul_self _,fun C hc => ?_⟩
  simpa only [Fintype.sum_unique] using h x hx C hc

theorem Driven.normalized {F : Mat D → Matrix B A ℂ} (h : Driven D A m F) :
    ∃ K : Matrix B (Slots m D × A) ℂ, Operations.Normal (fun _ : Unit => K) ∧
      ∀ V, channelOutput K V = F V := by
  induction h with
  | start hl => exact ⟨_,Operations.Normal.origin D hl,fun V => origin_output _ V⟩
  | change _ hq ih =>
      obtain ⟨K,hK,hh⟩ := ih
      exact ⟨_,hK.through hq,fun V => by rw [output_post,hh]⟩
  | query _ ih =>
      obtain ⟨K,hK,hh⟩ := ih
      exact ⟨_,hK.query,fun V => by rw [output_query,hh]⟩

theorem Driven.tester {F : Mat D → Matrix B A ℂ} (h : Driven D A m F) :
    ∃ K : Matrix B (Slots m D × A) ℂ, ChannelTest K ∧ ∀ V, channelOutput K V = F V := by
  obtain ⟨K,hK,hh⟩ := h.normalized
  exact ⟨K,one_branch hK,hh⟩

theorem Driven.feed {F : Mat D → Matrix (D × R) A ℂ} (h : Driven D A m F) (j : ℕ) :
    Driven D A (m+j) (fun V => ((V^j) ⊗ₖ (1 : Mat R)) * F V) := by
  induction j with
  | zero => simpa only [Nat.add_zero,pow_zero,Matrix.one_kronecker_one,Matrix.one_mul] using h
  | succ j ih =>
      simpa only [pow_succ' _ j,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,
        Matrix.one_mul,Nat.add_succ] using ih.query

lemma recoverFixed (V : Mat D) : (fixed D)ᴴ * (V ⊗ₖ (1 : Mat Unit)) * fixed D = V := by
  ext i j
  simp [fixed,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem Driven.power {F : Mat D → Matrix D A ℂ} (h : Driven D A m F) (j : ℕ) :
    Driven D A (m+j) (fun V => V^j * F V) := by
  have hh := ((h.change fixed_left).feed j).change
    (Q:=(fixed D)ᴴ) (by rw [Matrix.conjTranspose_conjTranspose,fixed_right])
  simpa only [← Matrix.mul_assoc,recoverFixed] using hh

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
