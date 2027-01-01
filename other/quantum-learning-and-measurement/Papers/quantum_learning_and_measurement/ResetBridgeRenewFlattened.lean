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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewAdvance

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Dyadic
variable {β κ ι : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] [Fintype ι]
  {U : Mat A → Mat α}

/-- `Flattened` has type `Prop` in the companion construction. -/
def Flattened (V : Submodule ℝ (Mat A)) (m : ℕ) (U : Mat A → Mat α)
    (P : Ω → Mat A → ℝ) : Prop :=
  ∃ H : Ω → Mat (α × (Fin m → A)), (∀ y, (H y).PosSemidef) ∧
    (∀ (Z : Mat α) (S : ℕ → Mat A), (∀ i, proc V (S i)) →
      ∑ y, (H y * (Z ⊗ₖ tape m S)).trace = Z.trace) ∧
    ∀ y X, rp (H y) (U X ⊗ₖ copies m X) = P y X

theorem Flattened.measure {H : Ω → Mat α} (hh : POVM H) (U : Mat A → Mat α) :
    Flattened V 0 U (fun y X => rp (H y) (U X)) := by
  refine ⟨fun y => H y ⊗ₖ (1 : Mat (Fin 0 → A)),
    fun y => (hh.positive y).kronecker Matrix.PosSemidef.one,?_,?_⟩
  · intro Z S _
    simp only [← mul_kronecker_mul,trace_kronecker,Matrix.one_mul,tape,Phase.trace_tensor,
      Finset.univ_eq_empty,Finset.prod_empty,_root_.mul_one,← trace_sum,← Matrix.sum_mul,
      hh.total]
  · intro y X
    simp [rp,← mul_kronecker_mul,trace_kronecker,copies,Phase.trace_tensor]

omit [DecidableEq α] in
theorem Flattened.stack {B : ι → Type} [∀ i, Fintype (B i)] {k : ι → ℕ}
    {W : ∀ i, Mat A → Mat (B i)} {Q : ι → Ω → Mat A → ℝ}
    (T : ∀ i, Operation (α × (Fin m → A)) (B i × (Fin (k i) → A)))
    (next : ∀ i, Flattened V (k i) (W i) (Q i))
    (laws : ∀ i X, (T i).push (U X ⊗ₖ copies m X) = W i X ⊗ₖ copies (k i) X)
    (pres : ∀ (Z : Mat α) (S : ℕ → Mat A), (∀ i, proc V (S i)) →
      ∃ (Z' : ∀ i, Mat (B i)) (S' : ι → ℕ → Mat A),
        (∀ i j, proc V (S' i j)) ∧ (∑ i, (Z' i).trace = Z.trace) ∧
        ∀ i, (T i).push (Z ⊗ₖ tape m S) = Z' i ⊗ₖ tape (k i) (S' i)) :
    Flattened V m U (marginal Q) := by
  unfold Flattened at next
  choose H hp hn he using next
  refine ⟨fun y => ∑ i, (T i).pull (H i y),fun y =>
    Matrix.posSemidef_sum _ (fun i _ => (T i).pull_psd (hp i y)),?_,?_⟩
  · intro Z S hS
    obtain ⟨Z',S',hs,hz,ht⟩ := pres Z S hS
    simp only [Matrix.sum_mul,trace_sum,Operation.pairing,ht]
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun i _ => hn i (Z' i) (S' i) (hs i)).trans hz
  · intro y X
    simp only [rp,Matrix.sum_mul,trace_sum,Complex.re_sum,Operation.pairing,laws]
    exact Finset.sum_congr rfl fun i _ => he i y X

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
