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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewPosteriors

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}
variable {G Q : Gram} {ι : Type} [Fintype ι] {P : ι → Gram}
  {H : ι → Mat Bool} {u : ι → Mat A → ℝ} {r : Mat A → ℝ} {v : ℝ}

/-- `Scored` is given by `∃ (ι : Type) (_ : Fintype ι) (H : ι → Mat Bool) (u : ι → Mat A → ℝ),
POVM H ∧ (∀ i, Classic V L (u i)) ∧ earn G Q H u X Y = v`. -/
def Scored (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (G Q : Gram)
    (X Y : Mat A) (v : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (H : ι → Mat Bool) (u : ι → Mat A → ℝ),
    POVM H ∧ (∀ i, Classic V L (u i)) ∧ earn G Q H u X Y = v

theorem scored_of_parts [Nonempty ι] (hp : ((G.keep false).schur Q).Parts P)
    (hu : ∀ i, Classic V L (u i))
    (he : ∑ i, valueOf (P i) (u i X) (u i Y) = v) : Scored V L G Q X Y v := by
  obtain ⟨H,hh,h⟩ := posteriors hp
  exact ⟨ι,_,H,u,hh,hu,(earn_eq h u X Y).trans he⟩

theorem terminal_score (hl : [] ∈ L) (V : Submodule ℝ (Mat A)) (G Q : Gram) (X Y : Mat A) :
    Scored V L G Q X Y (((G.keep false).schur Q).score 1) := by
  obtain ⟨P,R,h,_,_,he,_⟩ := ((G.keep false).schur Q).balanced
  apply scored_of_parts h.bool (u := fun i _ => if i then 1 else 0)
    (fun i => .finish hl (by cases i <;> norm_num))
  rw [← he,Fintype.sum_bool]
  simp only [valueOf,ite_true,Bool.false_eq_true,ite_false]
  ring

variable {β : ι → Type} [∀ i, Fintype (β i)] {W : ∀ i, β i → Mat Bool}
  {depth : ι → ℕ} {C : ∀ i, Operation (Fin (depth i) → A) Bool}
  {f : ∀ i, β i → Mat A → ℝ}

theorem offer_value (hc : Dyadic.Valid V depth C) (hw : ∀ i, POVM (W i))
    (hf : ∀ i, (C i).push (copies (depth i) X) = projector ((P i).state false))
    (ht : ∀ i, (C i).push (copies (depth i) Y) = projector ((P i).state true))
    (hx : proc V X) (hy : proc V Y) (G : Gram) (f : ∀ i, β i → Mat A → ℝ) :
    valueOf G (offered depth C W f X) (offered depth C W f Y) =
      ∑ i, earn G (P i) (W i) (f i) X Y := by
  rw [valueOf,offer_sign hc hw f hy,offer_sign hc hw f hx]
  simp only [ht,hf,earn,Finset.sum_sub_distrib,Finset.mul_sum,_root_.mul_assoc]

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
