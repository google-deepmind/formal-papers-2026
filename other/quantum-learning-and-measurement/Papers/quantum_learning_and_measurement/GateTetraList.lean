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

public import Papers.quantum_learning_and_measurement.GateTetraOffer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The probability of recovering all the labels has a product upper bound
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


/-- `memory` is given by `X.PosSemidef ∧ ∀ H, Ordered H → rp H X = 1`. -/
def memory (X : Mat Space) : Prop :=
  X.PosSemidef ∧ ∀ H, Ordered H → rp H X = 1

/-- `single` is given by `∃ A B : Mat Port, Channel A ∧ Channel B ∧ X = A ⊗ₖ B`. -/
def single (X : Mat Space) : Prop :=
  ∃ A B : Mat Port, Channel A ∧ Channel B ∧ X = A ⊗ₖ B

lemma offer_memory : memory offer := ⟨offer_pos,fun _ h => offer_price h⟩

lemma single_memory {X : Mat Space} (h : single X) : memory X := by
  obtain ⟨A,B,ha,hb,rfl⟩ := h
  exact ⟨ha.1.kronecker hb.1, fun H hH => by rw [rp,hH.normalized _ _ ha hb]; rfl⟩

/-- Abbreviation for `Fin n → Label`. -/
abbrev Answers (n : ℕ) := Fin n → Label
/-- Abbreviation for `Fin n → Space`. -/
abbrev ListSpace (n : ℕ) := Fin n → Space
/-- Abbreviation for `Answers n → Mat (ListSpace n)`. -/
abbrev Panel (n : ℕ) := Answers n → Mat (ListSpace n)

variable {n : ℕ}

/-- `built` is given by `Stream.tensor (fun i => A (g i))`. -/
def built (A : Label → Mat Space) (g : Answers n) : Mat (ListSpace n) :=
  Stream.tensor (fun i => A (g i))

/-- `admissibleOn` is given by `(∀ g, (E g).PosSemidef) ∧ ∀ X : Fin n → Mat Space, (∀ i, C (X i))
→ rp (∑ g, E g) (Stream.tensor X) = 1`. -/
def admissibleOn (C : Mat Space → Prop) (E : Panel n) : Prop :=
  (∀ g, (E g).PosSemidef) ∧
  ∀ X : Fin n → Mat Space, (∀ i, C (X i)) → rp (∑ g, E g) (Stream.tensor X) = 1

/-- `listScore` is given by `(∑ g, rp (E g) (built guess g)) / 4^n`. -/
def listScore (E : Panel n) : ℝ :=
  (∑ g, rp (E g) (built guess g)) / 4^n

lemma built_total (A : Label → Mat Space) :
    (∑ g : Answers n, built A g) = Stream.tensor (fun _ : Fin n => ∑ j, A j) := by
  ext x y
  simp only [built,Matrix.sum_apply,Stream.tensor_apply]
  exact (Fintype.prod_sum (κ:=fun _ : Fin n => Label) (fun i a => A a (x i) (y i))).symm

lemma built_valid {A : Label → Mat Space} (hp : ∀ j, (A j).PosSemidef)
    {C : Mat Space → Prop} (hn : ∀ X, C X → ((∑ j, A j) * X).trace = 1) :
    admissibleOn C (built A : Panel n) := by
  refine ⟨fun g => Stream.tensor_psd (fun i => hp (g i)), fun X h => ?_⟩
  rw [rp,built_total,Stream.tensor_pair]
  simp [fun i => hn (X i) (h i)]

lemma upper_list {E : Panel n} (h : admissibleOn memory E) :
    listScore E ≤ optimum^n := by
  have hi (g : Answers n) : rp (E g) (built guess g) ≤
      rp (E g) (Stream.tensor (fun _ : Fin n => offer)) * ∏ _ : Fin n, 4*optimum :=
    WordFamily.tensor_bound (h.1 g) _ (fun i => guess_pos (g i)) (fun i => guess_bound (g i))
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => hi g)
  rw [← Finset.sum_mul] at hsum
  have hs : (∑ g, rp (E g) (Stream.tensor (fun _ : Fin n => offer))) = 1 := by
    simpa only [rp,Matrix.sum_mul,trace_sum,Complex.re_sum] using
      h.2 (fun _ : Fin n => offer) (fun _ => offer_memory)
  rw [hs,one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,mul_comm] at hsum
  exact (div_le_iff₀ (by positivity : 0 < (4:ℝ)^n)).mpr hsum

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
