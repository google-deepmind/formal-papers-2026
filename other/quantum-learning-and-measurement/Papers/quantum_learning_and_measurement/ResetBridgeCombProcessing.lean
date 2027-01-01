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

public import Papers.quantum_learning_and_measurement.ResetBridgeCombStack

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every finite quantum instrument factors through the purified total
-/

open Matrix Phase Phase.Metrology QuantumLearning.CombFactor
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker ComplexConjugate

noncomputable section
namespace QuantumLearning.Reset.Ports

variable {P : List Port} {p : Port} {X : Sq P ℂ}

open QuantumLearning.Block.Last

variable {n k Ω : Type} [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k] [Fintype Ω]
  {K W : Ω → k × n → Matrix k n ℂ} {L : Mat n}
  {φ : Ω → Mat n →ₗ[ℂ] Mat k}


omit [DecidableEq k] [DecidableEq n] in
lemma effect_trace (K : Ω → k × n → Matrix k n ℂ) (X : Mat n) :
    (sumEffect K * X).trace = ∑ y, (instrument (K y) X).trace := by
  simp only [sumEffect,instrument,Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact (trace_mul_cycle _ _ _).symm

omit [DecidableEq k] [DecidableEq n] in
lemma effect_psd (K : Ω → k × n → Matrix k n ℂ) : (sumEffect K).PosSemidef := by
  rw [← stack_gram]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq k] in
theorem postprocess [Nonempty Ω] [Nonempty k] (he : Lᴴ * L = sumEffect K) :
    ∃ W : Ω → k × n → Matrix k n ℂ, sumEffect W = 1 ∧
      ∀ y X, instrument (W y) (L * X * Lᴴ) = instrument (K y) X := by
  classical
  obtain ⟨W,hw,h⟩ := extend he
  refine ⟨W,hw,fun y X => ?_⟩
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc _ Lᴴ,← conjTranspose_mul,h]

/-- `Instrument` is given by `(∀ y, CP (φ y)) ∧ ∀ X, S X → ∑ y, (φ y X).trace = 1`. -/
def Instrument (S : Mat n → Prop) (φ : Ω → Mat n →ₗ[ℂ] Mat k) : Prop :=
  (∀ y, CP (φ y)) ∧ ∀ X, S X → ∑ y, (φ y X).trace = 1

omit [Fintype n] [DecidableEq k] in
theorem Instrument.nonempty {S : Mat n → Prop} (h : Instrument S φ) (h₁ : S 1) :
    Nonempty Ω ∧ Nonempty k := by
  have hh := h.2 _ h₁
  constructor
  · by_contra! hΩ
    simp at hh
  · by_contra! hk
    simp [Matrix.trace] at hh

omit [DecidableEq k] in
theorem Instrument.total {S : Mat n → Prop} (h : Instrument S φ) :
    ∃ F : Mat n, F.PosSemidef ∧ (∀ X, S X → (F*X).trace = 1) ∧
      ∀ L : Mat n, Lᴴ * L = F → Nonempty Ω → Nonempty k →
        ∃ W : Ω → k × n → Matrix k n ℂ, sumEffect W = 1 ∧
          ∀ y X, instrument (W y) (L * X * Lᴴ) = φ y X := by
  classical
  choose K hk using fun y => (h.1 y).kraus
  refine ⟨sumEffect K,effect_psd _,fun X hx => ?_,?_⟩
  · rw [effect_trace]
    simpa only [hk] using h.2 _ hx
  · intro L hl _ _
    obtain ⟨W,hw,he⟩ := postprocess hl
    exact ⟨W,hw,fun y X => (he y X).trans (hk y X).symm⟩

omit [DecidableEq k] in
theorem Instrument.filtered {S : Mat n → Prop} (h : Instrument S φ) (h₁ : S 1) :
    ∃ F : Mat n, F.PosSemidef ∧ (∀ X, S X → (F*X).trace = 1) ∧
      ∃ W : Ω → k × n → Matrix k n ℂ, sumEffect W = 1 ∧
        ∀ y X, instrument (W y) (CFC.sqrt F * X * CFC.sqrt F) = φ y X := by
  classical
  obtain ⟨hΩ,hk⟩ := h.nonempty h₁
  obtain ⟨F,hf,ht,hL⟩ := h.total
  have he : (CFC.sqrt F)ᴴ = CFC.sqrt F := Testing.root _
  obtain ⟨W,hw,hW⟩ := hL (CFC.sqrt F) (by rw [he,CFC.sqrt_mul_sqrt_self _ hf.nonneg]) hΩ hk
  simp only [he] at hW
  exact ⟨F,hf,ht,W,hw,hW⟩

end QuantumLearning.Reset.Ports

end

end Papers.quantum_learning_and_measurement
