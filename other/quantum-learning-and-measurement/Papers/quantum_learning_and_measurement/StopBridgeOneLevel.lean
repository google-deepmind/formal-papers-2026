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

public import Papers.quantum_learning_and_measurement.StopBridgeLaboratoryRaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}


/-- `sole` is given by `Matrix.of fun _ _ => 1`. -/
def sole (B : Type) : Col B := Matrix.of fun _ _ => 1

omit [DecidableEq B] in
theorem sole_weight (h : Fintype.card B = 1) : weight (sole B) = 1 := by
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h
  simp [weight,pair,sole,Matrix.mul_apply]

omit [DecidableEq B] in
theorem sole_state (h : Fintype.card B = 1) (hp : P.PosSemidef) :
    P = P.trace.re • project (sole B) := by
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h
  have ht : (P.trace.re:ℂ) = P.trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp hp.trace_nonneg).2
  ext i j : 1
  rw [Matrix.smul_apply,Complex.real_smul,ht]
  simp only [project,sole,Matrix.mul_apply,conjTranspose_apply,of_apply,star_one,
    Fintype.sum_unique,mul_one,Matrix.trace,diag_apply]
  rw [Subsingleton.elim i (default:B),Subsingleton.elim j (default:B)]

theorem Reduced.one_level (h : Reduced cap S true S R₁) (hb : Fintype.card B = 1)
    (hs : 0 ≤ s) : Reduced cap S fresh s R₁ := by
  obtain ⟨U,hu,he⟩ := h
  refine ⟨_,.reset hs (sole_weight hb) hu,fun P hp K hk => ?_⟩
  rw [he _ hp _ hk,Reply.reset]
  conv_lhs => rw [sole_state hb hp]
  exact (hu.form.linear K).map_smul _ _

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
