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

public import Papers.quantum_learning_and_measurement.StopBridgeProductOrder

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

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

namespace Product
open QuantumLearning.StopBridge
variable {J : Mat (D × D)} {X₀ : Mat B} {G₀ : Mat C} {D₀ E₀ : Type}
  {W₀ : Matrix C B ℂ} {u₀ : Col B} {R : ℕ → Mat (D × D)}

variable {B' Y' : I → Type} [∀ i, Fintype (B' i)] [∀ i, DecidableEq (B' i)]
  [∀ i, Fintype (Y' i)] {R' : ∀ i, Matrix (B' i) B ℂ} {G' : ∀ i, Flow D (B' i) (Y' i)}
  {F' : Flow D (D × E) Y} {M' : Matrix Y B ℂ}

variable {P P₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}



variable {perfect : Bool} {M : Set ℝ} {F₀ : Bool → Mat (Slots n D)}


/-- `budgets` is given by `{c : ℝ | ∃ (n : ℕ) (H : Bool → Mat (Slots n D)), JointTester H ∧ demand
perfect (law H 1 true) η ∧ (∀ J, A J → rp (H true) (copies n J) ≤ η) ∧ (n:ℝ) ≤ c}`. -/
def budgets (perfect : Bool) (A : Mat (D × D) → Prop) (η : ℝ) :=
  {c : ℝ | ∃ (n : ℕ) (H : Bool → Mat (Slots n D)), JointTester H ∧
    demand perfect (law H 1 true) η ∧
    (∀ J, A J → rp (H true) (copies n J) ≤ η) ∧ (n:ℝ) ≤ c}

/-- `registers` is given by `{c : ℝ | ∃ L S, c ∈ hardLevels perfect A b k L S η}`. -/
def registers (perfect : Bool) (A : Mat (D × D) → Prop) (η : ℝ) (b k : ℕ) :=
  {c : ℝ | ∃ L S, c ∈ hardLevels perfect A b k L S η}

theorem include_registers [Nonempty D] (ha : Physical A') :
    registers perfect A' η b k ⊆ budgets perfect A' η := by
  rintro c ⟨L,S,Q,n,P,hP,hp,h,hn⟩
  obtain ⟨H,hH,he⟩ := plan hP
  have hh : law H 1 true = P (choiOp 1) := he _ (unitary_channel _ (by simp))
  exact ⟨n,H,hH,hh ▸ hp,fun J hj => (he _ (ha _ hj)).trans_le (h J hj),hn⟩

theorem joint_first (hs : Standard A' ε) (ht : JointTester F₀)
    (h : ∀ J, A' J → rp (F₀ true) (copies n J) ≤ η) (hη : 0 < η) (hη' : η ≤ 1)
    (hp : law F₀ 1 true = 1) :
    dim D / ε * log (1/η) ≤ 12 * π * n := by
  rcases hs.full with ho|hf
  · exact confidence.exact (fun V hv => h _ (hs.unitary V hv)) ht hp ho hη hη'
  exact Noise.joint_perfect (fun J hj hg => h J (hf J ⟨hj,hg⟩)) ht hs.size hs.range
    hs.upper hη hη' hp

theorem joint_two (hs : Standard A' ε) (ht : JointTester F₀)
    (h : ∀ J, A' J → rp (F₀ true) (copies n J) ≤ η) (hη : 0 < η) (hη' : η ≤ 1 / 3)
    (hp : 1 - η ≤ law F₀ 1 true) :
    dim D / ε * log (1/η) ≤ 192 * π * n := by
  have he := normalized ht 1 (by simp)
  rw [Fintype.sum_bool] at he
  have hu : law F₀ 1 false ≤ η := by linarith
  rcases hs.full with ho|hf
  · exact confidence.bilateral (fun V hv => h _ (hs.unitary V hv)) ht hu ho hη hη'
  exact Noise.joint_two (fun J hj hg => h J (hf J ⟨hj,hg⟩)) ht hs.size hs.range
    hs.upper hη hη' hu

theorem budget_lower (hs : Standard A' ε) (hr : allowed perfect η)
    (hc : c ∈ budgets perfect A' η) : dim D / ε * log (1/η) ≤ 192 * π * c := by
  obtain ⟨n,H,hH,hp,h,hn⟩ := hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 192 * π))
  rcases hr.errors hp with ⟨hp',hu,hv⟩|⟨hp',hu,hv⟩
  · exact (joint_first hs hH h hu (by linarith) hp').trans (mul_le_mul_of_nonneg_right
      (by linarith [pi_pos]) (Nat.cast_nonneg _))
  exact joint_two hs hH h hu hv hp'

theorem budget_upper (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (ha : ∀ J, A' J → ChannelFault D ε J) (hr : allowed perfect η) :
    ∃ c ∈ registers perfect A' η 2 1, c ≤ 1752195 * (dim D / ε * log (1/η)) := by
  obtain ⟨n,_,hn,Q,h⟩ := single_register hd he he' ha hr.1 hr.half
  exact ⟨n,⟨n,_,Q,hard_le h hr⟩,hn⟩

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
