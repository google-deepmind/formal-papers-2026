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

public import Papers.quantum_learning_and_measurement.StopBridgeProductRun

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


/-- `extend` is given by `if hi : i < n then C ⟨i,hi⟩ else choiOp 1`. -/
def extend (C : Fin n → Mat (D × D)) (i : ℕ) : Mat (D × D) :=
  if hi : i < n then C ⟨i,hi⟩ else choiOp 1

omit [Fintype D] in
theorem extend_eq (C : Fin n → Mat (D × D)) : product n (extend C) = tensor C := by
  unfold product
  congr 1
  funext i
  simp [extend]

theorem extend_valid (C : Fin n → Mat (D × D)) (hc : ∀ i, Channel (C i)) (i : ℕ) :
    Channel (extend C i) := by
  rw [extend]
  split
  · exact hc _
  exact unitary_channel _ (by simp)

omit [DecidableEq D] in
theorem cast_effect (e : m = n) {H : Mat (Slots m D)} (hp : H.PosSemidef) :
    ∃ K : Mat (Slots n D), K.PosSemidef ∧ ∀ R : ℕ → Mat (D × D),
      (K * product n R).trace = (H * product m R).trace := by
  subst m
  exact ⟨H,hp,fun _ => rfl⟩

theorem fixed (hr : records U) (hl : ∀ y, U.length y = n) :
    ∃ H : Y → Mat (Slots n D), JointTester H ∧
      ∀ J, Channel J → ∀ y, rp (H y) (copies n J) = U.output J y := by
  obtain ⟨H,hp,hn,hm⟩ := hr
  choose K hk he using fun y => cast_effect (hl y) (hp y)
  refine ⟨K,⟨hk,?_⟩,?_⟩
  · intro C hc
    rw [← extend_eq C,Matrix.sum_mul,trace_sum]
    exact (sum_congr rfl fun y _ => he y _).trans (hn _ (extend_valid C hc))
  intro J hJ y
  exact (congrArg Complex.re ((he y (fun _ => J)).trans (hm J hJ y))).trans (Complex.ofReal_re _)

theorem adaptive_test (hu : Adaptive D cap S U) (hl : ∀ y, U.length y = n) :
    ∃ H : Y → Mat (Slots n D), JointTester H ∧
      ∀ J, Channel J → ∀ y, rp (H y) (copies n J) = U.output J y :=
  fixed (records_adaptive hu) hl

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
