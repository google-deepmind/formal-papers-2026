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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownEquivalent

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




namespace Sequential
variable {f : ℕ → Ledger} {H : Type} {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Loop
variable {M : Loop D H} {root h : H} {x : (M.choice h).X}
  {y : (M.record h x).X} {P : M.State h} {cuts : List ℕ} {b k L : ℕ} {Q : ℝ}

open Phase.Certification.Finite
variable {T₁ V₁ : Mat D} {T₂ : Mat B} {K₁ : Fin n → Mat (D × D)}

namespace Known
variable {T V W : Mat D} {A B : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}

open Build
variable {w₀ : Option ℕ}

variable {F : Y → Mat (Slots n D)} {F₀ : Bool → Mat (Slots n D)}


omit [Fintype D] [DecidableEq D] in
theorem dual (K : Fin n → Mat (D × D)) :
    (tensor K)ᴴ = tensor (fun i => (K i)ᴴ) := by
  ext i j
  simp only [conjTranspose_apply,tensor,of_apply]
  exact map_prod (starRingEnd ℂ) _ _

/-- `liftOp` is given by `copies n (channelTail (r:=D) V)`. -/
def liftOp (n : ℕ) (V : Mat D) : Mat (Slots n D) := copies n (channelTail (r:=D) V)

theorem tensor_send (V : Mat D) (K : Fin n → Mat (D × D)) :
    tensor (fun i => channelTarget V (K i)) =
      liftOp n V * tensor K * (liftOp n V)ᴴ := by
  unfold liftOp copies
  rw [dual,tensor_mul,tensor_mul]
  rfl

/-- `rotate` is given by `(liftOp n V)ᴴ * F y * liftOp n V`. -/
def rotate (V : Mat D) (F : Y → Mat (Slots n D)) (y : Y) : Mat (Slots n D) :=
  (liftOp n V)ᴴ * F y * liftOp n V

theorem test_trace (V : Mat D) (M : Mat (Slots n D)) (K : Fin n → Mat (D × D)) :
    ((liftOp n V)ᴴ * M * liftOp n V * tensor K).trace =
      (M * tensor (fun i => channelTarget V (K i))).trace := by
  rw [tensor_send,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.trace_mul_comm (M * liftOp n V * tensor K)]
  simp only [Matrix.mul_assoc]

theorem tester (hV : Vᴴ * V = 1) (hF : JointTester F) : JointTester (rotate V F) := by
  refine ⟨fun y => (hF.positive y).conjTranspose_mul_mul_same _,?_⟩
  intro K hK
  unfold rotate
  rw [← Finset.sum_mul,← Finset.mul_sum,test_trace]
  exact hF.normalized _ fun i => post_channel (hK i) hV

omit [Fintype Y] in
theorem rotate_value (V : Mat D) (F : Y → Mat (Slots n D)) (y : Y) (J : Mat (D × D)) :
    rp (rotate V F y) (copies n J) = rp (F y) (copies n (channelTarget V J)) :=
  congrArg Complex.re (test_trace V (F y) (fun _ => J))

end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
