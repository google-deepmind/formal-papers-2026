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

public import Papers.quantum_learning_and_measurement.StopBridgeFlagWire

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

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}


/-- `prepare` is given by `wire D * encode r V`. -/
def prepare (r : Ket D) (V : Matrix D A ℂ) := wire D * encode r V

/-- `readout` is given by `fun i => decoder o (encode r V) i * (wire D)ᴴ`. -/
def readout (r : Ket D) (V : Matrix D A ℂ) (o : Aux D → Lab A) :=
  fun i => decoder o (encode r V) i * (wire D)ᴴ

omit [Fintype A] in
theorem prepare_iso (hr : ‖r₀‖ = 1) (hv : V₀ᴴ * V₀ = 1) :
    (prepare r₀ V₀)ᴴ * prepare r₀ V₀ = 1 := by
  rw [prepare,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (wire D)ᴴ,
    wire_unit,Matrix.one_mul,encode_unit hr hv]

theorem readout_complete (hr : ‖r₀‖ = 1) (hv : V₀ᴴ * V₀ = 1)
    (o : Aux D → Lab A) : Complete (readout r₀ V₀ o) := by
  have he := decode_complete o (encode_unit hr hv)
  unfold Complete readout
  calc
    _ = wire D * (∑ i, (decoder o (encode r₀ V₀) i)ᴴ * decoder o (encode r₀ V₀) i) *
        (wire D)ᴴ := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      exact sum_congr rfl fun i _ => by
        simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = _ := by rw [he,Matrix.mul_one,unit_wire]

omit [Fintype A] [DecidableEq A] in
theorem decode_after_wire (M : I → Matrix A (Aux D) ℂ) (X : Mat (Aux D)) :
    Operation.pass (fun i => M i * (wire D)ᴴ) (push (wire D) X) = channelMap M X := by
  refine sum_congr rfl fun i _ => ?_
  rw [Prepare.push_pair,Matrix.mul_assoc,wire_unit,Matrix.mul_one]
  rfl

omit [DecidableEq A] in
theorem send_flag (K : I → Mat D) (r : Ket D) (V : Matrix D A ℂ) (ρ : Mat (Lab A)) :
    send (∑ i, choiOp (K i)) (push (prepare r V) ρ) =
      push (wire D) (channelMap (fun i => flagged (K i)) (push (encode r V) ρ)) := by
  rw [send_sum,channelMap]
  change _ = IsLinearMap.mk' _ (linear_push (wire D)) _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [send_choi]
  change push (extended Bool (K i)) (push (prepare r V) ρ) =
    push (wire D) (push (flagged (K i)) (push (encode r V) ρ))
  rw [Prepare.push_pair,Prepare.push_pair (wire D),Prepare.push_pair,
    prepare,← Matrix.mul_assoc,wire_channel]

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
