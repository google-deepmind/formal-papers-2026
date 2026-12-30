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

public import Papers.quantum_learning_and_measurement.StopBridgeTreeHellinger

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
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}
variable {F : Flow D B Y} {S' : ℝ} {fresh : Bool} {cap : ℕ}
open Average
variable {f₀ : Y → ℂ} {g₀ : X → Y → ℂ → ℂ} {α K : ℝ}

/-- `deviceLoss` is given by `divergence (Q (choiOp 1)) (Q (choiOp (turn (v x) (circle (α*t)))))`.
-/
def deviceLoss (Q : Mat (D × D) → Y → ℝ) (v : X → Col D) (α : ℝ) (x : X) (t : ℝ) :=
  divergence (Q (choiOp 1)) (Q (choiOp (turn (v x) (circle (α*t)))))

/-- `toll` is given by `∑ y, Q (choiOp 1) y * (N y:ℝ)`. -/
def toll (Q : Mat (D × D) → Y → ℝ) (N : Y → ℕ) :=
  ∑ y, Q (choiOp 1) y * (N y:ℝ)

namespace Tree

variable (h : Tree D cap fresh S F)
include h

omit [Fintype X] in
theorem loss_eq (v : X → Col D) (α : ℝ) (a : Col B) :
    deviceLoss (fun J => F.output J (project a)) v α =
      loss (fun V => F.run V a) v α := by
  funext x t
  rw [deviceLoss,h.valid.pure,h.valid.pure]
  rfl

theorem toll_eq (a : Col B) :
    toll (fun J => F.output J (project a)) F.length = F.cost a := by
  rw [toll]
  simp only [h.valid.pure]
  rfl

omit h in
theorem finite_block [Nonempty D] (h : Tree D cap true S F)
    (hv : TwoDesign q v) (ha : 0 < α) (a : Col B) :
    averaged q (deviceLoss (fun J => F.output J (project a)) v α) ≤
      ENNReal.ofReal (rate D S α * toll (fun J => F.output J (project a)) F.length) := by
  rw [h.loss_eq,h.toll_eq]
  exact h.relative hv ha a

end Tree
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
