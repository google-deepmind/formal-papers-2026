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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsHellinger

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
open Transcript
open QuantumLearning.ProductTest.Law (wedge)
variable {P Q : Y → ℝ} {T : Y → ℝ} {f g : Y → ℂ}

/-- `record` is given by `fun x => hell (squareLaw (f 1)) (squareLaw (f (turn (v x) z)))`. -/
def record (f : Mat D → Y → ℂ) (v : X → Col D) (z : ℂ) :=
  fun x => hell (squareLaw (f 1)) (squareLaw (f (turn (v x) z)))

namespace Tree
variable [Nonempty D] (h : Tree D cap true S F)
include h

theorem hell_bound (hv : TwoDesign q v) (hz : ‖z‖ = 1) (a : Col B) :
    (∑ x, q x * record (fun V => F.run V a) v z x) ≤
      blockRate D S * F.cost a * ‖z-1‖^2 := by
  exact le_trans (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hell_square _ _) (hv.nonneg x)) (h.energy hv hz a)

theorem hell_merged [DecidableEq I] (p : Y → I) (hv : TwoDesign q v) (hz : ‖z‖ = 1)
    (a : Col B) :
    (∑ x, q x * hell (merged p (squareLaw (F.run 1 a)))
        (merged p (squareLaw (F.run (turn (v x) z) a)))) ≤
      blockRate D S * F.cost a * ‖z-1‖^2 := by
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hv.nonneg x))
    (h.hell_bound hv hz a)
  exact merge_hell p (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)

theorem hell (hv : TwoDesign q v) (hz : ‖z‖ = 1) (hs : ‖z - 1‖ = 2 * ε) (a : Col B) :
    (∑ x, q x * record (fun V => F.run V a) v z x) ≤
      12 * exp 1 * (ε^2 * F.cost a / dim D) * (1 + S/dim D) := by
  refine (h.hell_bound hv hz a).trans_eq ?_
  rw [blockRate,hs]
  ring

theorem hell_record [DecidableEq I] (p : Y → I) (hv : TwoDesign q v) (hz : ‖z‖ = 1)
    (hs : ‖z - 1‖ = 2 * ε) (a : Col B) :
    (∑ x, q x * Cuts.hell
      (merged p (F.output (choiOp 1) (project a)))
      (merged p (F.output (choiOp (turn (v x) z)) (project a)))) ≤
      12 * exp 1 * (ε^2 * F.cost a / dim D) * (1 + S/dim D) := by
  simp only [h.valid.pure]
  refine (h.hell_merged p hv hz a).trans_eq ?_
  rw [blockRate,hs]
  ring

end Tree
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
