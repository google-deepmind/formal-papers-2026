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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsAmplify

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

namespace Tree

variable [Nonempty D]

theorem propagate (h : Tree D cap fresh S F) (hv : TwoDesign q v) (hz : ‖z‖ = 1)
    (hR : 0 < R) (a : Col B) (b : X → Col B) (hf : fresh = true → ∀ x, b x = a) :
    F.energy q v z a b ≤ amplification D R S *
      (potential q a b + price D R z * F.cost a) := by
  induction h with
  | read hs hm =>
    rw [Flow.energy_read hm,Flow.cost_read,mul_zero,add_zero]
    exact le_mul_of_one_le_left (potential_nonneg hv.nonneg _ _) (amplification_one D hR hs)
  | @branch B I _ _ _ L Y _ _ _ M G fresh s hs hr hg ih =>
    rw [Flow.energy_branch,Flow.cost_branch,← branch_sum hr a b]
    exact sum_le_sum fun i _ => ih i _ _ (fun ht x => by rw [hf ht x])
  | call _ hc _ hw hg ih =>
    rw [Flow.energy_next,Flow.cost_next hg.valid hw]
    exact (ih _ _ (by simp)).trans
      (charge_with_future hv hw hz hR hc a b hf (Flow.cost_nonneg _ _) _)

theorem energy (h : Tree D cap true S F) (hv : TwoDesign q v) (hz : ‖z‖ = 1) (a : Col B) :
    F.energy q v z a (fun _ => a) ≤
      blockRate D S * F.cost a * ‖z-1‖^2 := by
  have hh := h.propagate hv hz (reserve_pos D h.nonneg) a (fun _ => a) (by simp)
  rw [potential_zero,zero_add,← mul_assoc] at hh
  refine hh.trans ?_
  rw [mul_right_comm (blockRate _ _)]
  exact mul_le_mul_of_nonneg_right (price_bound h.nonneg) (F.cost_nonneg _)

theorem amplitude (h : Tree D cap true S F) (hv : TwoDesign q v) (hz : ‖z‖ = 1) (a : Col B) :
    (∑ x, q x * ∑ y, ‖F.run (turn (v x) z) a y - F.run 1 a y‖^2) ≤
      3 * exp 1 * ‖z-1‖^2 * (F.cost a / dim D) * (1 + S/dim D) := by
  have hh := h.energy hv hz a
  unfold Flow.energy blockRate at hh
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
  exact sum_congr rfl fun x _ => congrArg _ (sum_congr rfl fun y _ => by rw [norm_sub_rev])

end Tree
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
