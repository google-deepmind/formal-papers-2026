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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsReserve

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

theorem charge [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1) (hz : ‖z‖ = 1)
    (hR : 0 < R) (hc : fresh = true ∨ 2 ≤ Fintype.card B)
    (a : Col B) (b : X → Col B) (hf : fresh = true → ∀ x, b x = a) :
    potential q (W*a) (update W v z b) ≤
      amplification D R (edge B D fresh) * potential q a b + price D R z * weight a := by
  refine (propagate h hw hz a b hR).trans ?_
  exact add_le_add (incoming (D:=D) hc hR h.nonneg a b hf) (le_of_eq (by rw [price];ring))

theorem charge_with_future [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1) (hz : ‖z‖ = 1)
    (hR : 0 < R) (hc : fresh = true ∨ 2 ≤ Fintype.card B)
    (a : Col B) (b : X → Col B) (hf : fresh = true → ∀ x, b x = a)
    (hp : 0 ≤ c) (S : ℝ) :
    amplification D R (S - edge B D fresh) *
      (potential q (W*a) (update W v z b) + price D R z * c) ≤
      amplification D R S * (potential q a b + price D R z * (weight a + c)) := by
  rw [← amplification_mul D R S (edge B D fresh),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (amplification_pos _ _ _).le
  rw [mul_add (amplification _ _ _)]
  have hh := add_le_add (charge h hw hz hR hc a b hf) (le_refl (price D R z * c))
  refine hh.trans ?_
  rw [add_assoc,← mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left
    (mul_nonneg (price_nonneg D hR z) (add_nonneg (weight_nonneg a) hp))
    (amplification_one D hR (by positivity)))

omit [Fintype D] [DecidableEq D] in
theorem branch_sum (hr : Complete R') (a : Col B) (b : X → Col B)
    (q : X → ℝ) (c : I → ℝ) (p f : ℝ) :
    ∑ i, f * (potential q (R' i*a) (fun x => R' i*b x) + p * c i) =
      f * (potential q a b + p * ∑ i, c i) := by
  rw [← Finset.mul_sum,sum_add_distrib,hr.potential,← Finset.mul_sum]

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
