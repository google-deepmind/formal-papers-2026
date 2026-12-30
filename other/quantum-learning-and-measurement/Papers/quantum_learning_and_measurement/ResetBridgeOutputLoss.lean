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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputTransformations

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}
variable {S : Schedule n a (a × n × n) m}

/-- `margin` is given by `(m : ℝ) * t - r * τ / 2 + (1-r) / 2 + m * Real.sqrt (2 * (1-r) * t)`. -/
def margin (m t : ℕ) (r τ : ℝ) :=
  (m : ℝ) * t - r * τ / 2 + (1-r) / 2 + m * Real.sqrt (2 * (1-r) * t)

namespace Single
open EchoMemory.Probes.Score

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : E} {W : ι → E} {B : ω → E} {Y : ι → ω → E} {G : Mat ι}

theorem bound (hs : Reference P W)
    (hb : ∑ h, ‖B h‖ ^ 2 = 1) {Y : Fin m → ι → ω → E}
    (hy : ∀ j, ∑ i, ∑ h, ‖Y j i h‖ ^ 2 = (Fintype.card ι : ℝ)) {τ : ℝ}
    (k : Fin m) (hl : mass P B * τ ≤ 1 - mass P B + loss P W B (Y k)) :
    ∑ j, (Score.first P W B (Y j) + Score.second P W B (Y j)) ≤
      margin m (Fintype.card ι) (mass P B) τ := by
  let d := mass P B * τ / 2 - (1-mass P B)/2
  have hu (j : Fin m) : Score.first P W B (Y j) ≤ Fintype.card ι - (if j = k then d else 0) := by
    by_cases hj : j = k
    · subst j
      rw [ite_eq_left rfl]
      rw [hs.deviation B (hy k)] at hl
      have ht := mul_le_mul_of_nonneg_right (mass_bound hs.unit hb) (Nat.cast_nonneg
        (α := ℝ) (Fintype.card ι))
      unfold d
      linarith only [hl,ht]
    rw [ite_eq_right hj,sub_zero]
    exact hs.first_bound hb (hy j)
  rw [sum_add_distrib]
  refine (add_le_add (sum_le_sum fun j _ => hu j)
    (sum_le_sum fun j _ => hs.second_bound hb (hy j))).trans ?_
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,margin,d]
  exact le_of_eq (by ring)

end Single

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
