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

public import Papers.quantum_learning_and_measurement.StopBridgeMoments

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A weighted report on an entire stopping subtree

The coefficient assigned to each child is divided by the square root
of its nominal probability. Its square is charged in the budget even
if that probability is zero, in which case it contributes nothing.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Block
open StopTail

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {b : Block E} {u : b.Controls} {q : ℕ → ℝ} {t : ℕ}
  {child : Fin b.count → Layout E} {Ω : Fin b.count → Type} [∀ i, Fintype (Ω i)]
  {P : ∀ i, Ω i → E → ℝ} {Y : ∀ i, Ω i → ℝ} {G : Fin b.count → E →L[ℝ] ℝ}

/-- `combineReport` is given by `r * report q t z.1 z.2.1 + c z.1 / √(q z.1) * Y z.1 z.2.2`. -/
def combineReport (q : ℕ → ℝ) (t : ℕ) (r : ℝ) (c : Fin b.count → ℝ)
    (Y : ∀ i, Ω i → ℝ) (z : Labels Ω) : ℝ :=
  r * report q t z.1 z.2.1 + c z.1 / √(q z.1) * Y z.1 z.2.2

/-- `combineGain` is given by `r • b.gain u q + ∑ i : Fin b.count, (√(q i) * c i) • G i`. -/
def combineGain (b : Block E) (u : b.Controls) (q : ℕ → ℝ) (r : ℝ)
    (c : Fin b.count → ℝ) (G : Fin b.count → E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  r • b.gain u q + ∑ i : Fin b.count, (√(q i) * c i) • G i

theorem combineGain_apply (b : Block E) (u : b.Controls) (q : ℕ → ℝ) (r : ℝ)
    (c : Fin b.count → ℝ) (G : Fin b.count → E →L[ℝ] ℝ) (v : E) :
    b.combineGain u q r c G v =
      r * b.gain u q v + ∑ i : Fin b.count, √(q i) * c i * G i v := by simp [combineGain]

variable (u : b.Controls) (ht : StopFilter.Last b.count q t)
  (hp : ∀ i, Starts (child i) (P i)) (hm : ∀ i, Moments (P i) (Y i) (G i))
  (r : ℝ) (c : Fin b.count → ℝ)

include ht hp hm in
theorem combine_centered :
    ∑ z, combineReport (b := b) q t r c Y z * b.combine u q t P z 0 = 0 := by
  rw [Fintype.sum_sigma]
  refine sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ y, r * report q t i y * b.prob u q t i y 0 :=
      sum_congr rfl fun y _ => (hm i).first_sum (hp i)
        (r * report q t i y) (c i / √(q i)) (b.prob u q t i y 0)
    _ = _ := by simp only [mul_assoc,← Finset.mul_sum,b.report_centered u ht,mul_zero]

include ht hp hm in
theorem combine_second :
    second (combineReport (b := b) q t r c Y) (b.combine u q t P) ≤ r^2 + ∑ i, c i ^ 2 := by
  let F := fun i : Fin b.count => ∑ y, report q t i y ^ 2 * b.prob u q t i y 0
  have hsum : ∑ i, F i = 1 := b.report_second u ht
  rw [second,Fintype.sum_sigma]
  calc
    _ = ∑ i : Fin b.count, (r^2 * F i + (c i / √(q i))^2 * second (Y i) (P i) * q i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sigma]
      calc
        _ = ∑ y, ((r * report q t i y)^2 * b.prob u q t i y 0 +
            (c i / √(q i))^2 * second (Y i) (P i) * b.prob u q t i y 0) :=
          sum_congr rfl fun y _ => (hm i).square_sum (hp i)
            (r * report q t i y) (c i / √(q i)) (b.prob u q t i y 0)
        _ = _ := by
          rw [sum_add_distrib,← Finset.mul_sum (f := fun y => b.prob u q t i y 0),
            b.prob_duration u ht]
          simp only [F,Finset.mul_sum,mul_pow,mul_assoc]
    _ ≤ _ := by
      rw [sum_add_distrib,← Finset.mul_sum,hsum,mul_one]
      exact add_le_add_right (sum_le_sum fun i _ =>
        scaled_cost (ht.law.nonneg _ i.isLt) (hm i).budget (c i)) _

include ht hp hm in
theorem combine_response (v : E) :
    ∑ z, combineReport (b := b) q t r c Y z * deriv (line v (b.combine u q t P z)) 0 =
      b.combineGain u q r c G v := by
  let F := fun i : Fin b.count => ∑ y, report q t i y * deriv (line v (b.prob u q t i y)) 0
  have hsum : ∑ i, F i = b.gain u q v := b.report_deriv u ht v
  rw [Fintype.sum_sigma,b.combineGain_apply]
  calc
    _ = ∑ i : Fin b.count, (r * F i + √(q i) * c i * G i v) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sigma]
      calc
        _ = ∑ y, (r * report q t i y * deriv (line v (b.prob u q t i y)) 0 +
            c i / √(q i) * G i v * b.prob u q t i y 0) :=
          sum_congr rfl fun y _ => (hm i).velocity_sum (hp i)
            (f := b.prob u q t i y) ((b.prob_smooth u ht i v).diff y)
            (r * report q t i y) (c i / √(q i))
        _ = _ := by
          rw [sum_add_distrib,← Finset.mul_sum (f := fun y => b.prob u q t i y 0),
            b.prob_duration u ht,mul_right_comm (c i / √(q i)),
            scaled_mean (ht.law.nonneg i i.isLt)]
          simp only [F,Finset.mul_sum,mul_assoc]
    _ = _ := by rw [sum_add_distrib,← Finset.mul_sum,hsum]

include ht hp hm in
theorem weighted (hw : r ^ 2 + ∑ i, c i ^ 2 ≤ 1) :
    Moments (b.combine u q t P) (combineReport (b := b) q t r c Y)
      (b.combineGain u q r c G) :=
  ⟨combine_centered u ht hp hm r c,(combine_second u ht hp hm r c).trans hw,
    combine_response u ht hp hm r c⟩


end Block
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
