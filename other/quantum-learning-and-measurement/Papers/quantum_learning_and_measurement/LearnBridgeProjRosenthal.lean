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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjWeights

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent centered coordinates with a common moment envelope
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

variable {L : I → Law X} {f : I → X → ℝ} {K : ℕ → ℝ} {a : I → ℝ}

open scoped Classical in
theorem centered_moments (hK : ∀ j, 0 ≤ K j) (ha : ∀ i, 0 ≤ a i)
    (hz : ∀ i, (L i).avg (f i) = 0)
    (hm : ∀ i j, Samples.moment (L i) (f i) (2 * j) ≤ K j * a i ^ j)
    (j : ℕ) (A : Finset I) :
    Samples.moment (independent L) (subtotal f A) (2*j) ≤
      momentCost K j * (∑ i ∈ A, a i)^j := by
  induction j generalizing A with
  | zero => simp [Samples.moment,Law.const,momentCost]
  | succ j ih =>
    induction A using Finset.induction_on with
    | empty => simp [Samples.moment,subtotal,Law.const]
    | @insert i A hi hA =>
      refine (insert_moment hi (hz i) j).trans ?_
      rw [sum_insert hi,add_comm (a i)]
      refine le_trans ?_ (grow hK (sum_nonneg (fun k _ => ha k)) (ha i) j)
      have hi' : Samples.moment (L i) (f i) 2 ≤ K 1 * a i := by
        simpa only [Nat.mul_one,pow_one] using hm i 1
      refine add_le_add hA (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul (ih A) hi' ?_ ?_) (hm i (j+1))) (by positivity))
      · exact Samples.moment_nonneg _ _ ⟨1,rfl⟩
      exact mul_nonneg (momentCost_nn hK _) (pow_nonneg (sum_nonneg fun k _ => ha k) _)

open scoped Classical in
theorem centered_bound (hK : ∀ j, 0 ≤ K j) (ha : ∀ i, 0 ≤ a i)
    (hz : ∀ i, (L i).avg (f i) = 0)
    (hm : ∀ i j, Samples.moment (L i) (f i) (2 * j) ≤ K j * a i ^ j)
    (j : ℕ) :
    (independent L).avg (fun w => |∑ i, f i (w i)|^(2*j)) ≤
      momentCost K j * (∑ i, a i)^j := by
  simp only [(even_two_mul j).pow_abs]
  exact centered_moments hK ha hz hm j univ


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
