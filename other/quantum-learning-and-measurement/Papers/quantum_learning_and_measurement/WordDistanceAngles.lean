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

public import Papers.quantum_learning_and_measurement.WordFamilyTen
public import Papers.quantum_learning_and_measurement.WordBinaryNetwork

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Imaginary part of a product in the right half plane
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


variable {ι : Type} {z : ι → ℂ} {m : ℝ}

theorem product_lower (I : Finset ι) (hm : 0 ≤ m)
    (hi : ∀ i, 0 ≤ (z i).im) (hr : ∀ i, (z i).re ≤ 1)
    (hp : ∀ J : Finset ι, m ≤ (∏ i ∈ J, z i).re) :
    (∏ i ∈ I, z i).re * ∑ i ∈ I, (z i).im ≤ (∏ i ∈ I, z i).im := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hn ih =>
    have hr0 := hm.trans (hp I)
    have hi0 := (mul_nonneg hr0 (Finset.sum_nonneg (fun j _ => hi j))).trans ih
    have hn0 := hm.trans (hp {i})
    simp only [Finset.prod_singleton] at hn0
    have he : (z i * ∏ j ∈ I, z j).re ≤ (∏ j ∈ I, z j).re * (z i).re := by
      rw [Complex.mul_re, mul_comm (z i).re]
      exact sub_le_self _ (mul_nonneg (hi i) hi0)
    have h1 := he.trans (mul_le_of_le_one_right hr0 (hr i))
    rw [Finset.prod_insert hn, Finset.sum_insert hn, mul_add, Complex.mul_im, add_comm _ ((z i).im
        * _)]
    apply add_le_add
    · rw [mul_comm (z i).im]; exact mul_le_mul_of_nonneg_right h1 (hi i)
    · refine (mul_le_mul_of_nonneg_right he (Finset.sum_nonneg (fun j _ => hi j))).trans ?_
      rw [mul_comm _ (z i).re, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hn0

theorem product_lower_all [Fintype ι] (hm : 0 ≤ m)
    (hi : ∀ i, 0 ≤ (z i).im) (hr : ∀ i, (z i).re ≤ 1)
    (hp : ∀ J : Finset ι, m ≤ (∏ i ∈ J, z i).re) :
    m * ∑ i, (z i).im ≤ (∏ i, z i).im :=
  (mul_le_mul_of_nonneg_right (hp _) (Finset.sum_nonneg (fun j _ => hi j))).trans
    (product_lower _ hm hi hr hp)

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
