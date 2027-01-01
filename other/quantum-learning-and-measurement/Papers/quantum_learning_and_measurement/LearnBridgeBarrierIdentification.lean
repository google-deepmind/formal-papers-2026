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

public import Papers.quantum_learning_and_measurement.LearnBridgeBarrierPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recursive first-crossing estimate for adaptive batched experiments
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Crossing
open ProductTest Samples Real

variable {X I : Type} [Fintype X] [Fintype I] {P Q : Law X}
    {A c p q s δ w : ℝ} {j r k N : ℕ}
    {Z O : Type} {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}

variable {B : ℝ} {W : I → ℝ} {R : I → Law X}

open scoped Classical in
theorem advance (ha : 0 ≤ A) (hb : 0 < B)
    (hp : ∀ i, full (R i)) (hq : full Q)
    (hw : ∀ i, W i ∈ Set.Icc (0 : ℝ) (exp (level A B j)))
    (hd : ∑ i, divergence (R i) Q ≤ A * Fintype.card I)
    {d : X → I → ℝ} (hu : ∀ x i, d x i ≤ 1)
    (h : ∀ (x : X) (V : I → ℝ), (∀ i, V i ∈ Set.Icc (0 : ℝ) (exp (level A B (j + 1)))) →
      (∑ i, V i * d x i) ≤ s + credit A V * allowance B (j + 1)) :
    (∑ i, W i * (R i).avg (fun x => d x i)) ≤ s + credit A W * allowance B j := by
  let V := surviving R Q W (level A B (j+1))
  have hh (x) := h x (V x) fun i => valid (hw i).1 _ _ _ _
  have hc : Q.avg (fun x => credit A (V x)) ≤ credit A W :=
    credit_average ha hq (fun i => (hw i).1) _ _
  refine (compare ha hb hp hq hw hd hu).trans ((add_le_add (Q.mono hh) le_rfl).trans ?_)
  rw [Law.add,Law.const,Law.right]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
    (allowance_nonneg hb _))) le_rfl).trans ?_
  rw [add_assoc,div_eq_mul_one_div,← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (summable_cost hb j)
    (credit_nonneg ha fun i => (hw i).1))

open scoped Classical in
theorem identification {x : Z} {y : I → Z}
    (P : Policy S f r N K) (hf : Decoding f)
    (hp : Positive S) (h : Forward S x y c) (hc : 0 ≤ c) (ha : 0 ≤ A) (hb : 0 < B)
    (hn : N * c ≤ A * Fintype.card I)
    (hw : ∀ i, W i ∈ Set.Icc (0 : ℝ) (exp (level A B j))) :
    (∑ i, W i * K (y i) i) ≤
      exp (level A B (j+r)) + credit A W * allowance B j := by
  induction P generalizing j W with
  | finish o =>
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).2 (hf.valid i o).1).trans ?_
    rw [← mul_sum]
    exact (mul_le_of_le_one_right (exp_pos _).le (hf.unique o)).trans
      (le_add_of_nonneg_right (mul_nonneg (credit_nonneg ha fun i => (hw i).1)
        (allowance_nonneg hb j)))
  | lottery μ K hi _ ih =>
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (hi (y i) i).const_mul (W i)]
    refine (integral_mono
      (integrable_finsetSum _ (fun i _ => (hi (y i) i).const_mul (W i)))
      (integrable_const _) (fun w => ih w hn hw)).trans_eq (by simp)
  | @step r N k D K tail ih =>
    have hd := (D.entropy_sum (x := y) (y := fun _ => x) hp h).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k N)) hc).trans hn)
    have ht := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_left N k)) hc).trans hn
    refine advance (R := fun i => D.run (y i)) (Q := D.run x) ha hb
      (fun _ => D.full_run hp _) (D.full_run hp _) hw hd
      (d := fun w i => K w (y i) i) (fun w _ => ((tail w).unit hf.valid _ _).2) ?_
    intro w V hv
    rw [show j+(r+1)=j+1+r by omega]
    exact ih w ht hv
  | cap hr hN _ ih =>
    exact (ih ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hc).trans hn) hw).trans
      (add_le_add (Real.exp_le_exp.mpr (level_mono ha hb (Nat.add_le_add_left hr j))) le_rfl)


end Crossing
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
