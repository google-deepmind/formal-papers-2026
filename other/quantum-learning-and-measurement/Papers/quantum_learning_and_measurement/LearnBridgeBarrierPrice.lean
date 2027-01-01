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

public import Papers.quantum_learning_and_measurement.LearnBridgeBarrierSteps

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bound on first crossings for the likelihood weights of all alternatives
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
theorem priced (ha : 0 ≤ A) (hb : 0 < B) (hs : 0 ≤ s)
    (hp : ∀ i, full (R i)) (hq : full Q)
    (hw : ∀ i, W i ∈ Set.Icc (0 : ℝ) (exp s))
    (hd : ∑ i, divergence (R i) Q ≤ A * Fintype.card I)
    (j : ℕ) :
    (∑ i, W i * (R i).avg (cross (R i) Q (W i) (s + step A B s j))) ≤
      credit A W / size B j := by
  have ht := step_pos ha hb s j
  have h₁ : ∑ i, W i * (divergence (R i) Q + 1) ≤
      exp s * (A * Fintype.card I) + ∑ i, W i := by
    calc
      _ ≤ ∑ i, (exp s * divergence (R i) Q + W i) := by
        refine sum_le_sum fun i _ => ?_
        rw [mul_add,mul_one]
        exact add_le_add (mul_le_mul_of_nonneg_right (hw i).2 (divergence_nonneg (hp i) hq))
          le_rfl
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hd (exp_pos _).le) le_rfl
  have h₂ : ∑ i, W i ≤ exp s * ∑ i, W i :=
    le_mul_of_one_le_left (sum_nonneg fun i _ => (hw i).1) (one_le_exp_iff.mpr hs)
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (markov (hp i) hq (hw i).2 ht) (hw i).1).trans ?_
  simp only [← mul_div_assoc,← sum_div]
  refine (div_le_div_of_nonneg_right (h₁.trans (add_le_add le_rfl h₂)) ht.le).trans_eq ?_
  have hp' := size_pos hb j
  unfold credit step
  field_simp


open scoped Classical in
/-- `surviving` is given by `kept (R i) Q (W i) s x`. -/
def surviving (R : I → Law X) (Q : Law X) (W : I → ℝ) (s : ℝ) (x : X) (i : I) :=
  kept (R i) Q (W i) s x

open scoped Classical in
theorem compare (ha : 0 ≤ A) (hb : 0 < B)
    (hp : ∀ i, full (R i)) (hq : full Q)
    (hw : ∀ i, W i ∈ Set.Icc (0 : ℝ) (exp (level A B j)))
    (hd : ∑ i, divergence (R i) Q ≤ A * Fintype.card I)
    {d : X → I → ℝ} (hu : ∀ x i, d x i ≤ 1) :
    (∑ i, W i * (R i).avg (fun x => d x i)) ≤
      Q.avg (fun x => ∑ i, surviving R Q W (level A B (j+1)) x i * d x i) +
        credit A W / size B j := by
  refine (sum_le_sum fun i _ => split hq (hw i).1 (R i) (level A B (j+1))
    (fun x => hu x i)).trans ?_
  rw [sum_add_distrib,Law.sum_avg,level]
  exact add_le_add le_rfl (priced ha hb (level_nonneg ha hb _) hp hq hw hd j)


end Crossing
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
