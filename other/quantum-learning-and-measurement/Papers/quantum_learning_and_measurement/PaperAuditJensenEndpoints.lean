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

public import Papers.quantum_learning_and_measurement.PaperAuditJensenConstant

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Homogeneity of the remaining product and a law on endpoint vectors
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest.Averaging


variable {X Y E : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Law X} {Q : Law Y} {a : X → E} {b : Y → E} {r c : ℝ}

theorem ensemble (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1)
    (hr : 0 < r) (he : energy P Q a b = r) :
    ∃ (m : ℕ) (R : Law (Fin m)) (g : Fin m → X → ℝ),
      (∀ i x, |g i x| ≤ 1) ∧ R.avg (fun i => ‖vector P a (g i)‖^2) ≤ r ∧
      r^2/(2 * Real.exp 1) ≤ R.avg (fun i => Q.avg (fun y => ⟪vector P a (g i),b y⟫^2)) := by
  let V := Submodule.span ℝ (Set.range a ∪ Set.range b)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ
    ((Set.finite_range _).union (Set.finite_range _))
  let a' : X → V := fun x => ⟨a x, Submodule.subset_span (Or.inl (Set.mem_range_self x))⟩
  let b' : Y → V := fun y => ⟨b y, Submodule.subset_span (Or.inr (Set.mem_range_self y))⟩
  obtain ⟨m,R,g,hg,hs,hl⟩ := random_endpoint (P:=P) (Q:=Q) (a:=a') (b:=b') ha hb hr he
  have h (f : X → ℝ) : V.subtypeₗᵢ (vector P a' f) = vector P a f := by
    simp only [vector, Law.mix, map_sum, map_smul]
    rfl
  refine ⟨m,R,g,hg,?_,?_⟩
  · simp_rw [← h]
    exact hs
  · simp_rw [← h]
    refine le_trans ?_ hl
    rw [Real.exp_neg]
    field_simp
    nlinarith only [sq_nonneg r]

theorem at_zero_or_unit {m : ℕ} (hm : 2 ≤ m) {u : E} {T : ℝ}
    (h : 0 < ‖u‖ → ((‖u‖⁻¹) ^ 2 * Q.avg (fun y => ⟪u, b y⟫ ^ 2)) ^ m ≤
      T * (‖u‖⁻¹ * c) ^ 2) :
    (Q.avg (fun y => ⟪u,b y⟫^2))^m ≤ T * c^2 * (‖u‖^2)^(m-1) := by
  by_cases h0 : u = 0
  · simp only [h0,inner_zero_left,zero_pow (by decide : 2 ≠ 0),Q.const,
      norm_zero,zero_pow (by omega : m ≠ 0),zero_pow (by omega : m-1 ≠ 0),mul_zero,le_refl]
  have hu := norm_pos_iff.mpr h0
  have ht := h hu
  rw [mul_pow, mul_pow, inv_pow,inv_pow] at ht
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)] at ht
  refine ht.trans_eq ?_
  rw [show (‖u‖ ^ 2)^m = (‖u‖ ^ 2)^(m-1) * ‖u‖^2 by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]]
  field_simp

end QuantumLearning.ProductTest.Averaging

end

end Papers.quantum_learning_and_measurement
