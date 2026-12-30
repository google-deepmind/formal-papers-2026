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

public import Papers.quantum_learning_and_measurement.PaperAuditProcessSeparate
public import Papers.quantum_learning_and_measurement.PaperAuditQuotaComparison

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Controlling the probability of an error allowance
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

open PaperAudit.Quota
variable [DecidableEq L] {A F : L → Mat D} {n : ℕ} {H : Sheet D L n} {p v : ℝ}

/-- Probability of making at most m mistakes on the entire list. -/
def pass (A : L → Mat D) (H : Sheet D L n) (m : ℕ) :=
  expected A H (fun k => if k ≤ m then 1 else 0)

theorem quota_discount [Nonempty D] [Nonempty L] (hv : traceless V) (ha : source V A)
    (hh : valid V H) (hu : p ∈ upperBounds (values V A)) (m : ℕ) (v : ℝ)
    (ht : v ∈ Set.Icc (0 : ℝ) 1) :
    v^m * pass A H m ≤ (1-(1-p)+(1-p)*v)^n := by
  rw [show 1-(1-p)+(1-p)*v = v+(1-v)*p by ring]
  refine le_trans ?_ (moment hv ha hh hu ht)
  unfold pass expected
  simp only [mul_sum]
  apply sum_le_sum
  intro g _
  apply sum_le_sum
  intro k _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rp_nonneg (hh.1 g)
    (Stream.tensor_psd (fun i => ha.1 (k i))))
  split
  next he => rw [mul_one]; exact pow_le_pow_of_le_one ht.1 ht.2 he
  next => rw [mul_zero]; exact pow_nonneg ht.1 _

theorem pass_le_one [Nonempty D] [Nonempty L] (hv : traceless V) (ha : source V A)
    (hh : valid V H) (m : ℕ) : pass A H m ≤ 1 := by
  have hu : (1 : ℝ) ∈ upperBounds (values V A) := by
    rintro _ ⟨F,hF,rfl⟩
    exact score_le ha hF
  simpa using quota_discount hv ha hh hu m 1 ⟨zero_le_one,le_rfl⟩

theorem pass_zero_eq (ha : source V A) (hf : test V F) (n : ℕ) :
    pass A (copies (n := n) F) 0 = score A F ^ n := by
  have h (k : ℕ) : (if k ≤ 0 then 1 else 0 : ℝ) = 0^k := by
    cases k <;> simp
  unfold pass
  simp_rw [h]
  simpa only [zero_add,sub_zero,one_mul] using power_eq ha hf n 0

theorem upper_quota [Nonempty D] [Nonempty L] (hv : traceless V)
    (ha : source V A) (hh : valid V H) (hu : p ∈ upperBounds (values V A))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    ∃ k ≤ n, k ≤ m ∧ pass A H m ≤ Real.sqrt (12*m+1) * mass n (1-p) k := by
  rcases m.eq_zero_or_pos with hm | hm
  · subst m
    refine ⟨0,Nat.zero_le _,le_rfl,?_⟩
    simpa [mass] using quota_discount hv ha hh hu 0 0 ⟨le_rfl,zero_le_one⟩
  exact comparison hm ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩
    (fun v ht => quota_discount hv ha hh hu m v ⟨ht.1.le,ht.2⟩)

end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
