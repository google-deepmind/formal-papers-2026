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

public import Papers.quantum_learning_and_measurement.ResetBridgePrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local weighted Cauchy inequality and global stopping budget
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Envelope
variable {m : Menu} {next : Fin m.L → Tree}


namespace Tree

/-- `budget` is given by `fun i : Fin m.L => ((i.val:ℝ)+1) + (next i).budget f (m.maximizer
f).choose`. -/
def budget : Tree → ℝ
  | .done => 0
  | .node m next =>
    let f := fun i : Fin m.L => ((i.val:ℝ)+1) + (next i).budget
    f (m.maximizer f).choose

theorem budget_max (m : Menu) (next : Fin m.L → Tree) :
    (∃ i, m.allowed i ∧ (node m next).budget =
      ((i.val:ℝ)+1) + (next i).budget) ∧
    ∀ i, m.allowed i → ((i.val:ℝ)+1) + (next i).budget ≤ (node m next).budget := by
  let f := fun i : Fin m.L => ((i.val:ℝ)+1) + (next i).budget
  rw [budget]
  exact ⟨⟨_,(m.maximizer f).choose_spec.1,rfl⟩,(m.maximizer f).choose_spec.2⟩

theorem budget_nonneg (t : Tree) : 0 ≤ t.budget := by
  induction t with
  | done => exact le_rfl
  | node m next ih =>
    obtain ⟨i,_,he⟩ := (budget_max m next).1
    rw [he]
    exact add_nonneg (by positivity) (ih i)

theorem budget_child (next : Fin m.L → Tree) {i : Fin m.L} (hi : m.allowed i) :
    (next i).budget ≤ (node m next).budget :=
  (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ i.val+1)).trans ((budget_max m next).2 i hi)

theorem sq_width (next : Fin m.L → Tree) {i : Fin m.L} (hi : m.allowed i) :
    (width m.γ i.succ)^2 ≤ (node m next).energy :=
  (le_add_of_nonneg_right (next i).energy_nonneg).trans ((energy_max m next).2 i hi)

end Tree

namespace Envelope.Parameters

open _root_.Papers.quantum_learning_and_measurement.QuantumLearning.GatePair.Tree
variable (P : Parameters)

lemma local_cauchy {q : Fin m.L → ℝ} (hq : m.Law q)
    {j : Fin m.L} (hj : Final m.allowed j) (hw : (width m.γ j.succ) ^ 2 ≤ P.W) :
    m.signal q ^ 2 ≤ P.C * ∑ i, q i * P.paid m i.succ := by
  let f := fun i => (m.γ i).θ / Real.sqrt (P.fee m i)
  let g := fun i => Real.sqrt (P.fee m i) * Real.sqrt (tailMass q i.castSucc)
  have he : (∑ i ∈ past j.succ, f i * g i) = m.signal q := by
    calc
      _ = ∑ i ∈ past j.succ, (m.γ i).θ * Real.sqrt (tailMass q i.castSucc) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold f g
        rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (P.fee_pos m i)).ne']
      _ = _ := by
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hi
        rw [hq.exhausted hj (show j < i by simpa [mem_past] using hi),Real.sqrt_zero,mul_zero]
  have hf : (∑ i ∈ past j.succ, f i ^ 2) ≤ P.C := by
    refine le_trans ?_ ((P.factor_cost m j.succ).trans (total_cap P.positive P.small P.scale hw))
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by
      rw [show f i = _ from rfl,div_pow,Real.sq_sqrt (P.fee_pos _ _).le])
  have hg : (∑ i ∈ past j.succ, g i ^ 2) ≤ ∑ i, q i * P.paid m i.succ := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)) (le_of_eq ?_)
    refine Eq.trans ?_ (cross_sum q (P.fee m))
    exact Finset.sum_congr rfl fun i _ => by
      rw [show g i = _ from rfl,mul_pow,Real.sq_sqrt (P.fee_pos _ _).le,
        Real.sq_sqrt (hq.tail _)]
  rw [← he]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul hf hg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) P.cpos)

/-- `cost` is given by `t.energy + P.u*t.budget`. -/
def cost (t : Tree) := t.energy + P.u*t.budget

lemma cost_nonneg (t : Tree) : 0 ≤ P.cost t :=
  add_nonneg t.energy_nonneg (mul_nonneg P.positive.le t.budget_nonneg)

lemma cost_step (next : Fin m.L → Tree) {j : Fin m.L} (hj : m.allowed j) :
    P.paid m j.succ + P.cost (next j) ≤ P.cost (node m next) := by
  have hp := (P.paid_cap m j.succ).1
  rw [Fin.val_succ,Nat.cast_add_one] at hp
  unfold cost
  linarith only [hp,(energy_max m next).2 j hj,
    mul_le_mul_of_nonneg_left ((budget_max m next).2 j hj) P.positive.le]

theorem information (t : Tree) (hw : t.energy ≤ P.W) : t.info ≤ P.C * P.cost t := by
  induction t with
  | done => simp [info,cost,budget,Tree.energy]
  | node m next ih =>
    obtain ⟨q,hq,he⟩ := (info_max m next).1
    obtain ⟨j,hj⟩ := Plan.final_exists _ m.available
    have hh := P.local_cauchy hq hj ((sq_width next hj.1).trans hw)
    rw [he]
    refine (add_le_add hh le_rfl).trans ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ i, q i * (P.C * P.cost (node m next)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : m.allowed i
        · rw [mul_left_comm P.C,← mul_add]
          apply mul_le_mul_of_nonneg_left _ (hq.1 i)
          refine le_trans (add_le_add le_rfl (ih i ((energy_child _ hi).trans hw))) ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (P.cost_step next hi) P.cpos
        · simp [hq.2.2 i hi]
      _ = _ := by rw [← Finset.sum_mul,hq.2.1,one_mul]

end Envelope.Parameters

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
