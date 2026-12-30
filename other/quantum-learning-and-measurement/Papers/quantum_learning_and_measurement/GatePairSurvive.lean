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

public import Papers.quantum_learning_and_measurement.GatePairFactor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive overlap survives short intervals

If all stopping overlaps vanish, each remaining overlap dominates
that of the unbroken pair. The argument permits different likelihoods
and a final allowed ending before the end of the index set.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {γ : Fin L → Angle} {allowed : Fin L → Prop}

namespace Plan

theorem live_bound (p : Plan γ allowed) (k : Fin (L + 1)) :
    (p.live k).a ≤ 1 ∧ (p.live k).b ≤ 1 := by
  induction k using Fin.induction with
  | zero =>
    rw [p.first]
    exact ⟨le_rfl,le_rfl⟩
  | succ j ih =>
    have ha : (p.live j.castSucc).a = (p.stop j).a + (p.live j.succ).a := (p.split j).left
    have hb : (p.live j.castSucc).b = (p.stop j).b + (p.live j.succ).b := (p.split j).right
    constructor <;> linarith [(p.stop j).ha,(p.stop j).hb]

theorem stop_bound (p : Plan γ allowed) (j : Fin L) :
    (p.stop j).a ≤ 1 ∧ (p.stop j).b ≤ 1 := by
  obtain ⟨ha,hb⟩ := p.probabilities
  exact ⟨(Finset.single_le_sum (fun i _ => (p.stop i).ha) (Finset.mem_univ j)).trans_eq ha,
    (Finset.single_le_sum (fun i _ => (p.stop i).hb) (Finset.mem_univ j)).trans_eq hb⟩

theorem mass_sum (p : Plan γ allowed) (G : Gram) :
    ∑ j, (G.schur (p.stop j)).mass = G.mass := by
  simp only [Gram.mass,Gram.schur,Finset.sum_add_distrib,← Finset.mul_sum,
    p.probabilities.1,p.probabilities.2,mul_one]

theorem branch_bound (p : Plan γ allowed) (G : Gram) (j : Fin L) :
    (G.schur (p.stop j)).mass ≤ G.mass :=
  (Finset.single_le_sum (fun i _ => (G.schur (p.stop i)).mass_nonneg)
    (Finset.mem_univ j)).trans_eq (p.mass_sum _)

theorem survive (p : Plan γ allowed) (h : ∀ j, (p.stop j).c = 0) (k : Fin (L + 1)) :
    (unbroken γ k).c ≤ (p.live k).c := by
  induction k using Fin.induction with
  | zero => rw [p.first,unbroken_first]
  | succ j ih =>
    have he := (p.split j).cross
    rw [h j,zero_add] at he
    rw [← he,← unbroken_step]
    let G := p.live j.castSucc
    have ht : G.a*G.b ≤ 1*1 :=
      mul_le_mul (p.live_bound _).1 (p.live_bound _).2 G.hb zero_le_one
    exact max_le_max le_rfl (sub_le_sub (mul_le_mul_of_nonneg_right ih (γ j).hk)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
        (sub_le_sub ht (pow_le_pow_left₀ (unbroken γ _).hc ih 2))) (γ j).hs))

theorem final_exists (allowed : Fin L → Prop) (ha : ∃ j, allowed j) :
    ∃ j, Final allowed j := by
  classical
  let s := Finset.univ.filter allowed
  obtain ⟨i,hi⟩ := ha
  have hs : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨s.max' hs,(Finset.mem_filter.mp (s.max'_mem hs)).2,fun k hk h => ?_⟩
  exact hk.not_ge (s.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem positive_ending (p : Plan γ allowed) (ha : ∃ j, allowed j)
    (h : ∀ j, allowed j → 0 < factor γ j) : ∃ j, allowed j ∧ 0 < (p.stop j).c := by
  obtain ⟨j,hj⟩ := final_exists allowed ha
  by_contra! hn
  have hz (i) : (p.stop i).c = 0 := by
    by_cases hi : allowed i
    · exact (hn i hi).antisymm (p.stop i).hc
    · exact congrArg Gram.c (p.forbidden i hi)
  have he := p.exhausted j.succ (fun i hi => hj.2 i (Fin.succ_le_castSucc_iff.mp hi))
  have hl := p.survive hz j.succ
  rw [he] at hl
  exact (h j hj.1).not_ge hl

end Plan

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
