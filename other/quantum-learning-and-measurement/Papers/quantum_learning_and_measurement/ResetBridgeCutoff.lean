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

public import Papers.quantum_learning_and_measurement.ResetBridgeThreshold

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing a readout before small survival tails

At least half of the total weighted angle is accumulated before
the conditional quadratic charge would become too large.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Menu
variable {m : Menu} {q k : Fin m.L → ℝ}


/-- `earned` is given by `∑ j ∈ past i, (m.γ j).θ * Real.sqrt (tailMass q j.castSucc)`. -/
def earned (m : Menu) (q : Fin m.L → ℝ) (i : Fin (m.L + 1)) : ℝ :=
  ∑ j ∈ past i, (m.γ j).θ * Real.sqrt (tailMass q j.castSucc)

theorem earned_zero (m : Menu) (q : Fin m.L → ℝ) : m.earned q 0 = 0 := by
  simp [earned,past_zero]

theorem earned_last (m : Menu) (q : Fin m.L → ℝ) :
    m.earned q (Fin.last m.L) = m.signal q := by simp [earned,past_last,signal]

theorem earned_next (m : Menu) (q : Fin m.L → ℝ) (i : Fin m.L) :
    m.earned q i.succ = m.earned q i.castSucc +
      (m.γ i).θ * Real.sqrt (tailMass q i.castSucc) :=
  sum_past_succ _ _

theorem earned_mono (m : Menu) (q : Fin m.L → ℝ) : Monotone (m.earned q) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (show past i ⊆ past j from fun k hk => mem_past.mpr ((mem_past.mp hk).trans_le hij))
    fun _ _ _ => mul_nonneg (Angle.nonneg _) (Real.sqrt_nonneg _)

theorem earned_range (m : Menu) (q : Fin m.L → ℝ) (i) :
    m.earned q i ∈ Set.Icc (0:ℝ) (m.signal q) :=
  ⟨(m.earned_zero q).symm.trans_le (m.earned_mono q (Fin.zero_le _)),
    (m.earned_mono q (Fin.le_last _)).trans_eq (m.earned_last _)⟩

lemma angle_le {i j : Fin m.L} (h : i ≤ j) : (m.γ i).θ ≤ width m.γ j.succ := by
  rw [width,past_succ]
  exact Finset.single_le_sum (fun k _ => (m.γ k).nonneg) (Finset.mem_Iic.mpr h)

variable {x B : ℝ}

theorem Law.cutoff (h : m.Law q) {j : Fin m.L} (hj : Final m.allowed j)
    (hx : 0 ≤ x) (hb : 0 < B) (hw : x * width m.γ j.succ ≤ B) :
    ∃ t ≤ j, x*m.signal q ≤ 2*B*Real.sqrt (tailMass q t.castSucc) ∧
      x*m.signal q / 2 ≤ x*m.earned q t.succ := by
  let S := x*m.signal q
  let T := (Finset.Iic j).filter (fun i => S ≤ 2*B*Real.sqrt (tailMass q i.castSucc))
  have hs : S ≤ B := (mul_le_mul_of_nonneg_left (h.signal_le hj) hx).trans hw
  have hn : T.Nonempty := by
    let i : Fin m.L := ⟨0,(Nat.zero_le _).trans_lt j.isLt⟩
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _),?_⟩⟩
    rw [show i.castSucc = 0 from rfl,h.unit,Real.sqrt_one,mul_one]
    linarith
  let t := T.max' hn
  obtain ⟨ht,ht'⟩ := Finset.mem_filter.mp (T.max'_mem hn)
  refine ⟨t,Finset.mem_Iic.mp ht,ht',?_⟩
  let g := fun i => (m.γ i).θ * Real.sqrt (tailMass q i.castSucc)
  let A := past j.succ
  let D := past t.succ
  have ha : D ⊆ A := by
    unfold D A
    rw [past_succ,past_succ]
    exact Finset.Iic_subset_Iic.mpr (Finset.mem_Iic.mp ht)
  have he : m.earned q j.succ = m.signal q := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    exact mul_eq_zero_of_right _ (by rw [h.exhausted hj
      (show j < i by simpa [mem_past] using hi),Real.sqrt_zero])
  have he' : (∑ i ∈ A \ D, g i) + m.earned q t.succ = m.signal q :=
    (Finset.sum_sdiff ha).trans he
  have hg : 2*B * (∑ i ∈ A \ D, g i) ≤ (width m.γ j.succ) * S := by
    rw [Finset.mul_sum,width,Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum (g := fun i => (m.γ i).θ*S) ?_) ?_
    · intro i hi
      obtain ⟨hi',hd⟩ := Finset.mem_sdiff.mp hi
      have hi'' : t < i := by simpa [D,mem_past] using hd
      have hu : 2*B*Real.sqrt (tailMass q i.castSucc) ≤ S := by
        by_contra! hu
        exact hi''.not_ge (T.le_max' _ (Finset.mem_filter.mpr
          ⟨by simpa [A,past_succ] using hi',hu.le⟩))
      unfold g
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hu (Angle.nonneg _)
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun _ _ _ => mul_nonneg (Angle.nonneg _) (mul_nonneg hx (m.signal_nonneg q))
  have h' := mul_le_mul_of_nonneg_left hg hx
  have h'' := mul_le_mul_of_nonneg_right hw (show 0 ≤ S from mul_nonneg hx (m.signal_nonneg _))
  rw [eq_sub_iff_add_eq.mpr he'] at h'
  apply le_of_mul_le_mul_left _ hb
  unfold S at *
  linarith only [h',h'']

end Menu
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
