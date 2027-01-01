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

public import Papers.quantum_learning_and_measurement.ResetBridgePotential

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounds for all prefix costs and for the weighted Cauchy factor
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Envelope
open ResetInventory

variable {u T a b r W : ℝ}


lemma extra_bound (ht : 0 < T) (hw : T ≤ W) (ha : a ^ 2 ≤ W) :
    extra T a ≤ 1 + Real.log (W/T)/4 := by
  have hp := ht.trans_le hw
  rw [Real.log_div hp.ne' ht.ne',extra]
  split
  case isTrue => linarith only [Real.log_le_log ht hw]
  case isFalse h => linarith only [Real.log_le_log (ht.trans (lt_of_not_ge h)) ha]

lemma total_cap (hu : 0 < u) (hw : u ≤ W) (hr : 1 ≤ r) (ha : a ^ 2 ≤ W) :
    total u (W/r) r a ≤ coefficient W u r := by
  have hp := hu.trans_le hw
  have hr' := zero_lt_one.trans_le hr
  have he : base u a ≤ 2 + Real.log (W/u)/4 := by
    unfold base
    linarith only [min_le_left (1:ℝ) (a^2/u),extra_bound hu hw ha]
  refine add_le_add he ?_
  split
  case isTrue h =>
    subst r
    rw [div_one,extra,ite_eq_left ha,mul_zero]
  case isFalse =>
    have hw' := div_le_self hp.le hr
    have h := extra_bound (div_pos hp hr') hw' ha
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hp.ne'] at h
    exact mul_le_mul_of_nonneg_left h hr'.le

lemma price_cap (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : a ≤ b) :
    price u T r a b ≤ u + (b^2-a^2) ∧
    price u T r a b ≤ u + (min T (b^2)-min T (a^2)) + (b^2-a^2)/r := by
  have h := pow_le_pow_left₀ ha hb 2
  have ht := div_nonneg (sub_nonneg.mpr h) (zero_le_one.trans hr)
  unfold price
  split
  case isTrue he =>
    rw [min_eq_right he,min_eq_right (h.trans he)]
    exact ⟨le_rfl,le_add_of_nonneg_right ht⟩
  case isFalse =>
    exact ⟨add_le_add le_rfl (div_le_self (sub_nonneg.mpr h) hr),
      add_le_add (le_add_of_nonneg_right (sub_nonneg.mpr (min_le_min le_rfl h))) le_rfl⟩

/-- Fields of `Parameters` for bounds for all prefix costs and for the weighted Cauchy factor:
`W`, `u`, `r`, `positive`, `small`, `scale`. -/
structure Parameters where
  /-- `Parameters.W` has type `ℝ`. -/
  W : ℝ
  /-- `Parameters.u` has type `ℝ`. -/
  u : ℝ
  /-- `Parameters.r` has type `ℝ`. -/
  r : ℝ
  /-- `Parameters.positive` has type `0 < u`. -/
  positive : 0 < u
  /-- `Parameters.small` has type `u ≤ W`. -/
  small : u ≤ W
  /-- `Parameters.scale` has type `1 ≤ r`. -/
  scale : 1 ≤ r

namespace Parameters

variable (P : Parameters) {m : Menu}

/-- `threshold` is given by `P.W / P.r`. -/
def threshold := P.W / P.r
/-- `C` is given by `coefficient P.W P.u P.r`. -/
def C := coefficient P.W P.u P.r

lemma rpos : 0 < P.r := zero_lt_one.trans_le P.scale
lemma wpos : 0 < P.W := P.positive.trans_le P.small
lemma tpos : 0 < P.threshold := div_pos P.wpos P.rpos

lemma cpos : 0 ≤ P.C := by
  have hu := Real.log_nonneg ((one_le_div P.positive).mpr P.small)
  have hr := Real.log_nonneg P.scale
  have hp := P.rpos
  unfold C coefficient
  split <;> positivity

/-- `fee` is given by `price P.u P.threshold P.r (width m.γ i.castSucc) (width m.γ i.succ)`. -/
def fee (m : Menu) (i : Fin m.L) :=
  price P.u P.threshold P.r (width m.γ i.castSucc) (width m.γ i.succ)

/-- `paid` is given by `∑ i ∈ past k, P.fee m i`. -/
def paid (m : Menu) (k : Fin (m.L + 1)) := ∑ i ∈ past k, P.fee m i

lemma width_step (m : Menu) (i : Fin m.L) : width m.γ i.castSucc ≤ width m.γ i.succ := by
  rw [width_succ]
  exact le_add_of_nonneg_right (m.γ i).nonneg

lemma fee_pos (m : Menu) (i : Fin m.L) : 0 < P.fee m i :=
  price_pos P.positive P.scale (width_nonneg _ _) (width_step _ _)

lemma paid_nonneg (m : Menu) (i : Fin (m.L + 1)) : 0 ≤ P.paid m i :=
  Finset.sum_nonneg fun _ _ => (P.fee_pos _ _).le

theorem paid_cap (m : Menu) (k : Fin (m.L + 1)) :
    P.paid m k ≤ P.u*k.val + (width m.γ k)^2 ∧
    P.paid m k ≤ P.u*k.val + min P.threshold ((width m.γ k)^2) + (width m.γ k)^2/P.r := by
  induction k using Fin.induction with
  | zero => simp [paid,past_zero,width,min_eq_right P.tpos.le]
  | succ i ih =>
    have hh := price_cap (u := P.u) (T := P.threshold) P.scale (width_nonneg _ _) (width_step m i)
    rw [paid,sum_past_succ,Fin.val_succ,Nat.cast_add_one,fee]
    unfold paid at ih
    simp only [Fin.val_castSucc] at ih
    rw [sub_div] at hh
    constructor <;> linarith only [hh.1,hh.2,ih.1,ih.2]

theorem factor_cost (m : Menu) (k : Fin (m.L + 1)) :
    ∑ i ∈ past k, (m.γ i).θ^2 / P.fee m i ≤ total P.u P.threshold P.r (width m.γ k) := by
  induction k using Fin.induction with
  | zero => simp [width,past_zero,total_zero P.positive P.tpos]
  | succ i ih =>
    rw [sum_past_succ]
    have h := step P.positive P.tpos P.scale (width_nonneg _ _) (width_step m i)
    rw [show width m.γ i.succ - width m.γ i.castSucc = (m.γ i).θ from
      (congrArg (· - _) (width_succ m.γ i)).trans (add_sub_cancel_left ..)] at h
    exact (add_le_add ih h).trans_eq (add_sub_cancel ..)

end Parameters
end Envelope
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
