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

public import Papers.quantum_learning_and_measurement.ResetBridgeDeficit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exponential reweighting of stopped overlaps
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Envelope
variable {m : Menu} {next : Fin m.L → Tree}


namespace Plan

variable (p : m.Path) {t : Fin m.L → ℝ} {a : ℝ}

theorem tilt_sum (ht : ∀ i, m.allowed i → t i ≤ a)
    (hl : 1 - (∑ i, (p.stop i).c) ≤ ∑ i, p.meanLaw i * t i) :
    (1-a)*(1-∑ i, (p.stop i).c) ≤ ∑ i, (p.stop i).c*t i := by
  have he : (∑ i, (p.meanLaw i - (p.stop i).c)*t i) ≤
      ∑ i, (p.meanLaw i - (p.stop i).c)*a := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : m.allowed i
    · exact mul_le_mul_of_nonneg_left (ht _ hi) (sub_nonneg.mpr (p.stop i).c_le)
    · rw [p.legal.2.2 i hi,p.forbidden _ hi]
      change ((0:ℝ)-0)*t i ≤ (0-0)*a
      simp
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,p.legal.2.1] at he
  simp only [sub_mul,Finset.sum_sub_distrib] at he
  linarith only [he,hl]

theorem tilt (ha : a < 1) (ht : ∀ i, m.allowed i → t i ≤ a)
    (hl : 1 - (∑ i, (p.stop i).c) ≤ ∑ i, p.meanLaw i * t i) :
    1 ≤ ∑ i, (p.stop i).c * Real.exp (t i / (1-a)) := by
  have he := p.tilt_sum ht hl
  have hu : 1 - ∑ i, (p.stop i).c ≤ (∑ i, (p.stop i).c*t i) / (1-a) :=
    (le_div_iff₀ (sub_pos.mpr ha)).mpr ((mul_comm _ _).trans_le he)
  calc
    _ ≤ (∑ i, (p.stop i).c*t i) / (1-a) + ∑ i, (p.stop i).c := sub_le_iff_le_add.mp hu
    _ = ∑ i, (p.stop i).c*(t i/(1-a)+1) := by
      rw [Finset.sum_div,← Finset.sum_add_distrib]
      simp only [mul_add,mul_div_assoc,mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (p.stop i).hc

end Plan

namespace Envelope.Parameters

open _root_.Papers.quantum_learning_and_measurement.QuantumLearning.GatePair.Tree
variable (P : Parameters) {n : ℝ} {t : Tree}

/-- `charge` is given by `P.C/2 * P.paid m i.succ`. -/
def charge (m : Menu) (i : Fin m.L) := P.C/2 * P.paid m i.succ

/-- `largest` is given by `P.C/2 * (P.u*n + 2*P.W/P.r)`. -/
def largest (n : ℝ) := P.C/2 * (P.u*n + 2*P.W/P.r)

theorem charge_le (next : Fin m.L → Tree) (hw : (node m next).energy ≤ P.W)
    (hb : (node m next).budget ≤ n) (i : Fin m.L) (hi : m.allowed i) :
    P.charge m i ≤ P.largest n := by
  have hs := (sq_width next hi).trans hw
  have hc := (P.paid_cap m i.succ).2
  rw [Fin.val_succ,Nat.cast_add_one] at hc
  have hl := ((le_add_of_nonneg_right (next i).budget_nonneg).trans
    ((budget_max m next).2 i hi)).trans hb
  apply mul_le_mul_of_nonneg_left _ (div_nonneg P.cpos (by norm_num : (0:ℝ) ≤ 2))
  refine hc.trans ?_
  have h := min_le_left P.threshold ((width m.γ i.succ)^2)
  unfold threshold at h ⊢
  rw [mul_div_assoc]
  linarith only [h,mul_le_mul_of_nonneg_left hl P.positive.le,
    div_le_div_of_nonneg_right hs P.rpos.le]

theorem charged (next : Fin m.L → Tree) (hw : (node m next).energy ≤ P.W) (p : m.Path) :
    1 - (∑ i, (p.stop i).c) ≤ ∑ i, p.meanLaw i * P.charge m i := by
  obtain ⟨j,hj⟩ := Plan.final_exists _ m.available
  have h := P.local_cauchy p.legal hj ((sq_width next hj.1).trans hw)
  refine p.deficit.trans ((div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by unfold charge; ring

end Envelope.Parameters
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
