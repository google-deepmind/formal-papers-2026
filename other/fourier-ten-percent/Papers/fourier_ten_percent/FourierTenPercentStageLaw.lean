/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierFreeModelStageData
public import Papers.fourier_ten_percent.FourierFreeModelReference
public import Papers.fourier_ten_percent.FourierMatrixConcentrationSites
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact color marginals of the Bernoulli clock at each old stage. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierTenPercentStageLaw

open Finset Matrix FourierBinaryBranch FourierFreeModel FourierMatrixConcentrationHistory
open RandomColorOpenPath FourierMatrixConcentrationSites

/-- Probability that a site has been revealed after j independent clock trials. -/
def exposure (θ : ℝ) (j : ℕ) := 1-(1-θ)^j

theorem exposure_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (j : ℕ) :
    0≤exposure θ j :=
  sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hθ') (by linarith))

theorem exposure_le_one {θ : ℝ} (hθ' : θ ≤ 1) (j : ℕ) : exposure θ j≤1 :=
  sub_le_self _ (pow_nonneg (sub_nonneg.mpr hθ') j)

/-- Three-state color probabilities after j exposure steps for the one-tenth selector. -/
@[expose] def stageMass {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (j : ℕ) : ColorMass Bool (Fin 3) :=
  fun _ => dilutedMass (1/10) (exposure θ j) (by norm_num) (by norm_num)
    (exposure_nonneg hθ hθ' j) (exposure_le_one hθ' j)

/-- Independent Bernoulli law with success probability one tenth at every site. -/
@[expose] def siteLaw (I : Type*) : Law I Bool :=
  selectorLaw I (θ := 1/10) (by norm_num) (by norm_num)

private def decode (a : Fin 3) : Option Bool := ![none,some false,some true] a

private theorem atom_iff {J : ℕ} (j : ℕ) (z : Fin (J + 1) × Bool) (a : Fin 3) :
    stageAtom j z = a ↔ observed j z = decode a := by
  unfold stageAtom
  fin_cases a <;> (cases h : observed j z with
    | none => decide
    | some b => cases b <;> decide)

variable {I : Type*} {J : ℕ} [Fintype I]

omit [Fintype I] in
theorem stage_atom {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {j : ℕ} (h : j ≤ J)
    (i : I) (a : Fin 3) (s : Bool) :
    (imageLaw (clockLaw (siteLaw I) hθ hθ' J) (fun _ => stageAtom j)).p i a =
      (stageMass hθ hθ' j s).val a := by
  trans (imageLaw (clockLaw (siteLaw I) hθ hθ' J) (fun _ => observed j)).p i (decode a)
  · unfold imageLaw
    apply sum_congr rfl
    intro z _
    rw [atom_iff]
  · rw [observed_atom (siteLaw I) hθ hθ' h]
    fin_cases a <;> simp [decode, stageMass, dilutedMass, exposure, siteLaw,
        selectorLaw, RandomColorCapture.captureP]

omit [Fintype I] in
theorem diluted_centered {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {j : ℕ}
    (h : j ≤ J) (a : Bool × Fin 3) (i : I) :
    ∑ z, (clockLaw (siteLaw I) hθ hθ' J).p i z *
      indicatorCentered (stageMass hθ hθ' j) a (stageAtom j z) = 0 := by
  let P := clockLaw (siteLaw I) hθ hθ' J
  change ∑ z, P.p i z * indicatorCentered (stageMass hθ hθ' j) a (stageAtom j z) = 0
  simp only [indicatorCentered,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    ←sum_mul,P.total,one_mul]
  apply sub_eq_zero.mpr
  trans (imageLaw P (fun _ => stageAtom j)).p i a.2
  · unfold imageLaw
    apply sum_congr rfl
    intro z _
    by_cases hz : stageAtom j z = a.2 <;> simp [hz]
  · exact stage_atom hθ hθ' h i a.2 a.1

theorem diluted_bounded {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {j : ℕ}
    (a : Bool × Fin 3) (k : Fin 3) :
    |indicatorCentered (stageMass hθ hθ' j) a k| ≤ 1 := by
  have lo := (stageMass hθ hθ' j a.1).property.1 a.2
  have hi : (stageMass hθ hθ' j a.1).val a.2 ≤ 1 := by
    have bound := single_le_sum (s := univ)
      (fun l _ => (stageMass hθ hθ' j a.1).property.1 l) (mem_univ a.2)
    simpa only [(stageMass hθ hθ' j a.1).property.2] using bound
  unfold indicatorCentered
  split_ifs <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A color occurring in a valid old-stage sample has positive dilution
mass whenever the one-step clock probability is strictly between zero and one. -/
theorem sampled_atom_pos {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (j : ℕ)
    (s : Bool) (z : Fin (J + 1) × Bool) :
    0 < (stageMass hθ.le hθ'.le j s).val (stageAtom j z) := by
  by_cases seen : z.1.val<j
  · have jpos : j ≠ 0 := by omega
    have early : 0<exposure θ j := by
      apply sub_pos.mpr (pow_lt_one₀ (by linarith) (by linarith) jpos)
    unfold stageAtom observed
    rw [ite_eq_left seen]
    cases z.2
    · change 0 < exposure θ j * (1 - (1 / 10 : ℝ))
      exact mul_pos early (by norm_num)
    · change 0 < exposure θ j * (1 / 10 : ℝ)
      exact mul_pos early (by norm_num)
  · have late : 0 < (1-θ)^j := pow_pos (sub_pos.mpr hθ') _
    unfold stageAtom observed
    rw [ite_eq_right seen]
    simpa [stageMass,dilutedMass,exposure] using late

end FourierTenPercentStageLaw

end

end Papers.fourier_ten_percent
