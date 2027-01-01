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

public import Papers.quantum_learning_and_measurement.DustCarry
public import Papers.quantum_learning_and_measurement.DustUnitCost

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Verifying the integer energy on every joined list of panels
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


/-- `ledger` is given by `∫ t in (0:ℝ)..(ps.length:ℝ), ((ps.length:ℝ)-t)*‖carried ps z t‖^2`. -/
def ledger (ps : List Panel) (z : Point) : ℝ :=
  ∫ t in (0:ℝ)..(ps.length:ℝ), ((ps.length:ℝ)-t)*‖carried ps z t‖^2

theorem ledger_rec {p : Panel} {ps : List Panel} (h : Joined (p::ps)) (z : Point) :
    ledger (p::ps) z = (charge (ps.length+1) z p:ℝ)/840 + ledger ps (advancePoint z p) := by
  let f := fun t : ℝ => ((ps.length:ℝ)+1-t)*‖carried (p::ps) z t‖^2
  have hc : Continuous f :=
    (continuous_const.sub continuous_id).mul ((carried_cont h z).norm.pow 2)
  have h1 : (∫ t in (0:ℝ)..1, f t) = (charge (ps.length+1) z p:ℝ)/840 := by
    rw [← panel_cost]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp only [f,initial_panel p ps z ht,Nat.cast_add_one]
  have h2 : (∫ t in (1:ℝ)..((ps.length:ℝ)+1), f t) = ledger ps (advancePoint z p) := by
    by_cases hn : ps = []
    · simp [hn,ledger]
    rw [add_comm (ps.length:ℝ) 1]
    have ht := intervalIntegral.integral_comp_add_left (a := 0) (b := (ps.length:ℝ)) f 1
    rw [add_zero] at ht
    rw [← ht,ledger]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (Nat.cast_nonneg _)]
    intro t hx
    simp only [f,carry z h hn hx.1]
    rw [show (ps.length:ℝ)+1-(1+t) = ps.length-t by ring]
  have hc' := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 ((ps.length:ℝ)+1))
  rw [h1,h2] at hc'
  rw [ledger,List.length_cons,Nat.cast_add_one]
  exact hc'.symm

theorem exact_ledger {ps : List Panel} (h : Joined ps) (z : Point) :
    ledger ps z = (tally ps z:ℝ)/840 := by
  induction ps generalizing z with
  | nil => simp [ledger,tally]
  | cons p ps ih =>
    rw [ledger_rec h,ih (List.IsChain.tail h),tally,Int.cast_add,add_div]

theorem raw_energy :
    energy (wave template) 200 = (energyInteger:ℝ)/(36*840) := by
  have h := exact_ledger connected_samples ⟨0,0⟩
  rw [exact_tally,ledger,template_size,Nat.cast_ofNat] at h
  have he : (∫ t in (0:ℝ)..200, (200-t)*‖carried template ⟨0,0⟩ t‖^2) =
      36*energy (wave template) 200 := by
    rw [energy,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [carried,pair,Int.cast_zero,zero_mul,add_zero,zero_add,norm_smul,Real.norm_eq_abs]
    norm_num
    ring
  rw [he] at h
  linarith only [h]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
