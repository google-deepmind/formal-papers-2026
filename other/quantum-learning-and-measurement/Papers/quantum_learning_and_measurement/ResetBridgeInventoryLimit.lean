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

public import Papers.quantum_learning_and_measurement.ResetBridgeInventorySignal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A sequence of actual endpoint supplies with the quarter coefficient
-/

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory

open StopTail

namespace Geometric

variable {M : ℝ} {L n : ℕ} {g : Grid n}


lemma log_unbounded : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma log_log_ratio :
    Tendsto (fun m : ℕ => Real.log (Real.log m) / Real.log m) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_unbounded

lemma floor_estimates :
    ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log m ∧ 0 < length m ∧
      Real.log m/2 - 6*Real.log (Real.log m) - Real.log 2 ≤ Real.log (length m) ∧
      Real.log (length m) ≤ Real.log m / 2 := by
  filter_upwards [log_unbounded.eventually_ge_atTop 1, eventually_gt_atTop 0,
    log_log_ratio.eventually (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num))] with m h hm hr
  have hp : 0 < Real.log m := by linarith
  let z := Real.sqrt m / (Real.log m)^6
  have hz : 0 < z := by unfold z;positivity
  have he : Real.log z = Real.log m/2 - 6*Real.log (Real.log m) := by
    rw [show z = _ from rfl,Real.log_div (by positivity) (by positivity),Real.log_sqrt
      (by positivity),Real.log_pow]
    norm_num
  have hn : 1 ≤ z := by
    rw [← Real.log_le_log_iff zero_lt_one hz,Real.log_one,he]
    linarith only [(div_lt_iff₀ hp).mp hr]
  have hL : 0 < length m := Nat.floor_pos.mpr hn
  have hLp : 0 < (length m : ℝ) := Nat.cast_pos.mpr hL
  have hL1 : 1 ≤ (length m : ℝ) := Nat.one_le_cast.mpr hL
  have hL2 : z < (length m : ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨h,hL,?_,?_⟩
  · rw [← he,← Real.log_div hz.ne' (by norm_num : (2:ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith only [hL1,hL2])
  · refine (Real.log_le_log hLp (show (length m : ℝ) ≤ z from Nat.floor_le hz.le)).trans ?_
    linarith only [he,Real.log_nonneg h]

/-- `sequence` has type `Schedule` in A sequence of actual endpoint supplies with the quarter
coefficient. -/
def sequence (m : ℕ) : Schedule :=
  if h : 0 < length m then supply (Real.log m) h else supply 1 (show 0 < 1 by decide)

theorem estimates : ∀ᶠ m : ℕ in atTop, Estimates m (sequence m) := by
  filter_upwards [floor_estimates] with m hm
  obtain ⟨hp,hl,_,hu⟩ := hm
  rw [sequence,dite_eq_left hl]
  exact ⟨count_bound hp hl (by linarith),last _ _,atom_lower hp hl⟩

theorem signal_limit :
    Tendsto (fun m => (sequence m).H / Real.log m) atTop (𝓝 (1/4)) := by
  have hzero (x : ℝ) :
      Tendsto (fun m : ℕ => x / Real.log m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_unbounded
  have h₁ : Tendsto (fun m : ℕ =>
      (1/2-7*(Real.log (Real.log m)/Real.log m)-Real.log 2/Real.log m)/(2+1/Real.log m))
      atTop (𝓝 (1/4)) := by
    have hx := (((tendsto_const_nhds (x := (1/2:ℝ))).sub
      ((tendsto_const_nhds (x := (7:ℝ))).mul log_log_ratio)).sub (hzero (Real.log 2))).div
        ((tendsto_const_nhds (x := (2:ℝ))).add (hzero 1)) (by norm_num)
    norm_num at hx
    simpa only [one_div,Pi.div_def] using hx
  have h₂ : Tendsto (fun m : ℕ => 1/Real.log m + 1/4) atTop (𝓝 (1/4)) := by
    simpa using (hzero 1).add (tendsto_const_nhds (x := (1/4:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [floor_estimates] with m hm
    obtain ⟨hp,hl,hlo,_⟩ := hm
    have hm' : 0 < Real.log m := by linarith
    rw [sequence,dite_eq_left hl]
    refine le_trans ?_ (div_le_div_of_nonneg_right (signal_lower hp hl) hm'.le)
    rw [div_right_comm (Real.log (length m) - _)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    field_simp
    linarith only [hlo]
  · filter_upwards [floor_estimates] with m hm
    obtain ⟨hp,hl,_,hhi⟩ := hm
    have hm' : 0 < Real.log m := by linarith
    rw [sequence,dite_eq_left hl]
    refine (div_le_div_of_nonneg_right (signal_upper (Real.log m) hl) hm'.le).trans ?_
    field_simp
    linarith only [hhi]

end Geometric

/-- `canonical` is given by `⟨Geometric.sequence,Geometric.estimates,Geometric.signal_limit⟩`. -/
def canonical : Sequence :=
  ⟨Geometric.sequence,Geometric.estimates,Geometric.signal_limit⟩

end QuantumLearning.ResetInventory

end

end Papers.quantum_learning_and_measurement
