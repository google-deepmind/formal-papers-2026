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

public import Papers.quantum_learning_and_measurement.DustCubic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Impulse across a shared endpoint of consecutive panels
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


/-- `carried` is given by `pair z + (6:ℝ) • impulse (wave ps) t`. -/
def carried (ps : List Panel) (z : Point) (t : ℝ) :=
    pair z + (6:ℝ) • impulse (wave ps) t

theorem carried_cont {ps : List Panel} (h : Joined ps) (z : Point) :
    Continuous (carried ps z) :=
  by
    have hc := impulse_cont (continuous_wave h)
    unfold carried
    fun_prop

theorem initial_panel (p : Panel) (ps : List Panel) (z : Point)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    carried (p::ps) z t = accumulated z p t := by
  have he : (∫ s in (0:ℝ)..t, (6:ℝ) • wave (p::ps) s) =
      ∫ s in (0:ℝ)..t, (6:ℝ) • arc p s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    simp only [wave,ite_eq_left (hs.2.trans ht.2)]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := accumulated z p) (f' := fun s => (6:ℝ) • arc p s)
    (a := 0) (b := t) (fun s _ => accumulated_rate z p s)
    ((show Continuous (fun s => (6:ℝ) • arc p s) by
      have hc := arc_continuous p
      fun_prop).intervalIntegrable _ _)
  rw [carried,impulse,← intervalIntegral.integral_smul,he,hi,start,add_sub_cancel]

theorem impulse_next {p : Panel} {ps : List Panel} (h : Joined (p::ps))
    (hn : ps ≠ []) {t : ℝ} (ht : 0 ≤ t) :
    impulse (wave (p::ps)) (1+t) =
    impulse (wave (p::ps)) 1 + impulse (wave ps) t := by
  have hc := continuous_wave h
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 (1+t))
  unfold impulse
  rw [← hs]
  congr 1
  have hu := intervalIntegral.integral_comp_add_left (a := 0) (b := t) (wave (p::ps)) 1
  rw [add_zero] at hu
  rw [← hu]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  exact fun _ hs => wave_tail h hn hs.1

theorem carry {p : Panel} {ps : List Panel} (z : Point) (h : Joined (p::ps))
    (hn : ps ≠ []) {t : ℝ} (ht : 0 ≤ t) :
    carried (p::ps) z (1+t) = carried ps (advancePoint z p) t := by
  have hh := initial_panel p ps z (right_mem_Icc.mpr zero_le_one)
  rw [end_point] at hh
  rw [carried,impulse_next h hn ht,smul_add,← add_assoc,← carried,hh,carried]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
