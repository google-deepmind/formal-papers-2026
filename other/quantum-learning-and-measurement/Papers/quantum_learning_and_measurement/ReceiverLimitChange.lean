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

public import Papers.quantum_learning_and_measurement.ReceiverLimitInput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The perturbations lie inside the allowed disk and have known sign projections
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem along_change (h : t.small = true) (δ : ℝ) (z : Axis) :
    correction z (t.change δ) =
      allowance δ * (t.pm:ℝ) * (z.x*(orient t h).x+z.y*(orient t h).y) := by
  simp only [correction,Tick.change,orient,Point.orient]
  ring

theorem Tick.within (h : t.small = true) (hd : 0 ≤ δ) :
    Robust.within (allowance δ) (t.change δ) := by
  have he := allowance_nonneg hd
  have ha := (orient t h).valid
  have hv : (t.pm:ℝ)^2 = 1 := by unfold Tick.pm; split <;> norm_num
  apply Real.sqrt_le_iff.mpr
  refine ⟨he,?_⟩
  have heq : (t.change δ).1^2 + (t.change δ).2^2 =
      allowance δ^2 * (t.pm:ℝ)^2 * ((orient t h).x^2+(orient t h).y^2) := by
    simp only [Tick.change,orient,Point.orient]
    ring
  rw [heq,hv,mul_one]
  exact mul_le_of_le_one_right (sq_nonneg _) ha

theorem projected_power (h : t.small = true) (δ : ℝ) :
    correction (orient t h) (t.change δ) =
      allowance δ * (t.pow:ℝ) / axisScale^2 := by
  rw [along_change h]
  simp only [orient,Point.orient,Tick.pow,Int.cast_mul,Int.cast_natCast,Point.power_eq]
  ring

theorem legal_wave (hd : 0 ≤ δ) (h : ps.all Pulse.small = true) :
    permitted (allowance δ) (field δ ps) := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  have ht := List.all_eq_true.mp h p hp
  simp only [Pulse.small,Bool.and_eq_true] at ht
  exact ⟨Tick.within ht.1.1 hd,Tick.within ht.1.2 hd,Tick.within ht.2 hd,
    by norm_num [Pulse.actual],le_rfl⟩

theorem transmission_all (δ : ℝ) (ps : List Pulse) :
    transmission (field δ ps) = (991/1000:ℝ)^ps.length := by
  induction ps with
  | nil => simp [transmission,field]
  | cons p ps ih =>
    rw [List.length_cons,pow_succ',← ih]
    rfl

theorem ratio_all (δ : ℝ) (ps : List Pulse) :
    ratio (field δ ps) = limit^ps.length := by
  rw [ratio,transmission_all,show (field δ ps).length = ps.length by simp [field],
    visibility,← div_pow,limit]
  congr 1
  norm_num

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
