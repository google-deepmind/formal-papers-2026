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

public import Papers.quantum_learning_and_measurement.DustFieldSample

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# First-order displacement from the interpolated samples
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate

open MeasureTheory

/-- `interpolate` is given by `((1:ℝ)/10^70) • wave ps (t/tick)`. -/
def interpolate (ps : List Panel) (t : ℝ) :=
  ((1:ℝ)/10^70) • wave ps (t/tick)

/-- `travel` is given by `(1.5/10^6:ℝ) * ‖shear (interpolate ps) finish‖`. -/
def travel (ps : List Panel) := (1.5/10^6:ℝ) * ‖shear (interpolate ps) finish‖

lemma interpolated_shear {ps : List Panel} (hj : Joined ps) (hn : ps.length = 200) :
    shear (interpolate ps) finish =
      (tick^2/(12*10^70)) • pair (weighted ps) := by
  unfold interpolate
  rw [seconds_integral]
  have he : (∫ t in (0:ℝ)..200, (200-t) • wave ps t) = moment ps := by
    rw [moment,hn,Nat.cast_ofNat]
  rw [he,exact_moment hj,smul_smul]
  congr 1
  ring

lemma travel_square {ps : List Panel} (hj : Joined ps) (hn : ps.length = 200)
    {p : Point} (hp : weighted ps = p) :
    travel ps ^ 2 = ((1.5/10^6:ℝ) * (tick^2/(12*10^70)))^2 *
      ((p.x:ℝ)^2 + (p.y:ℝ)^2) := by
  rw [travel,interpolated_shear hj hn,hp,norm_smul,Real.norm_eq_abs,mul_pow,
    mul_pow,sq_abs,pair_squared,mul_pow,mul_assoc]

theorem travel_bounds {ps : List Panel} (hj : Joined ps) (hn : ps.length = 200)
    {p : Point} (hp : weighted ps = p) (l u : ℝ) (hu : 0 < u)
    (hl : l ^ 2 < ((1.5 / 10 ^ 6 : ℝ) * (tick ^ 2 / (12 * 10 ^ 70))) ^ 2 * ((p.x : ℝ) ^ 2 +
        (p.y : ℝ) ^ 2))
    (hh : ((1.5 / 10 ^ 6 : ℝ) * (tick ^ 2 / (12 * 10 ^ 70))) ^ 2 * ((p.x : ℝ) ^ 2 +
        (p.y : ℝ) ^ 2) < u
        ^ 2) :
    l < travel ps ∧ travel ps < u := by
  rw [← travel_square hj hn hp] at hl hh
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (by unfold travel; positivity) hl,
    lt_of_pow_lt_pow_left₀ 2 hu.le hh⟩

end QuantumLearning.Receiver.Grain.Field.Samples


end

end Papers.quantum_learning_and_measurement
