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

public import Papers.quantum_learning_and_measurement.LearnBridgeTaperParseval
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The triangular weight counts pairs of times at a fixed lag
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}

/-- `time` is given by `Set.Ico (0:ℝ) 1`. -/
def time := Set.Ico (0:ℝ) 1
/-- `lags` is given by `Set.Ioc (-1:ℝ) 1`. -/
def lags := Set.Ioc (-1:ℝ) 1
/-- `triangular` is given by `1 - |u|`. -/
def triangular (u : ℝ) := 1 - |u|

theorem lag_width (hx : x ∈ lags) :
    volume.real (time ∩ Set.Ico x (x+1)) = triangular x := by
  obtain ⟨hl,hr⟩ := hx
  rw [time,Set.Ico_inter_Ico,Measure.real,Real.volume_Ico,triangular]
  rcases le_total x 0 with h | h
  · rw [max_eq_left h,min_eq_right (by linarith),abs_of_nonpos h,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [max_eq_right h,min_eq_left (by linarith),abs_of_nonneg h,
    ENNReal.toReal_ofReal (by linarith)]

/-- `shear` is given by `(Set.Ioc (t-1) t).indicator f x`. -/
def shear (f : ℝ → ℂ) (t x : ℝ) := (Set.Ioc (t-1) t).indicator f x

theorem shear_swap (f : ℝ → ℂ) (x t : ℝ) :
    shear f t x = (Set.Ico x (x+1)).indicator (fun _ => f x) t := by
  have he : x ∈ Set.Ioc (t-1) t ↔ t ∈ Set.Ico x (x+1) :=
    ⟨fun h => ⟨h.2,sub_lt_iff_lt_add.mp h.1⟩,fun h => ⟨sub_lt_iff_lt_add.mpr h.2,h.1⟩⟩
  simp only [shear,Set.indicator,he]

theorem shear_first (f : ℝ → ℂ) (ht : t ∈ time) :
    (∫ x in lags, shear f t x) = (∫ s in time, f (t-s)) := by
  have hs : Set.Ioc (t-1) t ⊆ lags := Set.Ioc_subset_Ioc
    (by linarith [show 0 ≤ t from ht.1]) ht.2.le
  unfold shear
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right hs,
    time,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left,sub_zero,intervalIntegral.integral_of_le (by linarith)]

theorem shear_second (f : ℝ → ℂ) (hx : x ∈ lags) :
    (∫ t in time, shear f t x) = triangular x • f x := by
  simp_rw [shear_swap]
  rw [setIntegral_indicator measurableSet_Ico,setIntegral_const,lag_width hx]

theorem lag_integral {f : ℝ → ℂ} (hf : IntegrableOn f lags) :
    (∫ t in time, ∫ s in time, f (t-s)) = ∫ x in lags, triangular x • f x := by
  have hi : Integrable (Function.uncurry (shear f))
      ((volume.restrict time).prod (volume.restrict lags)) := by
    let : IsFiniteMeasure (volume.restrict time) := by unfold time; infer_instance
    have hm : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Set.Ioc (z.1-1) z.1} :=
      (measurableSet_lt (measurable_fst.sub_const _) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    exact (Integrable.comp_snd hf _).indicator hm
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · exact setIntegral_congr_fun measurableSet_Ico fun t ht => (shear_first f ht).symm
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => shear_second f hx

theorem taper_lag (x : ℝ) : (∫ t in lags, triangular t • wave x t) = (taper x : ℂ) := by
  rw [← lag_integral ((wave_continuous x).continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self)]
  simp_rw [wave_lag,integral_const_mul,integral_conj,integral_mul_const]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
