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

public import Papers.quantum_learning_and_measurement.DustMoment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equivalence of the acceleration and integral equations for free motion
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

/-- `impulse` is given by `∫ s in (0:ℝ)..t, F s`. -/
def impulse (F : ℝ → ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t, F s

theorem impulse_deriv {F : ℝ → ℂ} (h : Continuous F) (t : ℝ) :
    HasDerivAt (impulse F) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem shear_decompose {F : ℝ → ℂ} (h : Continuous F) (t : ℝ) :
    shear F t = t • impulse F t - impulse (fun s => s • F s) t := by
  have hc : Continuous (fun s => s • F s) := continuous_id.smul h
  have hk : Continuous (fun s => t • F s) := by fun_prop
  simp only [shear,sub_smul,impulse]
  rw [intervalIntegral.integral_sub (hk.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_smul]

theorem shear_deriv {F : ℝ → ℂ} (h : Continuous F) (t : ℝ) :
    HasDerivAt (shear F) (impulse F t) t := by
  have h1 := (hasDerivAt_id' t).smul (impulse_deriv h t)
  have h2 := impulse_deriv (F := fun s => s • F s) (continuous_id.smul h) t
  have hv := h1.sub h2
  simp only [one_smul,add_sub_cancel_left] at hv
  rw [funext (shear_decompose h)]
  exact hv

/-- `forcing` is given by `pull (E t) (x t)`. -/
def forcing (E x : ℝ → ℂ) (t : ℝ) := pull (E t) (x t)
/-- `evolve` is given by `shear (forcing E x)`. -/
def evolve (E x : ℝ → ℂ) := shear (forcing E x)

theorem forcing_continuous {E x : ℝ → ℂ} (he : Continuous E) (hx : Continuous x) :
    Continuous (forcing E x) := by unfold forcing pull; fun_prop

theorem evolve_deriv {E x : ℝ → ℂ} (he : Continuous E) (hx : Continuous x) (t : ℝ) :
    HasDerivAt (evolve E x) (impulse (forcing E x) t) t :=
  shear_deriv (forcing_continuous he hx) _

theorem integrated_motion {E x v : ℝ → ℂ} {T t : ℝ}
    (h : Trajectory vacuum E T x v) (he : Continuous E) (ht : t ∈ Icc 0 T) :
    x t - (x 0 + t • v 0) = evolve E x t := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hh : ContinuousOn x (Icc 0 t) :=
    fun s hs => (h.position s (hsub hs)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s => (t-s) • forcing E x s) (Icc 0 t) := by
    unfold forcing pull
    fun_prop
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u => x u + (t-u) • v u)
      ((t-s) • forcing E x s) s := by
    rw [uIcc_of_le ht.1]
    intro s hs
    have ha := h.acceleration s (hsub hs)
    simp only [vacuum,zero_add] at ha
    have hu := (h.position s (hsub hs)).add (((hasDerivAt_id' s).const_sub t).smul ha)
    simp only [neg_smul,one_smul,← add_assoc] at hu
    change HasDerivAt _ ((t-s) • pull (E s) (x s)) s
    convert hu using 1
    abel
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc ht.1)
  simp only [sub_self,zero_smul,add_zero,sub_zero] at hr
  exact hr.symm

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
