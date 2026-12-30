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

public import Papers.quantum_learning_and_measurement.DustFocusWronskian

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Velocity gradient, inverse metric and logarithmic area
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)


/-- Select the extended metric attached to the matrix operator norm. -/
scoped instance en : ENormedAddMonoid Mat :=
  (fun (E : Type) [NormedAddCommGroup E] => (inferInstance : ENormedAddMonoid E)) Mat

/-- The matrix topology admits a pseudometric. -/
scoped instance tm : TopologicalSpace.PseudoMetrizableSpace Mat :=
  (fun (E : Type) [NormedAddCommGroup E] =>
    (inferInstance : TopologicalSpace.PseudoMetrizableSpace E)) Mat

/-- The extended norm is continuous in the matrix topology. -/
scoped instance ce : ContinuousENorm Mat :=
  (fun (E : Type) [NormedAddCommGroup E] => (inferInstance : ContinuousENorm E)) Mat

/-- `axes` is given by `(p.J s)⁻¹ * ((p.J s)⁻¹)ᵀ`. -/
def axes (s : ℝ) := (p.J s)⁻¹ * ((p.J s)⁻¹)ᵀ
/-- `future` is given by `∫ u in s..T, axes p u`. -/
def future (s : ℝ) := ∫ u in s..T, axes p u
/-- `H` is given by `p.J s * future p s * (p.J s)ᵀ`. -/
def H (s : ℝ) := p.J s * future p s * (p.J s)ᵀ
/-- `areaLog` is given by `Real.log (p.J s).det`. -/
def areaLog (s : ℝ) := Real.log (p.J s).det

theorem apply_C (h : t ∈ Icc 0 T) : C p t * p.J t = p.V t := by
  unfold C rate
  rw [mul_assoc,cancelL (p.regular t h),mul_one]

theorem initial_C : C p 0 = S := by simp [C,rate,p.speed,p.init]

theorem riccati (h : t ∈ Icc 0 T) : HasDerivAt (C p) (K t-C p t*C p t) t :=
  flow_rate (p.velocity t h) (p.acceleration t h) (p.regular t h)

theorem J_cont : ContinuousOn p.J (Icc 0 T) :=
  continuousOn_of_forall_continuousAt fun _ h => (p.velocity _ h).continuousAt

theorem C_cont : ContinuousOn (C p) (Icc 0 T) :=
  continuousOn_of_forall_continuousAt fun _ h => (riccati p h).continuousAt

theorem log_deriv (h : t ∈ Icc 0 T) : HasDerivAt (areaLog p) (trace (C p t)) t :=
  log_rate (p.velocity t h) (p.regular t h)

theorem log_cont : ContinuousOn (areaLog p) (Icc 0 T) :=
  continuousOn_of_forall_continuousAt fun _ h => (log_deriv p h).continuousAt

theorem axes_cont : ContinuousOn (axes p) (Icc 0 T) := by
  apply continuousOn_of_forall_continuousAt
  intro u hu
  have h := inverse_rate (p.velocity u hu) (p.regular u hu)
  exact (h.fun_mul (trp_rate h)).continuousAt

theorem axes_integral (h : t ∈ Icc 0 T) : IntervalIntegrable (axes p) volume t T :=
  ContinuousOn.intervalIntegrable_of_Icc h.2 ((axes_cont p).mono (Icc_subset_Icc_left h.1))

theorem future_cont (ht : 0 ≤ T) : ContinuousOn (future p) (Icc 0 T) := by
  have ha := axes_integral p (left_mem_Icc.mpr ht)
  have hf := intervalIntegral.continuousOn_primitive_interval' ha right_mem_uIcc
  rw [uIcc_of_le ht] at hf
  unfold future
  simp_rw [intervalIntegral.integral_symm T _]
  exact hf.neg

theorem future_rate (h : t ∈ Ioo 0 T) :
    HasDerivAt (future p) (-axes p t) t := by
  have hc := axes_cont p
  exact intervalIntegral.integral_hasDerivAt_left (axes_integral p (Ioo_subset_Icc_self h))
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t h)
    (hc.continuousAt (Icc_mem_nhds h.1 h.2))

end QuantumLearning.Receiver.Grain.Focus


end

end Papers.quantum_learning_and_measurement
