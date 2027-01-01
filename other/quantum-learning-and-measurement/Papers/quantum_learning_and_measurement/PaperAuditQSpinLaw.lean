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

public import Papers.quantum_learning_and_measurement.PaperAuditQSpinTester
public import Papers.quantum_learning_and_measurement.PaperAuditQSpinMoments

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Probabilities and derivatives for a real superposition in the Y basis -/

open Matrix Phase QuantumLearning.GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumLearning.PaperAuditQ.Spin

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `base` is given by `fun _ => channel v`. -/
def base (ι : Type) (v : ℝ) : ι → Mat Wire := fun _ => channel v
/-- `slope` is given by `fun _ => phaseDerivative v`. -/
def slope (ι : Type) (v : ℝ) : ι → Mat Wire := fun _ => phaseDerivative v

theorem nominal_entry (v : ℝ) (x z : Finset ι) (y : ι → Bool) :
    (crossTerm x z y * Stream.tensor (base ι v)).trace =
      if x = z then (weight (law v (bit x)) y : ℂ) else 0 := by
  rw [crossTerm,Stream.tensor_pair]
  by_cases h : x = z
  · subst z
    simp [base,nominal_pair,weight,law]
  · obtain ⟨j,hj⟩ := not_forall.mp (mt bit_ext h)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      ((nominal_pair v (bit x j) (bit z j) (y j)).trans (ite_eq_right hj))

theorem slot_entry (v : ℝ) (x z : Finset ι) (y : ι → Bool) (i : ι) :
    (crossTerm x z y * Stream.slot (base ι v) i (slope ι v i)).trace =
      if z = flipAt x i then (weight (perturb v (bit x) i) y : ℂ) else 0 := by
  rw [crossTerm,Stream.slot,Stream.tensor_pair]
  by_cases he : z = flipAt x i
  · subst z
    rw [ite_eq_left rfl,weight,Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst j
      simp [slope,bit_flip,derivative_pair,perturb]
    · rw [Function.update_of_ne hj]
      simp [base,bit_flip,hj,nominal_pair,perturb]
  · obtain ⟨j,hj⟩ := not_forall.mp (mt bit_ext he)
    rw [ite_eq_right he]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [bit_flip] at hj
    by_cases hji : j = i
    · subst j
      have h : bit x i = bit z i := by
        cases hx : bit x i <;> cases hz : bit z i <;> simp_all
      rw [Function.update_self,slope,derivative_pair,ite_eq_left h]
    · rw [ite_eq_right hji] at hj
      rw [Function.update_of_ne hji,base,nominal_pair,ite_eq_right (Ne.symm hj)]

theorem expand_rp (a : Finset ι → ℝ) (y : ι → Bool) (M : Mat (ι → Wire)) :
    rp (effect a y) M = ∑ x, ∑ z, (a x * a z) * rp (crossTerm x z y) M := by
  rw [expand]
  simp only [rp,Matrix.sum_mul,trace_sum,Complex.re_sum,Matrix.smul_mul,
    trace_smul,Complex.smul_re,smul_eq_mul]

theorem nominal_law (v : ℝ) (a : Finset ι → ℝ) (y : ι → Bool) :
    rp (effect a y) (Stream.tensor (base ι v)) =
      ∑ x, (a x)^2 * weight (law v (bit x)) y := by
  rw [expand_rp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp [rp,nominal_entry,sq]
  · intro z _ h
    rw [rp,nominal_entry,ite_eq_right (Ne.symm h),Complex.zero_re,mul_zero]
  · simp

theorem derivative_law (v : ℝ) (a : Finset ι → ℝ) (y : ι → Bool) :
    rp (effect a y) (Stream.tangent (base ι v) (slope ι v)) =
      ∑ i, ∑ x, (a x * a (flipAt x i)) * weight (perturb v (bit x) i) y := by
  rw [Stream.tangent,Phase.Metrology.rp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expand_rp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (flipAt x i)]
  · simp [rp,slot_entry]
  · intro z _ h
    rw [rp,slot_entry,ite_eq_right h,Complex.zero_re,mul_zero]
  · simp

/-- `longitudinal` is given by `∑ x, (a x)^2 * (reading (bit x))^2`. -/
def longitudinal (a : Finset ι → ℝ) : ℝ :=
  ∑ x, (a x)^2 * (reading (bit x))^2

/-- `transverse` is given by `∑ i, ∑ x, a x * a (flipAt x i)`. -/
def transverse (a : Finset ι → ℝ) : ℝ :=
  ∑ i, ∑ x, a x * a (flipAt x i)

theorem measured_second (v : ℝ) {a : Finset ι → ℝ} (ha : ∑ x, (a x) ^ 2 = 1) :
    ∑ y, (reading y)^2 * rp (effect a y) (Stream.tensor (base ι v)) =
      v^2 * longitudinal a + Fintype.card ι * (1-v^2) := by
  simp only [nominal_law,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, (a x)^2 * (v^2 * (reading (bit x))^2 + Fintype.card ι * (1-v^2)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← output_second,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ha,one_mul,longitudinal]
      rw [Finset.mul_sum]
      exact congrArg (fun t => t + Fintype.card ι * (1-v^2))
        (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem measured_slope (v : ℝ) (a : Finset ι → ℝ) :
    ∑ y, reading y * rp (effect a y) (Stream.tangent (base ι v) (slope ι v)) =
      v * transverse a := by
  simp only [derivative_law,transverse,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [mul_comm v,← perturb_mean v (bit x) i,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _


theorem positive_law {v : ℝ} (hv : Valid v) {a : Finset ι → ℝ}
    (ha : ∑ x, (a x) ^ 2 = 1) (y : ι → Bool) :
    0 < rp (effect a y) (Stream.tensor (base ι v)) := by
  have h : ∃ x, (a x)^2 ≠ 0 := by
    by_contra! he
    simp [he] at ha
  obtain ⟨x,hx⟩ := h
  have hk (x : Finset ι) : 0 < weight (law v (bit x)) y := by
    apply Finset.prod_pos
    intro i _
    unfold law kernel sign
    split_ifs <;> linarith only [hv.1,hv.2]
  rw [nominal_law]
  exact Finset.sum_pos' (fun z _ => mul_nonneg (sq_nonneg _) (hk z).le)
    ⟨x,Finset.mem_univ _,mul_pos ((sq_nonneg _).lt_of_ne (Ne.symm hx)) (hk x)⟩

theorem information_inequality {Ω : Type} [Fintype Ω]
    (p d f : Ω → ℝ) (hp : ∀ i, 0 < p i) :
    (∑ i, f i * d i)^2 ≤ (∑ i, (f i)^2 * p i) * ∑ i, (d i)^2 / p i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => f i * √(p i)) (fun i => d i / √(p i))
  have he (i : Ω) : f i * √(p i) * (d i / √(p i)) = f i * d i := by
    have hs := Real.sqrt_pos.mpr (hp i)
    field_simp
  simpa only [he,mul_pow,div_pow,Real.sq_sqrt (hp _).le] using h

/-- An experiment in the unrestricted comparison, with its information
bounded from below by the squared slope divided by the second moment. -/
theorem joint_lower {v : ℝ} (hv : Valid v) {a : Finset ι → ℝ}
    (ha : ∑ x, (a x) ^ 2 = 1) :
    (v * transverse a)^2 ≤
      (v^2 * longitudinal a + Fintype.card ι * (1-v^2)) *
        unrestricted (fun _ : ι => v) (fun _ => 1) := by
  have hB : BddAbove (Stream.jointValues (phaseSpaces ι) (base ι v) (slope ι v)) := by
    refine ⟨relaxedValue (fun _ : ι => 1) (fun _ => noise v),?_⟩
    rintro _ ⟨m,G,hG,hN,rfl⟩
    have h := fisher_relaxed (D := fun _ => phaseDerivative v) hG hN
      (fun _ => channel_proc hv) (fun _ => phase_gauges hv)
      (d := fun _ => 1) (fun _ => zero_le_one) (fun _ => noise_pos hv)
    simp only [one_smul] at h
    exact h
  have hf := le_csSup hB (Stream.fisher_mem (effect_pos a) (normalized ha) (base ι v) (slope ι v))
  have he : velocities (fun _ : ι => v) (fun _ => 1) = slope ι v := by
    funext i
    rw [velocities,one_smul,slope]
  rw [unrestricted,he,← measured_second v ha,← measured_slope]
  have hp := positive_law hv ha
  refine (information_inequality _ _ _ hp).trans ?_
  exact mul_le_mul_of_nonneg_left hf
    (Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hp y).le)


end QuantumLearning.PaperAuditQ.Spin
end

end Papers.quantum_learning_and_measurement
