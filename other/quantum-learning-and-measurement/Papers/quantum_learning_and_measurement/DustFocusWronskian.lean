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

public import Papers.quantum_learning_and_measurement.DustFocusLog

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Symmetry of the logarithmic velocity before the first caustic
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator

/-- A classical path with positive determinant on the entire observation interval. -/
structure Path (T : ℝ) (S : Mat) (K : ℝ → Mat) where
  /-- `Path.J` has type `ℝ → Mat`. -/
  J : ℝ → Mat
  /-- `Path.V` has type `ℝ → Mat`. -/
  V : ℝ → Mat
  /-- `Path.init` has type `J 0 = 1`. -/
  init : J 0 = 1
  /-- `Path.speed` has type `V 0 = S`. -/
  speed : V 0 = S
  /-- `Path.parity` has type `Sᵀ = S`. -/
  parity : Sᵀ = S
  /-- `Path.tidal` has type `∀ t ∈ Icc 0 T, (K t)ᵀ = K t`. -/
  tidal : ∀ t ∈ Icc 0 T, (K t)ᵀ = K t
  /-- `Path.smooth` has type `ContinuousOn K (Icc 0 T)`. -/
  smooth : ContinuousOn K (Icc 0 T)
  /-- `Path.regular` has type `∀ t ∈ Icc 0 T, 0 < (J t).det`. -/
  regular : ∀ t ∈ Icc 0 T, 0 < (J t).det
  /-- `Path.velocity` has type `∀ t ∈ Icc 0 T, HasDerivAt J (V t) t`. -/
  velocity : ∀ t ∈ Icc 0 T, HasDerivAt J (V t) t
  /-- `Path.acceleration` has type `∀ t ∈ Icc 0 T, HasDerivAt V (K t * J t) t`. -/
  acceleration : ∀ t ∈ Icc 0 T, HasDerivAt V (K t * J t) t

variable {T t : ℝ} {S : Mat} {K : ℝ → Mat} (p : Path T S K)

/-- `wronskian` is given by `(p.J s)ᵀ*p.V s - (p.V s)ᵀ*p.J s`. -/
def wronskian (s : ℝ) := (p.J s)ᵀ*p.V s - (p.V s)ᵀ*p.J s
/-- `C` is given by `rate p.J p.V s`. -/
def C (s : ℝ) := rate p.J p.V s

theorem constant_w (h : t ∈ Icc 0 T) : HasDerivAt (wronskian p) 0 t := by
  have hd := p.velocity t h
  have hv := p.acceleration t h
  have a := h
  have b := ((trp_rate hd).fun_mul hv).sub ((trp_rate hv).fun_mul hd)
  simpa only [transpose_mul,p.tidal t a,mul_assoc,add_comm,sub_self] using! b

theorem vanishes (h : t ∈ Icc 0 T) : (p.J t)ᵀ*p.V t = (p.V t)ᵀ*p.J t := by
  have hd (x : ℝ) (hx : x ∈ uIcc 0 t) : HasDerivAt (wronskian p) ((fun _ => (0:Mat)) x) x := by
    rw [uIcc_of_le h.1] at hx
    exact constant_w p (Icc_subset_Icc_right h.2 hx)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  have h₀ : wronskian p 0 = 0 := by simp [wronskian,p.init,p.speed,p.parity]
  rw [h₀,sub_zero] at he
  simp only [intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he.symm

theorem symmetric (h : t ∈ Icc 0 T) : (C p t)ᵀ = C p t := by
  have h₁ := congrArg Matrix.transpose (cancelR (p.regular t h))
  rw [transpose_mul,transpose_one] at h₁
  have hz := congrArg (fun A : Mat => (p.J t)⁻¹ᵀ*A*(p.J t)⁻¹) (vanishes p h)
  rw [← mul_assoc (p.J t)⁻¹ᵀ (p.J t)ᵀ,h₁,one_mul,← mul_assoc _ (p.V t)ᵀ,mul_assoc _ (p.J t) (p.J
      t)⁻¹,
    cancelR (p.regular t h),mul_one] at hz
  unfold C rate
  rw [transpose_mul]
  exact hz.symm

end QuantumLearning.Receiver.Grain.Focus


end

end Papers.quantum_learning_and_measurement
