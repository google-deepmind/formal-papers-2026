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

public import Papers.quantum_learning_and_measurement.WordArmsColumns
public import Papers.quantum_learning_and_measurement.WordArmsScalar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The nominal overlap and derivative in the aligned basis

Replace the transport eigenvalue on each zero-mass column by the
canonical positive ratio. Both nominal columns there are zero, so this
change does not alter a matrix product. The reverse proportionality can
then be used on every column in the differentiated trace.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordArms
open WordContour

variable {n k : Type} [Fintype n] {H D A B : Mat n} {V W : Matrix n k ℂ} {l : ℝ}

/-- `arm` is given by `(1/2 : ℝ) • (H + l • D)`. -/
def arm (H D : Mat n) (l : ℝ) := (1/2 : ℝ) • (H + l • D)

theorem mass_arm (hp : (H + D).PosSemidef) (hm : (H - D).PosSemidef)
    (V : Matrix n k ℂ) (l : ℝ) (i : k) :
    mass V (arm H D l) i = mass V H i * (1+l*mean V H D i)/2 := by
  have he := (mean_properties hp hm V i).2
  unfold mass at he ⊢
  simp only [arm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_apply, Matrix.add_apply, Complex.smul_re, smul_eq_mul, Complex.add_re, he]
  ring

theorem phase_arm (hh : (Wᴴ * H * V).IsHermitian) (D : Mat n) (l : ℝ) (i : k) :
    phase V W (arm H D l) i = l*phase V W D i/2 := by
  have he := phase_zero hh i
  unfold phase at he ⊢
  simp only [arm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_apply, Matrix.add_apply, Complex.smul_im, smul_eq_mul, Complex.add_im, he]
  ring

private theorem gram (A B : Mat n) (V W : Matrix n k ℂ) :
    (A*W)ᴴ*(B*V) = Wᴴ*(Aᴴ*B)*V := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem gram_column (A : Mat n) (V : Matrix n k ℂ) (i : k) :
    ((A*V)ᴴ*(A*V)) i i = (mass V (Aᴴ*A) i : ℂ) := by
  have he := (posSemidef_conjTranspose_mul_self (A*V)).isHermitian.coe_re_apply_self i
  rw [RCLike.re_to_complex, gram] at he
  rw [gram]
  exact he.symm

variable [Fintype k] [DecidableEq k] {t : k → ℝ}

/-- `scale` is given by `diagonal (fun i => (t i : ℂ))`. -/
def scale (t : k → ℝ) : Mat k := diagonal (fun i => (t i : ℂ))

omit [Fintype k] in
theorem scale_adj (t : k → ℝ) : (scale t).IsHermitian :=
  isHermitian_diagonal_iff.mpr (fun _ => by simp [IsSelfAdjoint])

omit [Fintype n] in
theorem reverse_scale {X Y : Matrix n k ℂ} (ht : ∀ i, 0 < t i) (h : Y = X * scale t) :
    X = Y*scale (fun i => (t i)⁻¹) := by
  rw [h, Matrix.mul_assoc, scale, scale, diagonal_mul_diagonal]
  have he : (fun i => (t i : ℂ) * (t i : ℂ)⁻¹) = fun _ => 1 := by
    funext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ht i).ne')
  simp only [Complex.ofReal_inv, he, diagonal_one, Matrix.mul_one]

theorem mass_scale (h : B * V = A * V * scale t) (i : k) :
    mass V (Bᴴ*B) i = (t i)^2 * mass V (Aᴴ*A) i := by
  have he := gram_column B V i
  rw [h, conjTranspose_mul, (scale_adj _).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (A*V)ᴴ, scale, diagonal_mul, mul_diagonal, gram_column] at he
  apply Complex.ofReal_injective
  rw [← he, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- Make all ratios strictly positive, including those on unused columns. -/
theorem exact_scale (hp : (H + D).PosSemidef) (hm : (H - D).PosSemidef)
    (hl : 0 < l) (hl' : l < 1) (ha : Aᴴ * A = arm H D l) (hb : Bᴴ * B = arm H D (-l))
    (ht : ∀ i, 0 ≤ t i) (h : B * V = A * V * scale t) :
    B*V = A*V*scale (fun i => gain l (mean V H D i)) := by
  rw [h]
  ext j i
  rw [scale, scale, mul_diagonal, mul_diagonal]
  by_cases hz : mass V H i = 0
  · have he : ((A*V)ᴴ*(A*V)) i i = 0 := by
      rw [gram_column, ha, mass_arm hp hm, hz, zero_mul, zero_div, Complex.ofReal_zero]
    have hc : (A*V).col i = 0 := dotProduct_star_self_eq_zero.mp he
    have hz' : (A*V) j i = 0 := congrFun hc j
    rw [hz', zero_mul, zero_mul]
  have he := mass_scale h i
  rw [ha, hb, mass_arm hp hm, mass_arm hp hm] at he
  have hx := (mean_properties hp hm V i).1
  have he' : (t i)^2 * (1+l*mean V H D i) = 1-l*mean V H D i := by
    apply mul_left_cancel₀ hz
    linarith only [he]
  have heq : (t i)^2 = gain l (mean V H D i)^2 :=
    mul_right_cancel₀ (plus_pos hl hl' hx).ne' (he'.trans (gain_sq hl hl' hx).symm)
  rw [(sq_eq_sq₀ (ht i) (gain_pos hl hl' hx).le).mp heq]

theorem nominal_trace (hp : (H + D).PosSemidef) (hm : (H - D).PosSemidef)
    (hl : 0 < l) (hl' : l < 1) (ha : Aᴴ * A = arm H D l)
    (h : B * V = A * V * scale (fun i => gain l (mean V H D i))) :
    (V*Vᴴ*(Aᴴ*B)).trace =
      (((∑ i, mass V H i * overlap l (mean V H D i)) / 2 : ℝ) : ℂ) := by
  rw [← history_pairing, h, ← Matrix.mul_assoc, trace, Finset.sum_div, Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [diag_apply, scale, mul_diagonal, gram_column, ha, mass_arm hp hm, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have h0 := plus_pos hl hl' (mean_properties hp hm V i).1
  rw [gain]
  field_simp

theorem mixed_phase (h : B * V = A * V * scale t) (W : Matrix n k ℂ) (i : k) :
    (((A*W)ᴴ*(B*V)) i i).im = phase V W (Aᴴ*A) i * t i := by
  rw [h, ← Matrix.mul_assoc, scale, mul_diagonal, gram, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add, phase]

theorem derivative_trace (hp : (H + D).PosSemidef) (hm : (H - D).PosSemidef)
    (hl : 0 < l) (hl' : l < 1) (ha : Aᴴ * A = arm H D l) (hb : Bᴴ * B = arm H D (-l))
    (hh : (Wᴴ * H * V).IsHermitian)
    (h : B * V = A * V * scale (fun i => gain l (mean V H D i))) :
    ((W*Vᴴ+V*Wᴴ)*(Aᴴ*B)).trace.im =
      ∑ i, l / overlap l (mean V H D i) * phase V W D i := by
  have hr := reverse_scale (fun i => gain_pos hl hl' (mean_properties hp hm V i).1) h
  rw [tangent_im, trace, trace, Complex.im_sum, Complex.im_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [diag_apply, diag_apply, mixed_phase h, mixed_phase hr, ha, hb,
    phase_arm hh, phase_arm hh]
  have he := gain_sum hl hl' (mean_properties hp hm V i).1
  linear_combination l * phase V W D i / 2 * he

end QuantumLearning.WordArms

end

end Papers.quantum_learning_and_measurement
