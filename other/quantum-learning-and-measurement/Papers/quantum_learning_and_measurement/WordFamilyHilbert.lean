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

public import Papers.quantum_learning_and_measurement.WordArmsDilution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The direct sum of amplitudes

Each word contributes a matrix, with dimensions allowed to vary across
words. Recording its entries in an ordinary Euclidean space exhibits
the squared norm as a sum of traces. Differentiation commutes with this
construction and with left multiplication by fixed matrices.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily

variable {Ω : Type} {m : Ω → Type}

/-- The direct sum of the Frobenius spaces of the words. -/
abbrev Space (m : Ω → Type) := EuclideanSpace ℂ (Σ w, m w × m w)

/-- `pack` is given by `WithLp.toLp 2 (fun b => A b.1 b.2.1 b.2.2)`. -/
def pack (A : ∀ w, Mat (m w)) : Space m :=
  WithLp.toLp 2 (fun b => A b.1 b.2.1 b.2.2)

variable [Fintype Ω] [∀ w, Fintype (m w)]

theorem pack_norm (A : ∀ w, Mat (m w)) :
    ‖pack A‖^2 = ∑ w, (A w * (A w)ᴴ).trace.re := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [pack, WithLp.ofLp_toLp, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_sum,
    Complex.ofReal_re]

theorem pack_weight {T B : ∀ w, Mat (m w)} (h : ∀ w, (B w)ᴴ * B w = T w)
    (A : ∀ w, Mat (m w)) :
    ‖pack (fun w => B w * A w)‖^2 = ∑ w, rp (T w) (A w * (A w)ᴴ) := by
  rw [pack_norm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
    h, rp, Matrix.mul_assoc]

omit [Fintype Ω] in
/-- A positive word total, including a zero total, admits a left factor. -/
theorem factors {T : ∀ w, Mat (m w)}
    (ht : ∀ w, (T w).PosSemidef) :
    ∃ B : ∀ w, Mat (m w), ∀ w, (B w)ᴴ * B w = T w := by
  classical
  refine ⟨fun w => CFC.sqrt (T w),fun w => ?_⟩
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (T w))).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ (ht w).nonneg

omit [Fintype Ω] in
theorem pack_deriv [Finite Ω] {A : ℂ → ∀ w, Mat (m w)} {A' : ∀ w, Mat (m w)} {z : ℂ}
    (h : ∀ w i j, HasDerivAt (fun x => A x w i j) (A' w i j) z)
    (B : ∀ w, Mat (m w)) :
    let _ := Fintype.ofFinite Ω
    HasDerivAt (fun x => pack fun w => B w * A x w) (pack fun w => B w * A' w) z := by
  let _ := Fintype.ofFinite Ω
  let E := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Σ w, m w × m w => ℂ)).symm
  have hh : HasDerivAt
      (fun x (b : Σ w, m w × m w) => (B b.1 * A x b.1) b.2.1 b.2.2)
      (fun b => (B b.1 * A' b.1) b.2.1 b.2.2) z := by
    apply hasDerivAt_pi.mpr
    rintro ⟨w,i,j⟩
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (h w k j).const_mul (B w i k)
  exact E.hasFDerivAt.comp_hasDerivAt z hh

end QuantumLearning.WordFamily

end

end Papers.quantum_learning_and_measurement
