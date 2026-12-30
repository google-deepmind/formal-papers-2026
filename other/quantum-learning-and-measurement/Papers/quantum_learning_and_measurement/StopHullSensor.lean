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

public import Papers.quantum_learning_and_measurement.StopHullGenerator

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Differentiating a unitary slot

The centered generator and the scaled Choi tangent are computed from
the derivative of an actual unitary matrix curve. The spectral bounds
use the least and greatest eigenvalues, including repeated eigenvalues.
-/

open Matrix Phase Phase.UnitaryMemory Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.StopHull.Unitary

variable {d : Type} [Fintype d] [DecidableEq d] {V W G : Mat d}
  {f : ℝ → Mat d} {t : ℝ}

private theorem conjugate_deriv {g : ℝ → ℂ} {z : ℂ} (h : HasDerivAt g z t) :
    HasDerivAt (fun x => conj (g x)) (conj z) t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

omit [DecidableEq d] [Fintype d] in
theorem adjoint_deriv [Finite d] (h : HasDerivAt f W t) :
    HasDerivAt (fun x => (f x)ᴴ) Wᴴ t := by
  classical
  let _ := Fintype.ofFinite d
  have hh : HasDerivAt (fun x i j => conj (f x j i)) (fun i j => conj (W j i)) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      conjugate_deriv (Metrology.derivative_entry h j i)
  exact hh

theorem generator_hermitian (hu : ∀ x, (f x)ᴴ * f x = 1) (hd : HasDerivAt f W t) :
    (generator (f t) W).IsHermitian := by
  have hp := (adjoint_deriv hd).fun_mul hd
  have he : (fun x => (f x)ᴴ * f x) = fun _ => 1 := funext hu
  rw [he] at hp
  have hz := hp.unique (hasDerivAt_const t _)
  have hw : Wᴴ * f t = -((f t)ᴴ * W) := eq_neg_of_add_eq_zero_left hz
  rw [Matrix.IsHermitian,generator,conjTranspose_smul,conjTranspose_mul,
    conjTranspose_conjTranspose,Complex.star_def,Complex.conj_I,hw,neg_smul,smul_neg,neg_neg]

theorem matrix_deriv (h : HasDerivAt f W t) :
    HasDerivAt (fun x => matrix (f x)) (tangent (f t) W) t := by
  have hh (i j : d × d) : HasDerivAt (fun x => matrix (f x) i j) (tangent (f t) W i j) t := by
    have h₁ := Metrology.derivative_entry h i.1 i.2
    have h₂ := conjugate_deriv (Metrology.derivative_entry h j.1 j.2)
    simpa [matrix,tangent,columns_mul,choiOp,choiKet,vecMulVec,mul_add] using
      (h₁.fun_mul h₂).const_mul (Fintype.card d : ℂ)
  have hv : HasDerivAt (fun x i j => matrix (f x) i j) (fun i j => tangent (f t) W i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hh i)
  exact hv

omit [DecidableEq d] in
theorem matrix_analytic (h : ∀ i j, AnalyticAt ℝ (fun x => f x i j) t) (i j : d × d) :
    AnalyticAt ℝ (fun x => matrix (f x) i j) t := by
  have hc : AnalyticAt ℝ (fun x => conj (f x j.1 j.2)) t :=
    (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (h j.1 j.2)
  exact (analyticAt_const (v := (Fintype.card d : ℂ))).fun_mul ((h i.1 i.2).fun_mul hc)

variable [Nonempty d]

/-- `low` is given by `univ.inf' univ_nonempty h.eigenvalues`. -/
def low (h : G.IsHermitian) : ℝ := univ.inf' univ_nonempty h.eigenvalues
/-- `high` is given by `univ.sup' univ_nonempty h.eigenvalues`. -/
def high (h : G.IsHermitian) : ℝ := univ.sup' univ_nonempty h.eigenvalues
/-- `spread` is given by `high h - low h`. -/
def spread (h : G.IsHermitian) := high h - low h

theorem low_le_high (h : G.IsHermitian) : low h ≤ high h := by
  obtain ⟨i⟩ := ‹Nonempty d›
  exact (Finset.inf'_le h.eigenvalues (mem_univ i)).trans
    (Finset.le_sup' h.eigenvalues (mem_univ i))

theorem spectral_bounds (h : G.IsHermitian) :
    low h • (1 : Mat d) ≤ G ∧ G ≤ high h • (1 : Mat d) := by
  have hs := Matrix.isHermitian_iff_isSelfAdjoint.mp h
  rw [← Algebra.algebraMap_eq_smul_one,← Algebra.algebraMap_eq_smul_one,
    algebraMap_le_iff_le_spectrum hs, le_algebraMap_iff_spectrum_le hs,
    h.spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro _ ⟨i,rfl⟩
    exact Finset.inf'_le h.eigenvalues (mem_univ i)
  · rintro _ ⟨i,rfl⟩
    exact Finset.le_sup' h.eigenvalues (mem_univ i)

theorem spectral_lift (hu : ∀ x, (f x)ᴴ * f x = 1) (hd : HasDerivAt f W t) :
    Nonempty (Tester.Lift (outputKernel d) (matrix (f t)) (tangent (f t) W)
      (spread (generator_hermitian hu hd))) := by
  have hg := generator_hermitian hu hd
  obtain ⟨hl,hh⟩ := spectral_bounds hg
  exact generator_lift (hu t) hg (low_le_high hg) hl hh


end QuantumLearning.StopHull.Unitary
end

end Papers.quantum_learning_and_measurement
