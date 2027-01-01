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

public import Papers.quantum_learning_and_measurement.WordArmsGram
public import Papers.quantum_learning_and_measurement.FisherGauge

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Column bounds for a signed pair

The inequalities H ± D ≥ 0 express contractivity directly as positivity
of a two-by-two block. A triangular compression subtracts x times the
nominal column before Cauchy–Schwarz. This works on singular supports
without introducing an inverse of H.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordArms

variable {n k : Type} [Fintype n] {H D : Mat n} {V W : Matrix n k ℂ}

/-- The real diagonal of the compressed form. -/
def mass (V : Matrix n k ℂ) (H : Mat n) (i : k) := ((Vᴴ * H * V) i i).re

/-- `phase` is given by `((Wᴴ * D * V) i i).im`. -/
def phase (V W : Matrix n k ℂ) (D : Mat n) (i : k) := ((Wᴴ * D * V) i i).im

/-- `mean` is given by `mass V D i / mass V H i`. -/
def mean (V : Matrix n k ℂ) (H D : Mat n) (i : k) := mass V D i / mass V H i

theorem mass_nonneg (h : H.PosSemidef) (V : Matrix n k ℂ) (i : k) : 0 ≤ mass V H i :=
  (Complex.nonneg_iff.mp ((h.conjTranspose_mul_mul_same V).diag_nonneg (i := i))).1

theorem phase_zero (hh : (Wᴴ * H * V).IsHermitian) (i : k) : phase V W H i = 0 := by
  have h := hh.coe_re_apply_self i
  rw [RCLike.re_to_complex] at h
  exact (congrArg Complex.im h).symm

theorem mean_properties (hp : (H + D).PosSemidef) (hm : (H - D).PosSemidef)
    (V : Matrix n k ℂ) (i : k) :
    (mean V H D i)^2 ≤ 1 ∧ mass V D i = mass V H i * mean V H D i := by
  have h1 : 0 ≤ mass V H i + mass V D i := by
    simpa only [mass, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re] using
      mass_nonneg hp V i
  have h2 : 0 ≤ mass V H i - mass V D i := by
    simpa only [mass, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Complex.sub_re] using
      mass_nonneg hm V i
  unfold mean
  by_cases h : mass V H i = 0
  · have hd : mass V D i = 0 := by linarith
    simp [h, hd]
  have hh : 0 < mass V H i := lt_of_le_of_ne (by linarith) (Ne.symm h)
  refine ⟨?_, (mul_div_cancel₀ _ h).symm⟩
  rw [div_pow, div_le_iff₀ (by positivity), one_mul]
  exact sq_le_sq' (by linarith) (by linarith)

variable [Fintype k] [DecidableEq k]

omit [DecidableEq k] [Fintype k] in
private theorem corner_bound [Finite k] {A J B C : Mat k}
    (h : (fromBlocks A J C B).PosSemidef) (i : k) :
    |(J i i).im|^2 ≤ (A i i).re * (B i i).re := by
  classical
  let _ := Fintype.ofFinite k
  have hs : (Matrix.single i i (1 : ℂ)).PosSemidef := by
    have h' := posSemidef_conjTranspose_mul_self (Matrix.single i i (1 : ℂ))
    rwa [conjTranspose_single, star_one, single_mul_single_same, mul_one] at h'
  rw [psd_corner_adj h] at h
  have h' := block_cauchy hs h
  simp only [rp, trace_single_mul, one_smul] at h'
  exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2).trans h'

omit [DecidableEq k] [Fintype k] in
/-- Cauchy–Schwarz in the positive block after centering by x. -/
theorem centered_column [Finite k] (hp : (H + D).PosSemidef) (hm : (H - D).PosSemidef)
    (hd : D.IsHermitian) (hh : (Wᴴ * H * V).IsHermitian) (i : k) (x : ℝ) :
    |phase V W D i|^2 ≤ mass W H i * ((1+x^2)*mass V H i - 2*x*mass V D i) := by
  classical
  let _ := Fintype.ofFinite k
  have h := (block_of_sides hp hm).mul_mul_conjTranspose_same
    (fromBlocks Wᴴ (0 : Matrix k n ℂ) ((-x) • Vᴴ) Vᴴ)
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_conjTranspose,
    conjTranspose_smul, star_trivial, fromBlocks_multiply, hd.eq, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul] at h
  have hc := corner_bound h i
  have hh' := phase_zero hh i
  unfold phase at hh' ⊢
  simp only [Matrix.smul_apply, Matrix.add_apply, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Complex.add_im, Complex.add_re, hh', mul_zero, zero_add] at hc
  unfold mass
  convert hc using 1
  ring

omit [DecidableEq k] [Fintype k] in
theorem phase_bound [Finite k] (h : H.PosSemidef) (hp : (H + D).PosSemidef) (hm : (H -
    D).PosSemidef)
    (hd : D.IsHermitian) (hh : (Wᴴ * H * V).IsHermitian) (i : k) :
    |phase V W D i| ≤ Real.sqrt (mass W H i) *
      Real.sqrt (mass V H i * (1-(mean V H D i)^2)) := by
  classical
  let _ := Fintype.ofFinite k
  obtain ⟨hx, he⟩ := mean_properties hp hm V i
  have hc := centered_column hp hm hd hh i (mean V H D i)
  rw [he] at hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mass_nonneg h W i),
    Real.sq_sqrt (mul_nonneg (mass_nonneg h V i) (sub_nonneg.mpr hx))]
  convert hc using 1
  ring

omit [DecidableEq k] in
theorem sum_mass (V : Matrix n k ℂ) (H : Mat n) :
    ∑ i, mass V H i = ampSq H V := by
  simp only [mass, ampSq_re, trace, diag_apply, Complex.re_sum]

omit [DecidableEq k] in
theorem sum_phase (V W : Matrix n k ℂ) (D : Mat n) :
    ∑ i, phase V W D i = tag V W D := by
  simp only [phase, tag, trace, diag_apply, Complex.im_sum]

omit [DecidableEq k] in
/-- The diagonal observable is a legitimate test in the dual norm,
even when the weight of one or more columns vanishes. -/
theorem diagonal_test {d : ℝ} (hp : (H + D).PosSemidef) (hm : (H - D).PosSemidef)
    (ht : ∀ h : Mat k, h.IsHermitian →
      2*rp (privateState V D) h - rp (privateState V H) (h*h) ≤ d^2) :
    ∑ i, mass V H i * (mean V H D i)^2 ≤ d^2 := by
  classical
  let f := mean V H D
  have h := ht (diagonal (fun i => (f i : ℂ)))
    (isHermitian_diagonal_iff.mpr (fun i => by simp [IsSelfAdjoint]))
  simp only [privateState, rp, trace, diag_apply, Complex.re_sum, diagonal_mul_diagonal,
    mul_diagonal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero] at h
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro i _
  have he := (mean_properties hp hm V i).2
  unfold mass at he ⊢
  dsimp only [f]
  rw [he]
  ring

end QuantumLearning.WordArms

end

end Papers.quantum_learning_and_measurement
