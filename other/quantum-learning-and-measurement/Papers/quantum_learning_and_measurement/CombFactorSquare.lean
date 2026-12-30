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

public import Papers.quantum_learning_and_measurement.CombFactorReflect
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compression of the minimal rectangular spectral factor

Normalize the rows at one. Since any interior kernel lies in all other
kernels, compression to the row space at one is invertible throughout
the open disk and discards no part of the polynomial.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology ComplexConjugate

open scoped MatrixOrder
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]

omit [DecidableEq I] in
theorem constant_square {B : Matrix I I ℂ} (h : B.PosSemidef) :
    ∃ C : Matrix I I ℂ, C * Cᴴ = B := by
  classical
  obtain ⟨D, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨Dᴴ, by rw [conjTranspose_conjTranspose]; exact hd.symm⟩

omit [Fintype I] in
theorem normalize_rows [Finite I] {B : Matrix I R ℂ} (h : (B * Bᴴ).PosDef) :
    ∃ H : Matrix I R ℂ, H * Hᴴ = 1 ∧ ∀ x, B *ᵥ x = 0 → H *ᵥ x = 0 := by
  let _ := Fintype.ofFinite I
  obtain ⟨C, hc⟩ := constant_square h.posSemidef
  have hu : IsUnit C := isUnit_of_mul_isUnit_left (show IsUnit (C * Cᴴ) by rw [hc]; exact h.isUnit)
  have hi := Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hu)
  refine ⟨C⁻¹ * B, ?_, fun x hx => by rw [← mulVec_mulVec, hx, Matrix.mulVec_zero]⟩
  calc
    _ = C⁻¹ * (B * Bᴴ) * (C⁻¹)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (C⁻¹ * C) * (C⁻¹ * C)ᴴ := by rw [← hc]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hi, conjTranspose_one, Matrix.mul_one]

theorem compression_unit {B H : Matrix I R ℂ}
    (hi : H * Hᴴ = 1) (hk : ∀ x, B *ᵥ x = 0 → H *ᵥ x = 0) :
    IsUnit (B * Hᴴ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  have h : B *ᵥ (Hᴴ *ᵥ x - Hᴴ *ᵥ y) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, he, sub_self]
  have hh := hk _ h
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, hi, one_mulVec, one_mulVec] at hh
  exact sub_eq_zero.mp hh

theorem compression_preserves {Q H B : Matrix I R ℂ}
    (hi : H * Hᴴ = 1) (hk : ∀ x, Q *ᵥ x = 0 → H *ᵥ x = 0)
    (hb : ∀ x, Q *ᵥ x = 0 → B *ᵥ x = 0) :
    B * Hᴴ * H = B := by
  classical
  have hu := compression_unit hi hk
  have hr := Matrix.mul_nonsing_inv (Q * Hᴴ) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  apply Matrix.ext_of_mulVec_single
  intro i
  let e : R → ℂ := Pi.single i 1
  let y := (Q * Hᴴ)⁻¹ *ᵥ Q *ᵥ e
  have hx : Q *ᵥ (e - Hᴴ *ᵥ y) = 0 := by
    rw [mulVec_sub, mulVec_mulVec]
    unfold y
    rw [mulVec_mulVec, hr, one_mulVec, sub_self]
  have hh := hk _ hx
  rw [mulVec_sub, mulVec_mulVec, hi, one_mulVec] at hh
  have hb' := sub_eq_zero.mp (show B *ᵥ e - B *ᵥ Hᴴ *ᵥ y = 0 by rw [← mulVec_sub]; exact hb _ hx)
  change (B * Hᴴ * H) *ᵥ e = B *ᵥ e
  rw [← mulVec_mulVec, sub_eq_zero.mp hh, ← mulVec_mulVec]
  exact hb'.symm

theorem compress {A : ℂ → Matrix I R ℂ} {M : ℂ → Matrix I I ℂ}
    (hpos : ∀ z ∈ boundary, (M z).PosDef)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → A z * (A z)ᴴ = M z)
    (hk : ∀ a : ℂ, ‖a‖ < 1 → ∀ x, A a *ᵥ x = 0 → ∀ z, A z *ᵥ x = 0) :
    ∃ T : Matrix R I ℂ, (∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (A z * T)) ∧
      ∀ z : ℂ, ‖z‖ = 1 → (A z * T) * (A z * T)ᴴ = M z := by
  have hb : (A 1 * (A 1)ᴴ).PosDef := by
    rw [hg 1 (by simp)]
    exact hpos 1 (mem_boundary.mpr (by simp))
  obtain ⟨H, hi, h⟩ := normalize_rows hb
  have hh (a : ℂ) (ha : ‖a‖ < 1) (x : R → ℂ) (hx : A a *ᵥ x = 0) : H *ᵥ x = 0 :=
    h x (hk a ha x hx 1)
  have hgram (z : ℂ) (hz : ‖z‖ = 1) :
      (A z * Hᴴ) * (A z * Hᴴ)ᴴ = M z := by
    have he := compression_preserves hi (hh 0 (by simp))
      (fun x hx => hk 0 (by simp) x hx z)
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, he, hg z hz]
  refine ⟨Hᴴ, ?_, hgram⟩
  intro z hz
  rcases lt_or_eq_of_le hz with hz | hz
  · exact compression_unit hi (hh z hz)
  · have hp := (hpos z (mem_boundary.mpr hz)).isUnit
    rw [← hgram z hz] at hp
    exact isUnit_of_mul_isUnit_left hp

open Polynomial

/-- `packPoly` is given by `Matrix.of fun i j => ∑ n ∈ range L, monomial n (q n i j)`. -/
def packPoly (L : ℕ) (q : ℕ → Matrix I R ℂ) : Matrix I R ℂ[X] :=
  Matrix.of fun i j => ∑ n ∈ range L, monomial n (q n i j)

omit [Fintype I] [Fintype R] [DecidableEq I] in
theorem packPoly_eval (L : ℕ) (q : ℕ → Matrix I R ℂ) (z : ℂ) :
    value (packPoly L q) z = series L q z := by
  ext i j
  simp only [value_apply, packPoly, Matrix.of_apply, eval_finsetSum, eval_monomial,
    series, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem square_outer {L : ℕ} {q : ℕ → Matrix I R ℂ} {M : ℂ → Matrix I I ℂ}
    (hpos : ∀ z ∈ boundary, (M z).PosDef) (h : Represents L q M) :
    ∃ Q : Matrix I I ℂ[X], Outer Q ∧
      ∀ z : ℂ, ‖z‖ = 1 → value Q z * (value Q z)ᴴ = M z := by
  obtain ⟨p, hp, hm⟩ := minimize_moment h
  obtain ⟨T, hu, hg⟩ := compress (A := series L p) hpos hp
    (fun _ ha _ hx => minimizer_kernel hp hm ha hx)
  refine ⟨packPoly L (fun n => p n * T), ?_, ?_⟩
  · intro z hz
    rw [← det_value, packPoly_eval, ← series_mul, ← isUnit_iff_ne_zero,
      ← Matrix.isUnit_iff_isUnit_det]
    exact hu z hz
  · intro z hz
    rw [packPoly_eval, ← series_mul]
    exact hg z hz

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
