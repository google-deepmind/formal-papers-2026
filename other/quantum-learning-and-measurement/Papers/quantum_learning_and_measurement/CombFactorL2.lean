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

public import Papers.quantum_learning_and_measurement.CombFactorDirection

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite maximally entangled cost implies square integrability

The result applies also to singular Choi functions. No absolute
continuity, Fourier transform, spectral factorization, or positivity
lower bound is assumed.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix MeasureTheory Filter
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder

variable {I : Type} [DecidableEq I] [Fintype I] {κ c : ℝ}

/-- Squared Hilbert--Schmidt norm. -/
def hsSq (M : Matrix I I ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖^2

omit [DecidableEq I] in
theorem hsSq_nonneg (M : Matrix I I ℂ) : 0 ≤ hsSq M :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

omit [DecidableEq I] in
theorem hsSq_trace (M : Matrix I I ℂ) : trace (M * Mᴴ) = (hsSq M : ℂ) := by
  rw [trace, hsSq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply]
  simpa only [conjTranspose_conjTranspose, conjTranspose_apply, norm_star] using
    diagonal_gram Mᴴ i

omit [DecidableEq I] in
theorem norm_sq_le_hsSq (M : Matrix I I ℂ) : ‖M‖^2 ≤ hsSq M := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_le_frobenius_norm M) 2).trans
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  exact (Real.sq_sqrt (hsSq_nonneg M)).le

/-- `probe` is given by `single j i a + (single j i a)ᴴ`. -/
def probe (i j : I) (a : ℂ) : Matrix I I ℂ := single j i a + (single j i a)ᴴ

omit [Fintype I] in
theorem probe_hermitian (i j : I) (a : ℂ) : (probe i j a).IsHermitian := by
  rw [Matrix.IsHermitian, probe, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

theorem probe_eq (i j : I) (a : ℂ) {M : Matrix I I ℂ} (h : M.IsHermitian) :
    (trace (probe i j a * M)).re = 2 * (a * M i j).re := by
  rw [probe, Matrix.add_mul, trace_add, conjTranspose_single, trace_single_mul,
    trace_single_mul, smul_eq_mul, smul_eq_mul, ← h.apply j i, mul_comm (star a),
    ← star_mul, Complex.star_def, Complex.add_re, Complex.conj_re]
  ring

theorem entry_integrable (hk : 0 < κ) (hc : 0 < c)
    {J : ℂ → Matrix I I ℂ} (hj : ContinuousOn J boundary)
    (hs : ∀ z ∈ boundary, (J z).IsHermitian)
    (hb : BddAbove (dualValues κ ((c : ℂ) • (1 : Matrix I I ℂ)) J)) (i j : I) :
    Integrable (fun x => ‖(J (cayley κ x) - J 1) i j‖^2) := by
  have h (a : ℂ) := direction_integrable hk hc hj hs hb (probe_hermitian i j a)
  have hi := ((h 1).add (h Complex.I)).mul_const (1 / 4 : ℝ)
  apply hi.congr
  filter_upwards with x
  have hx := hs _ (mem_boundary.mpr (cayley_norm hk x))
  have h1 := hs _ (mem_boundary.mpr (by simp : ‖(1 : ℂ)‖ = 1))
  simp only [Pi.add_apply, direction, probe_eq i j _ hx, probe_eq i j _ h1,
    one_mul, Complex.I_mul_re, Matrix.sub_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  ring

theorem hsSq_integrable (hk : 0 < κ) (hc : 0 < c)
    {J : ℂ → Matrix I I ℂ} (hj : ContinuousOn J boundary)
    (hs : ∀ z ∈ boundary, (J z).IsHermitian)
    (hb : BddAbove (dualValues κ ((c : ℂ) • (1 : Matrix I I ℂ)) J)) :
    Integrable (fun x => hsSq (J (cayley κ x) - J 1)) :=
  integrable_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => entry_integrable hk hc hj hs hb i j))

theorem finite_cost_L2 {P : List Port} (hk : 0 < κ) (hp : inputDim P ≠ 0)
    {J : ℂ → Sq P ℂ} (hj : ContinuousOn J boundary)
    (hs : ∀ z ∈ boundary, (J z).IsHermitian)
    (hb : ∀ F ∈ testers P, BddAbove (dualValues κ F J)) :
    Integrable (fun x => hsSq (J (cayley κ x) - J 1)) := by
  obtain ⟨t, ht⟩ := exists_bell_tester P hp
  have h := hb t.F t.mem
  rw [ht, ← Complex.ofReal_natCast, ← Complex.ofReal_inv] at h
  exact hsSq_integrable hk (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))) hj hs h

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
