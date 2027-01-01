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

public import Papers.quantum_learning_and_measurement.WordArmsOptimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A deterministic majorant at every complex argument

The same minimizing derivative controls the norm and the imaginary
pairing at each tester. The elementary positive extension theorem then
supplies a single deterministic input, independently of which words
contain the slot.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordArms

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n]
    {S : Submodule ℝ (Mat n)} {X F : Mat n} {V U : Matrix n k ℂ} {r K : ℝ}

/-- Extend the linear upper bound on testers to a positive matrix
inequality modulo the variation space. -/
theorem dominate (hv : traceless S) (hx : X.PosSemidef) (hc : 0 ≤ K)
    (h : ∀ F, tester S F → rp F X ≤ K) :
    ∃ Y, proc S Y ∧ (K • Y - X).PosSemidef := by
  have hh := (PosSemidef.one.smul hc : (K • (1 : Mat n)).PosSemidef).isHermitian
  obtain ⟨R,hr,he⟩ := flat_completion hv (hh.sub hx.isHermitian) (by
    intro F hf
    rw [rp_comm, rp_sub, rp_smul, rp_one, hf.trace, Complex.one_re, mul_one]
    exact sub_nonneg.mpr (h F hf))
  have hmem := differences_sub he
  rw [sub_sub_eq_add_sub] at hmem
  obtain ⟨Y,hy,hY⟩ := scaled_of_difference hv hc (hr.add hx) hmem
  exact ⟨Y,hy,by rw [← hY,add_sub_cancel_right]; exact hr⟩

theorem amplitude_expansion (hf : tester S F) (hx : proc S (V * Vᴴ))
    (h0 : rp F (U * Vᴴ + V * Uᴴ) = 0) (z : ℂ) :
    ampSq F (V+z • U) = 1 + ‖z‖^2*ampSq F U + 2*z.im*tag V U F := by
  have he : (Vᴴ*F*U).trace = conj (Uᴴ*F*V).trace := by
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, hf.1.isHermitian.eq, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hv : (Vᴴ*F*V).trace = 1 := privateState_trace hx hf
  rw [rp_comm, rp, Matrix.add_mul, trace_add, trace_mul_cycle U, trace_mul_cycle V,
    trace_mul_comm (F*U), trace_mul_comm (F*V), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    he, Complex.add_re, Complex.conj_re] at h0
  have hr : (Uᴴ*F*V).trace.re = 0 := by linarith only [h0]
  rw [ampSq_re,ampSq_re,tag]
  simp only [conjTranspose_add, conjTranspose_smul, Complex.star_def,
    Matrix.add_mul, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_add, trace_smul,
    smul_eq_mul, hv, he, Complex.mul_conj', Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im, hr]
  ring

/-- The factor multiplying the shared charge at the complex argument z. -/
def angular (r : ℝ) (z : ℂ) := max (‖z/(r : ℂ)‖^2) |(z/(r : ℂ)).im|

theorem angular_nonneg (r : ℝ) (z : ℂ) : 0 ≤ angular r z :=
  (sq_nonneg _).trans (le_max_left _ _)

theorem angular_bound (hr : 0 < r) (z : ℂ) {a b : ℝ} (ha : 0 ≤ a) :
    ‖z‖^2*a + 2*z.im*b ≤ angular r z * (r^2*a + 2*r*|b|) := by
  have h1 : ‖z‖^2 ≤ angular r z * r^2 := by
    have h : ‖z/(r : ℂ)‖^2 ≤ angular r z := le_max_left _ _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow,
      div_le_iff₀ (by positivity)] at h
    exact h
  have h2 : |z.im| ≤ angular r z * r := by
    have h : |(z/(r : ℂ)).im| ≤ angular r z := le_max_right _ _
    rw [Complex.div_ofReal_im, abs_div, abs_of_pos hr, div_le_iff₀ hr] at h
    exact h
  have h3 := le_abs_self (z.im*b)
  rw [abs_mul] at h3
  linarith only [mul_le_mul_of_nonneg_right h1 ha, h3,
    mul_le_mul_of_nonneg_right h2 (abs_nonneg b)]

theorem amplitude_majorant (hv : traceless S) (hx : proc S (V * Vᴴ))
    (h0 : ∀ F, tester S F → rp F (U * Vᴴ + V * Uᴴ) = 0)
    (hr : 0 < r) (hk : 0 ≤ K)
    (hu : ∀ F, tester S F → charge V U r F ≤ K) (z : ℂ) :
    ∃ Y, proc S Y ∧ ((1+angular r z*K) • Y - (V+z • U)*(V+z • U)ᴴ).PosSemidef := by
  have hn := angular_nonneg r z
  apply dominate hv (posSemidef_self_mul_conjTranspose _) (by positivity)
  intro F hf
  change ampSq F (V+z • U) ≤ _
  rw [amplitude_expansion hf hx (h0 F hf), add_assoc]
  exact add_le_add le_rfl ((angular_bound hr z (ampSq_pos hf.1 U)).trans
    (mul_le_mul_of_nonneg_left (hu F hf) hn))

end QuantumLearning.WordArms

end

end Papers.quantum_learning_and_measurement
