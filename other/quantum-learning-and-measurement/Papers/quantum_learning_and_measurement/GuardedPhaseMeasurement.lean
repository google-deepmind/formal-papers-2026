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

public import Papers.quantum_learning_and_measurement.GuardedPhaseCoherence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Any final measurement of the protected control

Each effect contributes an affine function of the complex coherence.
Its constant term dominates the modulus of the coefficient. The
information of that outcome is bounded by the comparison value times
its probability at the antipodal coherence. Those probabilities sum
to one for any finite positive operator valued measurement.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase

/-- `state` is given by `(1/2 : ℝ) • correlation z`. -/
def state (z : ℂ) := (1/2 : ℝ) • correlation z

/-- `differential` is given by `(1/2 : ℝ) • !![0,conj u; u,0]`. -/
def differential (u : ℂ) : Mat Q := (1/2 : ℝ) • !![0,conj u; u,0]

/-- `offset` is given by `((F 0 0).re + (F 1 1).re)/2`. -/
def offset (F : Mat Q) := ((F 0 0).re + (F 1 1).re)/2

variable {z u : ℂ} {F : Mat Q} {L : ℝ}

theorem state_psd (hz : ‖z‖ ≤ 1) : (state z).PosSemidef := by
  rw [state,← disk_gram hz]
  exact (posSemidef_self_mul_conjTranspose _).smul (by norm_num)

theorem state_one (z : ℂ) : rp 1 (state z) = 1 := by
  rw [rp_one_left,state,trace_smul,Complex.real_smul]
  norm_num [trace,correlation,Fin.sum_univ_two]

theorem state_affine (h : F.IsHermitian) (z : ℂ) :
    rp F (state z) = offset F + (F 0 1*z).re := by
  have he : F 1 0 = conj (F 0 1) := (h.apply 1 0).symm
  rw [rp,state,Matrix.mul_smul,trace_smul,Complex.real_smul]
  simp only [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp [offset,correlation,he]
  ring

theorem state_velocity (h : F.IsHermitian) (u : ℂ) :
    rp F (differential u) = (F 0 1*u).re := by
  have he : F 1 0 = conj (F 0 1) := (h.apply 1 0).symm
  rw [rp,differential,Matrix.mul_smul,trace_smul,Complex.real_smul]
  simp only [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp [he]
  ring

theorem offset_ge (h : F.PosSemidef) : ‖F 0 1‖ ≤ offset F := by
  obtain ⟨w,hw,he⟩ := Phase.align (F 0 1)
  have hu : ‖-w‖ ≤ 1 := by
    have hn := congrArg norm hw
    rw [norm_mul,Complex.norm_conj,norm_one] at hn
    rw [norm_neg]
    nlinarith only [hn]
  have h0 := rp_nonneg h (state_psd hu)
  rw [state_affine h.isHermitian,mul_neg,mul_comm,he,Complex.neg_re,Complex.ofReal_re] at h0
  linarith only [h0]

theorem outcome_bound (hz : ‖z‖ ≤ 1) (hc : Controls z u L) (h : F.PosSemidef) :
    rp F (differential u)^2 / rp F (state z) ≤ L^2 * rp F (state (-z)) := by
  have hn := rp_nonneg h (state_psd hz)
  rcases hn.eq_or_lt with he|hp
  · rw [← he,div_zero]
    exact mul_nonneg (sq_nonneg _) (rp_nonneg h (state_psd (by rwa [norm_neg])))
  rw [div_le_iff₀ hp,state_velocity h.isHermitian,state_affine h.isHermitian,
    state_affine h.isHermitian,mul_neg,Complex.neg_re,mul_assoc]
  refine (hc _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (offset_ge h) 2]

theorem povm_bound {Ω : Type} [Fintype Ω] {E : Ω → Mat Q}
    (hz : ‖z‖ ≤ 1) (hc : Controls z u L)
    (hE : ∀ y, (E y).PosSemidef) (ht : ∑ y, E y = 1) :
    oneFisher E (state z) (differential u) ≤ L^2 := by
  refine (Finset.sum_le_sum (fun y _ => outcome_bound hz hc (hE y))).trans_eq ?_
  rw [← Finset.mul_sum]
  have he : (∑ y, rp (E y) (state (-z))) = 1 := by
    rw [← state_one (-z),rp_comm 1,← ht,Stream.rp_finset_sum]
    exact Finset.sum_congr rfl fun _ _ => rp_comm _ _
  rw [he,mul_one]

/-- Opposite imaginary quadratures form an unbiased measurement at
any real nominal coherence. -/
theorem imaginary_measurement (z : ℂ) (hz : z.im = 0) (u : ℂ) :
    ∃ E : Bool → Mat Q, (∀ y, (E y).PosSemidef) ∧ ∑ y, E y = 1 ∧
      (∀ y, rp (E y) (state z) = 1/2) ∧ oneFisher E (state z) (differential u) = u.im^2 := by
  let E := fun y : Bool => if y then state Complex.I else state (-Complex.I)
  have hE (y : Bool) : (E y).PosSemidef := by
    cases y
    · exact state_psd (by simp : ‖-Complex.I‖ ≤ 1)
    · exact state_psd (by simp : ‖Complex.I‖ ≤ 1)
  have ht : ∑ y, E y = 1 := by
    rw [Fintype.sum_bool]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [E,state,correlation,Complex.real_smul]
  have h (y : Bool) : rp (E y) (state z) = 1/2 := by
    rw [state_affine (hE y).isHermitian]
    cases y <;> norm_num [E,state,offset,correlation,hz]
  refine ⟨E,hE,ht,h,?_⟩
  rw [oneFisher,Fintype.sum_bool,h,h,state_velocity (hE true).isHermitian,
    state_velocity (hE false).isHermitian]
  simp [E,state,correlation]
  ring

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
