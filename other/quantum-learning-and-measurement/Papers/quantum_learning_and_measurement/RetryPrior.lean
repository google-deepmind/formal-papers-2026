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

public import Papers.quantum_learning_and_measurement.RetryCompile

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Normalization at the uniform input and the pooled success probability -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

open Pooled
variable {n q : ℕ} {J : Type} [Fintype J]

lemma prep_valid : Instrument (U:=fun _ : Unit => Port) (fun _ => seedᵀ) := by
  have h := congrArg Matrix.transpose seed_pure
  simp only [transpose_mul,conjTranspose_transpose,transpose_one] at h
  simpa only [Instrument,Fintype.sum_unique,transpose_conjTranspose] using h

lemma prep_ket (z : Answers n) :
    ket (fresh n * seedᵀ) z = (1/2:ℂ)^n • seed := by
  ext i j
  simp [ket,fresh,Matrix.mul_apply]

theorem implement (F : Substitution n J) (C : Circuit n (Answers n))
    (h : Circuit.fits emptyHold C q) :
    ∃ p : Law n, Run q p ∧ ∀ z f, pay p z f =
      (1/4:ℝ)^n * Circuit.val F noise z C seed f := by
  obtain ⟨p,hp,he⟩ := compile F C (fresh n * seedᵀ) h
  refine ⟨p,?_,?_⟩
  · have H := Laboratory.update (L:=fun _ : Unit => Port) (p:=fun _ => p)
      (fun _ => seedᵀ) prep_valid (fun _ => hp)
    simpa only [Run,Fintype.sum_unique] using H
  intro z f
  rw [he,prep_ket,Circuit.val_scale,map_pow]
  norm_num [Complex.normSq_div]

/-- `scoreAt` is given by `if errors g z ≤ m then 1 else 0`. -/
def scoreAt (m : ℕ) (z g : Answers n) : ℝ := if errors g z ≤ m then 1 else 0

lemma within_eq (p : Law n) (m : ℕ) :
    within p m = ∑ z, pay p z (scoreAt m z) := by
  unfold within average pay scoreAt
  exact Finset.sum_comm

lemma prior_total (n : ℕ) (b : ℝ) :
    (∑ _ : Answers n, (1/4:ℝ)^n * b) = b := by
  have hh : Fintype.card (Answers n) = 4^n := by simp [Answers,Label]
  simp only [Finset.sum_const,Finset.card_univ,hh,nsmul_eq_mul]
  push_cast
  rw [← mul_assoc,← mul_pow]
  norm_num

theorem implement_above (F : Substitution n J) (C : Circuit n (Answers n))
    (h : Circuit.fits emptyHold C q) (m : ℕ) (b : ℝ)
    (hv : ∀ z, b < Circuit.val F noise z C seed (scoreAt m z)) :
    ∃ p : Law n, Run q p ∧ b < within p m := by
  obtain ⟨p,hp,he⟩ := implement F C h
  refine ⟨p,hp,?_⟩
  rw [within_eq,← prior_total n b]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro z _
  rw [he]
  exact mul_lt_mul_of_pos_left (hv z) (by positivity)

theorem implement_atLeast (F : Substitution n J) (C : Circuit n (Answers n))
    (h : Circuit.fits emptyHold C q) (m : ℕ) (b : ℝ)
    (hv : ∀ z, b ≤ Circuit.val F noise z C seed (scoreAt m z)) :
    ∃ p : Law n, Run q p ∧ b ≤ within p m := by
  obtain ⟨p,hp,he⟩ := implement F C h
  refine ⟨p,hp,?_⟩
  rw [within_eq,← prior_total n b]
  apply Finset.sum_le_sum
  intro z _
  rw [he]
  exact mul_le_mul_of_nonneg_left (hv z) (by positivity)

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
