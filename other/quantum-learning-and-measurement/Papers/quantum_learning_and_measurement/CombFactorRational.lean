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

public import Papers.quantum_learning_and_measurement.CombFactorContour
public import Papers.quantum_learning_and_measurement.CombFactorDisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact change of coordinates for rational dual tests

A scalar test in the frequency variable has a polynomial denominator
nonvanishing in the closed lower half-plane, with degree at least two
larger than its numerator. We prove that these are precisely the
restrictions of disk-rational functions times the quadratic zero at one.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Polynomial Finset

/-- Homogenize a polynomial to degree n and substitute a pair of polynomials. -/
def cleared (n : ℕ) (p A B : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (n + 1), C (p.coeff i) * (A^i * B^(n-i))

theorem eval_cleared {n : ℕ} {p A B : ℂ[X]} (hp : p.natDegree ≤ n) {z : ℂ}
    (hb : B.eval z ≠ 0) :
    (cleared n p A B).eval z = B.eval z ^ n * p.eval (A.eval z / B.eval z) := by
  rw [cleared, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [eval_mul, eval_C, eval_mul, eval_pow, eval_pow, pow_sub₀ _ hb h, div_pow,
    div_eq_mul_inv]
  ring

theorem eval_cleared_at_pole {p A B : ℂ[X]} {z : ℂ} (hb : B.eval z = 0) :
    (cleared p.natDegree p A B).eval z = p.leadingCoeff * A.eval z ^ p.natDegree := by
  rw [cleared, eval_finsetSum, sum_eq_single_of_mem p.natDegree (mem_range.mpr (Nat.lt_succ_self
      _))]
  · simp
  intro i hi hne
  have h : i < p.natDegree :=
    lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hne
  simp [hb, zero_pow (Nat.sub_ne_zero_of_lt h)]

theorem natDegree_cleared (n : ℕ) (p : ℂ[X]) (c : ℂ) :
    (cleared n p (X + C c) (X - C c)).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  simp [natDegree_pow, Nat.add_sub_of_le h]

theorem coeff_cleared {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (c : ℂ) :
    (cleared n p (X + C c) (X - C c)).coeff n = p.eval 1 := by
  rw [cleared, finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have ha : ((X + C c)^i).natDegree ≤ i := by simp [natDegree_pow]
  have hb : ((X - C c)^(n-i)).natDegree ≤ n-i := by simp [natDegree_pow]
  have he := coeff_mul_add_eq_of_natDegree_le ha hb
  rw [Nat.add_sub_of_le h] at he
  rw [coeff_C_mul, he]
  have hc : ((X + C c)^i).coeff i = 1 := by
    simpa using (coeff_pow_of_natDegree_le (m := i) (natDegree_X_add_C c).le)
  have hd : ((X - C c)^(n-i)).coeff (n-i) = 1 := by
    simpa using (coeff_pow_of_natDegree_le (m := n-i) (natDegree_X_sub_C c).le)
  simp [hc, hd]

/-- An entry of a frequency-domain trial. Common factors may be
canceled before supplying the numerator and denominator. -/
def FrequencyTrial (u : ℝ → ℂ) : Prop :=
  ∃ p q : ℂ[X], p.natDegree + 2 ≤ q.natDegree ∧
    (∀ z : ℂ, z.im ≤ 0 → q.eval z ≠ 0) ∧ ∀ x : ℝ, u x = p.eval (x : ℂ) / q.eval (x : ℂ)

variable {κ : ℝ} {u : ℝ → ℂ}

theorem cayley_maps_lower (hk : 0 < κ) {z : ℂ} (hz : z.im ≤ 0) :
    z - κ * Complex.I ≠ 0 ∧ ‖(z + κ * Complex.I) / (z - κ * Complex.I)‖ ≤ 1 := by
  have hn : z - κ * Complex.I ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    simp at h'
    linarith
  refine ⟨hn, ?_⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hn), one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  linarith only [mul_nonpos_of_nonneg_of_nonpos hk.le hz]

theorem inverse_maps_disk (hk : 0 < κ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (κ * Complex.I * (z + 1) / (z - 1)).im ≤ 0 := by
  rw [Complex.div_im, ← sub_div]
  apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
  rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at hsq
  simp
  linarith only [mul_le_mul_of_nonneg_left hsq hk.le]

theorem inverse_cayley (hk : 0 < κ) (x : ℝ) :
    (κ * Complex.I * (cayley κ x + 1) / (cayley κ x - 1)) = (x : ℂ) := by
  apply (div_eq_iff (sub_ne_zero.mpr (cayley_ne_one hk x))).mpr
  rw [cayley]
  field_simp [cayley_denom hk x]
  ring

theorem FrequencyTrial.to_disk (hu : FrequencyTrial u) (hk : 0 < κ) :
    ∃ f, DiskRational f ∧ u = weighted κ f := by
  obtain ⟨p, q, hd, hq, he⟩ := hu
  let n := q.natDegree - 2
  have hn : n + 2 = q.natDegree := Nat.sub_add_cancel (by omega)
  have hp : p.natDegree ≤ n := by omega
  let A : ℂ[X] := C (κ * Complex.I) * (X + 1)
  let B : ℂ[X] := X - 1
  let P := cleared n p A B
  let Q := cleared q.natDegree q A B
  have ha : ∀ z : ℂ, A.eval z = κ * Complex.I * (z + 1) := by simp [A]
  have hb : ∀ z : ℂ, B.eval z = z - 1 := by simp [B]
  have hdisk : ∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0 := by
    intro z hz
    by_cases h : z = 1
    · subst z
      have hq' : q ≠ 0 := by
        intro hzero
        exact hq 0 (by simp) (by simp [hzero])
      unfold Q
      rw [eval_cleared_at_pole (by simp [hb] : B.eval 1 = 0), ha]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hq')
        (pow_ne_zero _ (mul_ne_zero
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne') Complex.I_ne_zero) (by norm_num)))
    · have h' : B.eval z ≠ 0 := by rw [hb]; exact sub_ne_zero.mpr h
      unfold Q
      rw [eval_cleared le_rfl h']
      apply mul_ne_zero (pow_ne_zero _ h')
      apply hq
      rw [ha, hb]
      exact inverse_maps_disk hk hz
  refine ⟨fun z => P.eval z / Q.eval z, ⟨P, Q, hdisk, fun _ => rfl⟩, ?_⟩
  funext x
  have hnz : B.eval (cayley κ x) ≠ 0 := by
    rw [hb]
    exact sub_ne_zero.mpr (cayley_ne_one hk x)
  have hx : A.eval (cayley κ x) / B.eval (cayley κ x) = (x : ℂ) := by
    rw [ha, hb, inverse_cayley hk]
  dsimp only [weighted, P, Q]
  rw [he, eval_cleared hp hnz, eval_cleared le_rfl hnz, hx, ← hn, pow_add, ← hb]
  field_simp

theorem FrequencyTrial.of_disk (hk : 0 < κ) {f : ℂ → ℂ} (hf : DiskRational f) :
    FrequencyTrial (weighted κ f) := by
  obtain ⟨p, q, hq, he⟩ := hf
  let n := max p.natDegree q.natDegree
  have hp : p.natDegree ≤ n := le_max_left _ _
  have hd : q.natDegree ≤ n := le_max_right _ _
  let c := (κ : ℂ) * Complex.I
  let A := X + C c
  let B := X - C c
  let P := cleared n p A B
  let Q := cleared n q A B
  have hdQ : Q.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_cleared n q c)
    rw [coeff_cleared hd]
    exact hq 1 (by simp)
  refine ⟨C ((2*c)^2) * P, B^2 * Q, ?_, ?_, ?_⟩
  · have hQ : Q ≠ 0 := by
      intro h
      have h' : Q.coeff n ≠ 0 := by
        unfold Q A B
        rw [coeff_cleared hd]
        exact hq 1 (by simp)
      exact h' (by simp [h])
    have hB : B ≠ 0 := X_sub_C_ne_zero _
    rw [natDegree_mul (pow_ne_zero _ hB) hQ, natDegree_pow, hdQ,
      show B.natDegree = 1 from natDegree_X_sub_C c, mul_one, add_comm 2]
    exact Nat.add_le_add_right ((natDegree_C_mul_le _ P).trans (natDegree_cleared n p c)) _
  · intro z hz
    obtain ⟨hden, him⟩ := cayley_maps_lower hk hz
    have hb : B.eval z ≠ 0 := by simpa [B, c] using hden
    unfold Q
    rw [eval_mul, eval_pow, eval_cleared hd hb]
    refine mul_ne_zero (pow_ne_zero _ hb) (mul_ne_zero (pow_ne_zero _ hb) (hq _ ?_))
    simpa [A, B, c] using him
  · intro x
    have hb : B.eval (x : ℂ) ≠ 0 := by simpa [B, c] using cayley_denom hk x
    have ha : A.eval (x : ℂ) / B.eval (x : ℂ) = cayley κ x := by simp [A, B, c, cayley]
    have hsub : cayley κ x - 1 = 2 * c / B.eval (x : ℂ) := by
      rw [cayley_sub hk]
      simp [B, c, mul_assoc]
    unfold P Q
    rw [weighted, he, eval_mul, eval_C, eval_mul, eval_pow,
      eval_cleared hp hb, eval_cleared hd hb, ha, hsub]
    field_simp

theorem frequencyTrial_iff (hk : 0 < κ) :
    FrequencyTrial u ↔ ∃ f, DiskRational f ∧ u = weighted κ f := by
  refine ⟨fun h => h.to_disk hk, ?_⟩
  rintro ⟨f, hf, rfl⟩
  exact FrequencyTrial.of_disk hk hf

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
