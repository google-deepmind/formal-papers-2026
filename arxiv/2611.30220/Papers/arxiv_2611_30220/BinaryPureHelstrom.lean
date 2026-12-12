/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.HelstromSpectral
public import Papers.arxiv_2611_30220.BinaryPureStatistic

/-! # The binary pure-state case of the quadratic bound (Section 6.2) -/
public section
noncomputable section
namespace Papers.arxiv_2611_30220.Helstrom

open Matrix Set Measurement Quadratic Pinching Representations
open scoped MatrixOrder ComplexOrder

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The guessing probability for two prior-weighted signals is attained by the Helstrom test. -/
theorem binary_helstrom (A : Fin 2 → Matrix D D ℂ) (ha : ∀ i, (A i).PosSemidef)
    (ht : (∑ i, A i).trace = 1) :
    let hH := (ha 0).isHermitian.sub (ha 1).isHermitian
    guessingProbability A = (1 + ∑ j, |hH.eigenvalues j|)/2 := by
  let H := A 0 - A 1
  have hH := (ha 0).isHermitian.sub (ha 1).isHermitian
  obtain ⟨E, hE, hC, _, he, hub⟩ := spectral_test hH
  let M : Fin 2 → Matrix D D ℂ := ![E, 1-E]
  have hm : QuantumCounterexample.IsPOVM M := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> first | exact hE | exact hC
    · rw [Fin.sum_univ_two]
      change E + (1-E) = 1
      abel
  have split (F : Fin 2 → Matrix D D ℂ) (hF : QuantumCounterexample.IsPOVM F) :
      success A F = (A 1).trace.re + (F 0 * H).trace.re := by
    have hf := hF.2
    rw [Fin.sum_univ_two] at hf
    have h₁ : F 1 = 1 - F 0 := by rw [← hf]; abel
    simp only [success, Fin.sum_univ_two, h₁, H, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    ring
  obtain ⟨F, hf, hopt⟩ := exists_optimal (0 : Fin 2) A
  have h₁ : 1-F 0 = F 1 := by
    have h := hf.2
    rw [Fin.sum_univ_two] at h
    rw [← h]
    abel
  have hmax : guessingProbability A = success A M := by
    apply le_antisymm _ (success_le_guessing A M hm)
    rw [← hopt, split F hf, split M hm]
    exact add_le_add_right (hub _ (hf.1 0) (h₁ ▸ hf.1 1)) _
  have htr := congrArg Complex.re ht
  rw [Fin.sum_univ_two, Matrix.trace_add, Complex.add_re, Complex.one_re] at htr
  rw [Matrix.trace_sub, Complex.sub_re] at he
  change guessingProbability A = (1 + ∑ j, |hH.eigenvalues j|)/2
  rw [hmax, split M hm]
  change (A 1).trace.re + (E * (A 0 - A 1)).trace.re = _
  linarith

/-- Equalities hold for every overlap and every prior in the closed unit interval. -/
theorem binary_pure_quadratic_exact {p : ℝ} (hp : p ∈ Icc 0 1) (v w : D → ℂ)
    (hv : amplitude v v = 1) (hw : amplitude w w = 1) :
    let A := binaryBlocks p v w
    let c := p*(1-p)*‖amplitude v w‖^2
    statistic A = c ∧ inverse 0 (statistic A) = 1 - guessingProbability A ∧
      1 - guessingProbability A = (1 - Real.sqrt (1-4*c))/2 := by
  let A := binaryBlocks p v w
  let c := p*(1-p)*‖amplitude v w‖^2
  obtain ⟨ha, ht⟩ := blocks_density (binaryPrior p)
    (mem_simplexWeights.mpr ⟨binary_prior_nonneg hp, binary_prior_sum p⟩)
    (purePair v w) (purePair_density v w hv hw)
  have hH := (ha 0).isHermitian.sub (ha 1).isHermitian
  let t := ∑ i, |hH.eigenvalues i|
  have htn : 0 ≤ t := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hg : guessingProbability A = (1+t)/2 := binary_helstrom _ ha ht
  have htr : (A 0 - A 1).trace.re = 2*p-1 := by
    have h0 := (projector_density v hv).2
    have h1 := (projector_density w hw).2
    change (p • projector v - (1-p) • projector w).trace.re = _
    simp only [trace_sub, trace_smul, h0, Complex.real_smul, mul_one, h1, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    ring
  have hl := spectral_second_moment hH
  change 2 * ((A 0-A 1)*(A 0-A 1)).trace.re ≤ t^2 + (A 0-A 1).trace.re^2 at hl
  rw [htr, difference_second_moment p v w hv hw] at hl
  have hstat : statistic A = c := binary_pure_statistic p v w
  obtain ⟨M, hM, hopt⟩ := exists_optimal (0 : Fin 2) A
  have hrt : ∑ i, (A i).trace.re = 1 := by
    simpa only [A, binaryBlocks, Matrix.trace_sum, Complex.re_sum, Complex.one_re] using
      congrArg Complex.re ht
  have hq := finite_error_bound 0 (by decide : Fintype.card (Fin 2) = 0 + 2) A ha hrt M hM id
  change statistic A ≤ curve 0 (1 - success A M) at hq
  rw [hstat, hopt, hg, curve_formula] at hq
  norm_num at hq
  have heq : 1-4*c = t^2 := by dsimp only [c] at *; nlinarith
  have hr : Real.sqrt (1-4*c) = t := by rw [heq, Real.sqrt_sq htn]
  have hi : inverse 0 c = (1-Real.sqrt (1-4*c))/2 := by norm_num [inverse, radius]; ring_nf
  refine ⟨hstat, ?_, ?_⟩
  · rw [hstat, hi, hr, hg]
    ring
  · change 1 - guessingProbability A = (1 - Real.sqrt (1 - 4*c))/2
    rw [hr, hg]
    ring

end Papers.arxiv_2611_30220.Helstrom
