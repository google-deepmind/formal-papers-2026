/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.OptimalPosterior
public import Papers.arxiv_2611_30220.ErrorCurveMonotonicity

/-!
# The sharp inequality for optimal guessing

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Measurement

open Matrix MeasureTheory Set Representations ClassicalCurve Pinching Quadratic
open scoped BigOperators ComplexOrder MatrixOrder

variable {X B : Type*} [Fintype X] [Fintype B] [DecidableEq B]

/-- The subnormalized signal matrices of the ensemble. -/
@[expose] def signalBlocks (p : X → ℝ) (ρ : X → Matrix B B ℂ) (x : X) := p x • ρ x

omit [DecidableEq B] in
theorem blocks_density (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (ρ : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1) :
    (∀ x, (signalBlocks p ρ x).PosSemidef) ∧ (∑ x, signalBlocks p ρ x).trace = 1 := by
  rw [mem_simplexWeights] at hp
  refine ⟨fun x ↦ (hρ x).1.smul (hp.1 x), ?_⟩
  simp only [signalBlocks, Matrix.trace_sum, Matrix.trace_smul, fun x ↦ (hρ x).2,
    Complex.real_smul, mul_one, ← Complex.ofReal_sum, hp.2, Complex.ofReal_one]

/-- A measurement that always guesses label `i` succeeds with its prior probability. -/
theorem guessing_ge_prior (p : X → ℝ) (ρ : X → Matrix B B ℂ) (i : X) (ht : (ρ i).trace = 1) :
    p i ≤ guessingProbability (signalBlocks p ρ) := by
  classical
  let E (x : X) : Matrix B B ℂ := if x = i then 1 else 0
  have hE : QuantumCounterexample.IsPOVM E := by
    constructor
    · intro x
      by_cases h : x = i <;> simp [E, h, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
    · simp [E]
  have he : success (signalBlocks p ρ) E = p i := by
    unfold success
    rw [Finset.sum_eq_single i]
    · simp [E, signalBlocks, Matrix.trace_smul, ht]
    · intro j _ hji
      simp [E, hji]
    · simp
  exact he ▸ success_le_guessing _ E hE

theorem guessing_identical (p : X → ℝ) (σ : Matrix B B ℂ) (hσ : σ.PosSemidef)
    (ht : σ.trace = 1) (i : X) (hmax : ∀ x, p x ≤ p i) :
    guessingProbability (signalBlocks p (fun _ ↦ σ)) = p i := by
  obtain ⟨M, hM, hopt⟩ := exists_optimal i (signalBlocks p (fun _ ↦ σ))
  refine le_antisymm ?_ (guessing_ge_prior p (fun _ ↦ σ) i ht)
  rw [← hopt]
  let d x := (M x * σ).trace.re
  have hd x : 0 ≤ d x := by
    let A (_ : Unit) := σ
    change 0 ≤ (M x * A ()).trace.re
    rw [← labelMass_effectGram A (fun _ ↦ hσ)]
    exact labelMass_nonneg _ ((hM.1 x).conjTranspose_mul_mul_same (rowRoot A)) ()
  have hsum : ∑ x, d x = 1 := by
    simp only [d, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hM.2, Matrix.one_mul,
      ht, Complex.one_re]
  calc
    _ = ∑ x, p x * d x := by
      simp [success, signalBlocks, d, Matrix.trace_smul, Complex.real_smul]
    _ ≤ ∑ x, p i * d x := Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hmax x) (hd x)
    _ = p i := by rw [← Finset.mul_sum, hsum, mul_one]

variable [DecidableEq X]

omit [DecidableEq X] in
theorem optimal_error_range (m : ℕ) (hn : Fintype.card X = m + 2) (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (ρ : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1) :
    1 - guessingProbability (signalBlocks p ρ) ∈ Icc 0 (uniformError m) := by
  have hpSum := (mem_simplexWeights.mp hp).2
  let A := signalBlocks p ρ
  have hsum : 1 ≤ ((m + 2 : ℕ) : ℝ) * guessingProbability A := by
    calc
      1 = ∑ x, p x := hpSum.symm
      _ ≤ ∑ _x : X, guessingProbability A :=
        Finset.sum_le_sum (fun x _ ↦ guessing_ge_prior p ρ x (hρ x).2)
      _ = _ := by simp [hn, nsmul_eq_mul]
  have hl : 1 / ((m + 2 : ℕ) : ℝ) ≤ guessingProbability A :=
    (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hsum)
  have hX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨M, hM, hopt⟩ := exists_optimal (Classical.choice hX) A
  obtain ⟨hA, ht⟩ := blocks_density p hp ρ hρ
  have hle : guessingProbability A ≤ 1 := by
    rw [← hopt, ← sum_outcomes A ht M hM]
    exact Finset.sum_le_sum fun x _ ↦ diagonal_le_outcome A hA _ (hM.1 x) x
  exact ⟨sub_nonneg.mpr hle, sub_le_sub_left hl 1⟩

/-- Both ends of the chain use the actual optimum over all label-indexed POVMs. -/
theorem optimal_discrimination_bound (m : ℕ) (hn : Fintype.card X = m + 2) (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (ρ : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1) :
    let A := signalBlocks p ρ
    let e := 1 - guessingProbability A
    0 ≤ conditionalQ A ∧ conditionalQ A ≤ phi m e ∧ phi m e ≤ e ∧
      e ≤ -Real.log (guessingProbability A) := by
  let A := signalBlocks p ρ
  have hX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨M, hM, hopt⟩ := exists_optimal (Classical.choice hX) A
  obtain ⟨hA, ht⟩ := blocks_density p hp ρ hρ
  obtain ⟨⟨h0, hpost⟩, hcurve⟩ := optimal_povm_guessing_bound m hn A hA ht M hM hopt
  have hr := optimal_error_range m hn p hp ρ hρ
  have hle : phi m (1 - guessingProbability A) ≤ 1 - guessingProbability A := by
    rcases hr.1.eq_or_lt with hz | hpos
    · rw [← hz, phi_zero]
    · exact (phi_lt_error m hpos (hr.2.trans (uniformError_mem m).2)).le
  have hpos : 0 < guessingProbability A := by
    have hu := hr.2
    change 1 - guessingProbability A ≤ 1 - 1 / ((m + 2 : ℕ) : ℝ) at hu
    linarith [show (0 : ℝ) < 1 / (m + 2 : ℕ) by positivity]
  exact ⟨h0, hpost.trans hcurve, hle, by linarith [Real.log_le_sub_one_of_pos hpos]⟩

end Papers.arxiv_2611_30220.Measurement
