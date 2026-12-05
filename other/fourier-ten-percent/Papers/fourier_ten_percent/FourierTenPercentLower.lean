/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierLowerWitness
public import Papers.fourier_ten_percent.FourierTenPercentUpper
public import Papers.fourier_ten_percent.FourierBernoulliTraceMatching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The lower side of the 10% principal Fourier norm limit under the literal
Bernoulli law with the same random subset on the two axes. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierTenPercentLower

open Filter Finset Matrix FourierAnalyticSubordination FourierMatchingWitness
  FourierWordWitnessPolynomial FourierLowerWitness FourierCyclicTraceMoment
  FourierBernoulliTraceMatching FourierBernoulliTraceConvergence
  FourierRevealGridProbability FourierScalarRevealGrid FourierTenPercentUpper
  RandomDenseCompression RandomFrameOpenPath RandomColorOpenPath
open scoped Topology Matrix Matrix.Norms.L2Operator Classical InnerProductSpace

private theorem trace_add {I : Type*} [Fintype I] (A B : Matrix I I ℂ) :
    normalizedTrace (A+B) = normalizedTrace A + normalizedTrace B :=
  FourierBinaryTraceAlgebra.normalizedTrace_add A B

private theorem trace_smul {I : Type*} [Fintype I] (c : ℂ) (A : Matrix I I ℂ) :
    normalizedTrace (c • A) = c * normalizedTrace A := by
  simp [normalizedTrace, Matrix.trace_smul, mul_div_assoc]

private theorem vacuum_add (A B : Vertices →L[ℂ] Vertices) :
    vacuumMean (A+B) = vacuumMean A + vacuumMean B := by
  simp [vacuum_inner, ContinuousLinearMap.add_apply, inner_add_right]

private theorem vacuum_smul (c : ℂ) (A : Vertices →L[ℂ] Vertices) :
    vacuumMean (c • A) = c * vacuumMean A := by
  simp [vacuum_inner, ContinuousLinearMap.smul_apply, inner_smul_right]

theorem word_limit (w : List Bool) :
    Converges (1/10)
      (fun n σ => normalizedTrace (word (finiteProjection (fourierMatrix (n+1)) (selected σ)) w))
      (vacuumMean (word tenthProjection w)) := by
  have h := raw_word_converges (1/10) (by norm_num) (by norm_num)
    (Real.sqrt (1/10)) (Real.sqrt (1-1/10)) (by
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
    (Real.sq_sqrt (by norm_num)) w
  have same (n : ℕ) (σ : Sample n) (a : Bool) :
      FourierBinaryTraceAlgebra.raw (fourierMatrix (n+1)) σ a =
        finiteProjection (fourierMatrix (n+1)) (selected σ) a := by
    have sel : FourierBernoulliTraceMoment.selector σ = coordP (selected σ) := by
      ext i j
      by_cases e : i = j <;> simp [e, FourierBernoulliTraceMoment.selector,
        FourierBernoulliTraceMoment.mask, selected, coordP_apply]
    cases a <;> simp [FourierBinaryTraceAlgebra.raw, sel, finiteProjection]
  change Converges (1/10) (fun n σ => finiteWordTrace (fourierMatrix (n+1)) σ w) _ at h
  have words (n : ℕ) (σ : Sample n) : finiteWordTrace (fourierMatrix (n+1)) σ w =
      normalizedTrace (word (finiteProjection (fourierMatrix (n+1)) (selected σ)) w) := by
    unfold finiteWordTrace word
    rw [funext (same n σ)]
    simp only [show ZMod.decidableEq (n+1) =
      (fun a b : ZMod (n+1) => Classical.propDecidable (a=b)) from Subsingleton.elim _ _]
  simpa only [words, word, tenthProjection] using h

theorem polynomial_limit (p : Terms) :
    Converges (1/10)
      (fun n σ => normalizedTrace (evaluate (finiteProjection (fourierMatrix (n+1))
        (selected σ)) p))
      (vacuumMean (evaluate tenthProjection p)) := by
  induction p with
  | nil => simpa [evaluate,normalizedTrace,vacuumMean] using Converges.const (1/10) 0
  | cons a p ih =>
    change Converges (1/10)
      (fun n σ => normalizedTrace (a.1 • word (finiteProjection (fourierMatrix (n+1))
        (selected σ)) a.2 + evaluate (finiteProjection (fourierMatrix (n+1)) (selected σ)) p))
      (vacuumMean (a.1 • word tenthProjection a.2 + evaluate tenthProjection p))
    simp only [trace_add,trace_smul,vacuum_add,vacuum_smul]
    exact Converges.add (by norm_num) (by norm_num) ((word_limit a.2).mul_const a.1) ih

theorem prob_eq_weighted {I : Type*} [Fintype I] (T : (I → Bool) → Prop) :
    prob (FourierMatrixConcentrationSites.selectorLaw I (θ:=1/10) (by norm_num) (by norm_num)) T =
      ∑ σ ∈ univ.filter T, probability (1/10) σ := by
  unfold prob
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  have eq : mass (FourierMatrixConcentrationSites.selectorLaw I (θ:=1/10)
      (by norm_num) (by norm_num)) σ = probability (1/10) σ := rfl
  by_cases h : T σ
  · simpa only [flag,h,if_true,mul_one] using eq
  · simp [flag,h]

/-- The ≤b tail of the actual principal Fourier norm tends to zero for
every b below 0.6. The proof uses a single fixed polynomial for each b. -/
theorem lower_tail {b : ℝ} (hb : b<3/5) :
    Tendsto (fun n : ℕ => prob (tenthLaw (n+1)) (fun σ =>
      principalNorm (fourierMatrix (n+1)) (selected σ) ≤ b)) atTop (𝓝 0) := by
  by_cases h0 : 0≤b
  · obtain ⟨p,hp⟩ := positive_witness h0 hb
    let W := edgeTest p (1+b)
    let z := vacuumMean (evaluate tenthProjection W)
    let X : Observable := fun n σ => normalizedTrace (evaluate
      (finiteProjection (fourierMatrix (n+1)) (selected σ)) W)
    have zpos : 0 < z.re := hp
    have hlim := (polynomial_limit W).markov (by norm_num) (by norm_num) zpos
    refine squeeze_zero (fun n => FourierRevealGridProbability.prob_nonneg _ _) ?_ hlim
    intro n
    change prob (tenthLaw (n+1)) _ ≤
      ∑ σ ∈ univ.filter (fun σ => z.re ≤ ‖X n σ-z‖), probability (1/10) σ
    rw [show (prob (tenthLaw (n+1)) fun σ =>
      principalNorm (fourierMatrix (n+1)) (selected σ) ≤ b) = _ from prob_eq_weighted _]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    swap
    · intro σ _ _
      exact FourierBernoulliTraceConvergence.prob_nonneg (by norm_num) (by norm_num) σ
    intro σ hσ
    simp only [mem_filter,mem_univ,true_and] at hσ ⊢
    have hn : (X n σ).re ≤ 0 :=
      trace_nonpos_of_principal_le _ (fourierMatrix_unitary _) _ h0 hσ _
    change z.re ≤ ‖X n σ-z‖
    calc
      _ ≤ (z-X n σ).re := by rw [Complex.sub_re]; linarith
      _ ≤ ‖z-X n σ‖ := Complex.re_le_norm _
      _ = _ := norm_sub_rev _ _
  · have empty (n : ℕ) : (fun σ => principalNorm (fourierMatrix (n+1)) (selected σ) ≤ b) =
        fun _ => False := by
      funext σ
      apply propext
      simp only [iff_false]
      exact fun h => h0 ((norm_nonneg _).trans h)
    have hz (n : ℕ) : prob (tenthLaw (n+1)) (fun σ =>
        principalNorm (fourierMatrix (n+1)) (selected σ) ≤ b) = 0 := by
      rw [empty n]
      simp [prob,flag]
    simp only [hz,tendsto_const_nhds]

end FourierTenPercentLower

end

end Papers.fourier_ten_percent
