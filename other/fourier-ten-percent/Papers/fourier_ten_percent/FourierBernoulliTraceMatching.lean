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

public import Papers.fourier_ten_percent.FourierBinaryTraceAlgebra
public import Papers.fourier_ten_percent.FourierBernoulliTraceConvergence

/-! All two-projection word traces of one Bernoulli Fourier selector converge in mean absolute
error to those of the explicit matching model. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierBernoulliTraceMatching
open Matrix RandomDenseCompression FourierCyclicTraceMoment FourierBernoulliTraceMoment
  FourierBernoulliTraceConvergence FourierBinaryTraceAlgebra FourierAnalyticSubordination
open scoped Matrix
variable {I : Type*} [Fintype I]

open Classical in
private def evenTrace (F : Matrix I I ℂ) (ρ : ℝ) (σ : I → Bool) (b : Bool) (k : ℕ) :=
  normalizedTrace ((cen F ρ σ b * cen F ρ σ (!b))^(k+1))
open Classical in
private def oddTrace (F : Matrix I I ℂ) (ρ : ℝ) (σ : I → Bool) (b : Bool) (k : ℕ) :=
  normalizedTrace (cen F ρ σ b * (cen F ρ σ (!b) * cen F ρ σ b)^k)

open Classical in
/-- The normalized trace of an ordered word in the coordinate and conjugate projections. -/
@[expose] def finiteWordTrace (F : Matrix I I ℂ) (σ : I → Bool) (w : List Bool) :=
  normalizedTrace ((w.map (raw F σ)).prod)
open Classical in
/-- The normalized trace of a word in the two centered projections. -/
def centeredTrace (F : Matrix I I ℂ) (ρ : ℝ) (σ : I → Bool) (w : List Bool) :=
  normalizedTrace ((w.map (cen F ρ σ)).prod)

private abbrev U (n : ℕ) := fourierMatrix (n+1)

open Classical in
private def unitaryM (F : Matrix I I ℂ) := F ∈ unitary (Matrix I I ℂ)
private theorem goodU (n : ℕ) : unitaryM (U n) := by
  have h := fourierMatrix_unitary (n+1)
  rw [show ZMod.decidableEq (n+1) = (fun i j : Index n => Classical.propDecidable (i=j))
      from Subsingleton.elim _ _] at h
  exact h

private theorem odd_zero (F : Matrix I I ℂ) (hF : unitaryM F) (ρ : ℝ) (σ : I → Bool) (b : Bool) :
    oddTrace F ρ σ b 0 = normalizedTrace (diagCentered ρ σ) := by
  simp only [oddTrace,pow_zero,mul_one]
  exact first_traces F hF ρ σ b

private theorem odd_next (F : Matrix I I ℂ) (hF : unitaryM F) (ρ : ℝ) (σ : I → Bool)
    (b : Bool) (k : ℕ) :
    oddTrace F ρ σ b (k+1) = (1-2*ρ) • evenTrace F ρ σ b k + (ρ*(1-ρ)) • oddTrace F ρ σ (!b) k := by
  simpa only [oddTrace,evenTrace,Bool.not_not] using odd_recurrence F hF ρ σ b k

open Classical in
private theorem centered_even (F : Matrix I I ℂ) (ρ : ℝ) (σ : I → Bool) (b : Bool) (k : ℕ) :
    centeredTrace F ρ σ (FourierAlternatingBinary.alternating b (2*(k+1))) = evenTrace F ρ σ b k :=
  congrArg normalizedTrace (FourierAlternatingBinary.alternating_even (cen F ρ σ) b (k+1))

open Classical in
private theorem centered_odd (F : Matrix I I ℂ) (ρ : ℝ) (σ : I → Bool) (b : Bool) (k : ℕ) :
    centeredTrace F ρ σ (FourierAlternatingBinary.alternating b (2*k+1)) = oddTrace F ρ σ b k :=
  congrArg normalizedTrace (FourierAlternatingBinary.alternating_odd (cen F ρ σ) b k)

private theorem even_conv (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (b : Bool) (k : ℕ) :
    Converges ρ (fun n σ => evenTrace (U n) ρ σ b k) 0 := by
  have eq (n : ℕ) (σ : Sample n) : evenTrace (U n) ρ σ b k =
      normalizedTrace (centeredPair (U n) ρ σ ^ (k+1)) := by
    rw [show ZMod.decidableEq (n+1) = (fun i j : Index n => Classical.propDecidable (i=j))
        from Subsingleton.elim _ _]
    cases b
    · rfl
    · exact normalizedTrace_swap (cen (U n) ρ σ false) (cen (U n) ρ σ true) k
  simp_rw [eq]
  exact cyclic_converges ρ lo hi k

private theorem odd_conv (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (b : Bool) (k : ℕ) :
    Converges ρ (fun n σ => oddTrace (U n) ρ σ b k) 0 := by
  induction k generalizing b with
  | zero =>
    have he (n : ℕ) (σ : Sample n) := odd_zero (U n) (goodU n) ρ σ b
    simp_rw [he]
    exact single_converges ρ lo hi
  | succ k ih =>
    have he (n : ℕ) (σ : Sample n) := odd_next (U n) (goodU n) ρ σ b k
    simp_rw [he]
    simpa using Converges.add lo hi ((even_conv ρ lo hi b k).smul (1-2*ρ))
      ((ih (!b)).smul (ρ*(1-ρ)))

/-- Every nonempty reduced centered word of the actual two selected projections has normalized
trace converging in mean absolute value to zero. -/
theorem reduced_centered_converges (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (w : List Bool) (hc : w.IsChain (· ≠ ·)) (hne : w ≠ []) :
    Converges ρ (fun n σ => centeredTrace (fourierMatrix (n+1)) ρ σ w) 0 := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons b w =>
    rw [FourierAlternatingBinary.alternating_of_chain b w hc]
    by_cases h : (w.length+1)%2 = 0
    · let k := (w.length+1)/2-1
      have hl : w.length+1 = 2*(k+1) := by dsimp [k]; omega
      rw [hl]
      simp_rw [centered_even]; exact even_conv ρ lo hi _ _
    · let k := (w.length+1)/2
      have hl : w.length+1 = 2*k+1 := by dsimp [k]; omega
      rw [hl]
      simp_rw [centered_odd]; exact odd_conv ρ lo hi _ _

private def vacuumL : (Vertices →L[ℂ] Vertices) →ₗ[ℝ] ℂ where
  toFun := vacuumMean
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem matching_idem (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) (b : Bool) :
    matchingProjection s t h b * matchingProjection s t h b = matchingProjection s t h b := by
  have he (m : Matching) : m.projection * m.projection = m.projection := by
    let L := m.inclusion.toContinuousLinearMap
    have hinv := L.norm_map_iff_adjoint_comp_self.mp m.inclusion.norm_map
    ext x
    change L ((ContinuousLinearMap.adjoint L) (L ((ContinuousLinearMap.adjoint L) x))) =
      L ((ContinuousLinearMap.adjoint L) x)
    change L (((ContinuousLinearMap.adjoint L).comp L) ((ContinuousLinearMap.adjoint L) x)) = _
    rw [hinv]; rfl
  cases b <;> apply he

private abbrev Label := FourierCenteredWords.Label Bool Unit
private abbrev Term := FourierCenteredWords.Term Bool Unit
private def tags (w : List Bool) : List Label := w.map (fun b => (b,()))
open FourierCenteredWords (map_evaluate)

private theorem expanded {A : Type*} [Ring A] [Algebra ℝ A] (L : A →ₗ[ℝ] ℂ) (P : Bool → A)
    (idem : ∀ b, P b * P b = P b) (ρ : ℝ) (w : List Bool) :
    L ((w.map P).prod) =
      ((FourierCenteredWords.reduction (fun _ : Label => ρ) (tags w)).map
        (fun z : Term => z.1 • L
            (((z.2.map Prod.fst).map (fun b => P b - ρ • (1:A))).prod))).sum := by
  let Q := fun i : Label => P i.1
  have hQ (i j : Label) (hij : i.1 = j.1) : Q i * Q j = (if i=j then 1 else 0 : ℝ) • Q i := by
    have he : i=j := Prod.ext hij (Subsingleton.elim _ _)
    subst j; simpa [Q] using idem i.1
  have he := FourierCenteredWords.reduction_evaluates (fun _ : Label => ρ) Q hQ (tags w)
  have hv := congrArg L he
  rw [map_evaluate] at hv
  have centered_eq : FourierCenteredWords.centered (fun _ : Label => ρ) Q =
      fun i => P i.1 - ρ • (1 : A) := by
    funext i
    rfl
  simpa [FourierCenteredWords.evaluate, centered_eq, tags, List.map_map, Q, Function.comp_def]
    using hv.symm

open Classical in
private theorem expand_finite (F : Matrix I I ℂ) (hF : unitaryM F) (ρ : ℝ)
    (σ : I → Bool) (w : List Bool) :
    finiteWordTrace F σ w = ((FourierCenteredWords.reduction (fun _ : Label => ρ) (tags w)).map
      (fun z => z.1 • centeredTrace F ρ σ (z.2.map Prod.fst))).sum :=
  expanded traceL _ (raw_idempotent F hF σ) ρ w

/-- For every raw word, the actual normalized trace converges in L¹ to the explicit matching
vacuum state. The two factors use the same Bernoulli selector. -/
theorem raw_word_converges (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (s t : ℝ) (hst : s ^ 2 + t ^ 2 = 1) (hs : s ^ 2 = ρ) (w : List Bool) :
    Converges ρ (fun n σ => finiteWordTrace (fourierMatrix (n+1)) σ w)
      (vacuumMean ((w.map (matchingProjection s t hst)).prod)) := by
  let model := matchingProjection s t hst
  let cm (v : List Bool) :=
      vacuumMean ((v.map (fun b => model b - ρ • (1:Vertices →L[ℂ] Vertices))).prod)
  have hc (v : List Label) (hr : FourierCenteredWords.Reduced v) :
      Converges ρ (fun n σ => centeredTrace (U n) ρ σ (v.map Prod.fst)) (cm (v.map Prod.fst)) := by
    have hchain : (v.map Prod.fst).IsChain (· ≠ ·) := by
      simpa only [FourierCenteredWords.Reduced, List.isChain_map] using hr
    by_cases hv : v.map Prod.fst = []
    · simp only [hv,centeredTrace,List.map_nil,List.prod_nil,normalizedTrace_one]
      have hcm : cm [] = 1 := by simp [cm,vacuumMean,evenVertex]
      rw [hcm]; exact Converges.const _ _
    · have hm := matching_centered_word_zero s t hst _ hchain hv
      rw [hs] at hm
      rw [show cm (v.map Prod.fst) = 0 from hm]
      exact reduced_centered_converges _ lo hi _ hchain hv
  let ts := FourierCenteredWords.reduction (fun _ : Label => ρ) (tags w)
  have hlist (l : List Term) (hr : ∀ z ∈ l, FourierCenteredWords.Reduced z.2) :
      Converges ρ
          (fun n σ => (l.map (fun z => z.1 • centeredTrace (U n) ρ σ (z.2.map Prod.fst))).sum)
        ((l.map (fun z => z.1 • cm (z.2.map Prod.fst))).sum) := by
    induction l with
    | nil => simpa using Converges.const ρ 0
    | cons z l ih =>
      simp only [List.map_cons,List.sum_cons]
      apply Converges.add lo hi ((hc _ (hr _ List.mem_cons_self)).smul z.1)
      exact ih (fun z hz => hr _ (List.mem_cons_of_mem _ hz))
  have hlim := hlist ts (fun z hz => (FourierCenteredWords.reduction_reduced _ _ z hz).1)
  have hf (n : ℕ) (σ : Sample n) : finiteWordTrace (U n) σ w =
      (ts.map (fun z => z.1 • centeredTrace (U n) ρ σ (z.2.map Prod.fst))).sum :=
    expand_finite (U n) (goodU n) ρ σ w
  have hm : vacuumMean ((w.map model).prod) = (ts.map (fun z => z.1 • cm (z.2.map Prod.fst))).sum :=
    expanded vacuumL model (matching_idem s t hst) ρ w
  change Converges ρ _ (vacuumMean ((w.map model).prod))
  simp_rw [hf,hm]
  exact hlim

end FourierBernoulliTraceMatching

end

end Papers.fourier_ten_percent
