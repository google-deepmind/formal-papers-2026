/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSignalColumnTrace
public import Papers.arxiv_2612_50207.RestorationBandwidth
import Mathlib.Tactic

/-! # Transferring the bulk trace at the fitted root to the trace of the full fit -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- At a common fitted root, joint convergence of the two bulk traces gives convergence
of the two full trace matrices. A common bound on the sample Gram norms suffices.
The comparison uses the original sample divisor for the full and reduced views. -/
theorem fittedTraceMatrix_tendsTo_of_bulk (P : ∀ n, Measure (Ω n))
    (Z : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ)
    (A : ∀ n, Matrix (Fin (p n+1)) (Fin (p n+1)) ℝ)
    (B : ∀ n, Matrix (Fin (q n+1)) (Fin (q n+1)) ℝ)
    (hA : ∀ n, (A n)ᵀ*A n=1) (hB : ∀ n, (B n)ᵀ*B n=1)
    (x y η : ℕ → ℝ) {ℓ C : ℝ} (hℓ : 0 < ℓ)
    (hpen : ∀ᶠ n in atTop, ℓ ≤ x n ∧ ℓ ≤ y n)
    (hη : ∀ᶠ n in atTop, 0 < η n)
    (hscale : Tendsto (fun n : ℕ ↦ 1/((n:ℝ)*η n)) atTop (𝓝 0))
    (hgram : Tendsto (fun n ↦ P n {ω | ∃ c, C < ‖empiricalGram (Z c n ω)‖}) atTop (𝓝 0))
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let S := fun c n (ω : Ω n) ↦ empiricalGram (Z c n ω)
    let K := fun c n (ω : Ω n) ↦ empiricalGram (bulkRows (Z c n ω * frame (A n) (B n)))
    let first := fun n ↦ (⟨0,by simp⟩ : Fin (Fintype.card (J n)))
    let t := fun c n (ω : Ω n) ↦ selectedRidgeRoot (x n) (y n) (first n) (S c n ω)
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    (∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c,
        δ ≤ ‖smoothedRidgeTrace n (K c n ω) (x n) (y n) (η n) (t c n ω)-M‖}) atTop (𝓝 0)) →
    ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c,
      δ ≤ ‖smoothedRidgeTraceMatrix n (S c n ω) (dim n) (x n) (y n) (η n)-M‖}) atTop (𝓝 0) := by
  intro S K first t dim hbulk δ hδ
  have hn := hscale.const_mul (8*C/ℓ)
  rw [mul_zero] at hn
  have hsum := hgram.add (hbulk (δ/2) (half_pos hδ))
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hpen, hη, hn.eventually_lt_const (half_pos hδ)] with n hp hηn hsmall
  let bad := {ω : Ω n | ∃ c, C < ‖S c n ω‖}
  let err := {ω : Ω n | ∃ c, δ/2 ≤ ‖smoothedRidgeTrace n (K c n ω) (x n) (y n) (η n) (t c n ω)-M‖}
  apply (measure_mono (t := bad ∪ err) ?_).trans (measure_union_le _ _)
  rintro ω ⟨c,hc⟩
  by_contra hout
  have hs : ‖S c n ω‖ ≤ C := le_of_not_gt (fun h ↦ hout (Or.inl ⟨c,h⟩))
  have he : ‖smoothedRidgeTrace n (K c n ω) (x n) (y n) (η n) (t c n ω)-M‖ < δ/2 :=
    lt_of_not_ge (fun h ↦ hout (Or.inr ⟨c,h⟩))
  let full := smoothedRidgeTrace n (S c n ω) (x n) (y n) (η n) (t c n ω)
  let bulk := smoothedRidgeTrace n (K c n ω) (x n) (y n) (η n) (t c n ω)
  have hdiff : ‖full-bulk‖ ≤ 8*‖S c n ω‖/(n*ℓ*η n) :=
    signalColumnTraceError_le (Z c n ω) (A n) (B n) (hA n) (hB n) hℓ hp.1 hp.2 hηn (t c n ω)
  have hbound : ‖full-bulk‖ < δ/2 := by
    apply lt_of_le_of_lt (hdiff.trans ?_) hsmall
    calc _ ≤ 8*C/(n*ℓ*η n) := by gcongr
         _ = _ := by ring
  rw [smoothedRidgeTraceMatrix_eq_at_leadingRoot n _ (empiricalGram_posSemidef _).isHermitian] at hc
  change δ ≤ ‖full-M‖ at hc
  have triangle := dist_triangle full bulk M
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at triangle
  change ‖bulk-M‖ < δ/2 at he
  linarith only [hc, he, triangle, hbound]

end Papers.arxiv_2612_50207.SphericalDesign
