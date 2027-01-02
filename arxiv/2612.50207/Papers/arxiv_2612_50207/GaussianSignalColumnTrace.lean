/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignalColumnRestoration
public import Papers.arxiv_2612_50207.SignalColumnTraceIdentity
public import Papers.arxiv_2612_50207.SignalFrameTrace
public import Papers.arxiv_2612_50207.SeparatedScoreControls
public import Papers.arxiv_2612_50207.EdgeConfinementRate
import Mathlib.Tactic

/-! # The trace error from restoring the signal columns for the two centered samples -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

/-- The change in the real smoothed trace when the first coordinate in each rotated
view is restored. Both Grams are computed from the same rows with divisor n. -/
noncomputable def signalColumnTraceError {p q n : ℕ}
    (Z : Matrix (Fin n) (Fin (p+1) ⊕ Fin (q+1)) ℝ)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (x y η t : ℝ) : ℝ :=
  ‖smoothedRidgeTrace n (empiricalGram Z) x y η t -
    smoothedRidgeTrace n (empiricalGram (bulkRows (Z * frame A B))) x y η t‖

/-- The real trace bound in an arbitrary pair of orthogonal coordinate frames. The
full trace is evaluated on the original data and the bulk trace on the retained data. -/
theorem signalColumnTraceError_le {p q n : ℕ}
    (Z : Matrix (Fin n) (Fin (p+1) ⊕ Fin (q+1)) ℝ)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (hA : Aᵀ*A=1) (hB : Bᵀ*B=1) {ℓ x y η : ℝ}
    (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hη : 0 < η) (t : ℝ) :
    signalColumnTraceError Z A B x y η t ≤ 8*‖empiricalGram Z‖/(n*ℓ*η) := by
  let U := frame A B
  let S := empiricalGram Z
  let T := Uᵀ*S*U
  let K := empiricalGram (bulkRows (Z*U))
  let z : ℂ := t+η*Complex.I
  let trc {a b : ℕ} (H : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) :=
    complexNormalizedTraceMatrix n (complexRidgePencil H x y z)⁻¹ (H.map Complex.ofReal)
  have hU : Uᵀ*U=1 := by simp [U, frame, fromBlocks_transpose, fromBlocks_multiply, hA, hB]
  have hgram : empiricalGram (Z*U) = T := by
    simp only [T, S, empiricalGram, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hK : T.submatrix (Sum.map Fin.succ Fin.succ) (Sum.map Fin.succ Fin.succ) = K := by
    rw [← hgram]
    rfl
  have hT : T.PosSemidef := hgram ▸ empiricalGram_posSemidef (Z*U)
  have htr : trc T = trc S := complexNormalizedTraceMatrix_frame n S A B hA hB x y z
  have h := (signalColumn_trace_restoration_le n T hT hℓ hx hy hη t).2
  change ‖(trc T-trc (T.submatrix _ _)).map Complex.re‖ ≤ _ at h
  rw [hK, htr, realMatrix_orthogonal_opNorm_eq U S hU] at h
  have hreal : (trc S-trc K).map Complex.re = (trc S).map Complex.re-(trc K).map Complex.re := by
    ext i j
    exact Complex.sub_re ..
  rw [hreal] at h
  have hs : (trc S).map Complex.re = smoothedRidgeTrace n S x y η t :=
    complexNormalizedTraceMatrix_resolvent_re n S (empiricalGram_posSemidef Z)
      (hℓ.trans_le hx) (hℓ.trans_le hy) hη t
  have hk : (trc K).map Complex.re = smoothedRidgeTrace n K x y η t :=
    complexNormalizedTraceMatrix_resolvent_re n K (empiricalGram_posSemidef _)
      (hℓ.trans_le hx) (hℓ.trans_le hy) hη t
  rwa [hs, hk] at h

/-- A single constant controls the full-to-bulk trace error with probability tending
to one, simultaneously for the two centerings, both rotations, every penalty above
the floor, every real level and every positive bandwidth. -/
theorem gaussian_signalColumnTrace_uniform {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1 : ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1 : ℕ):ℝ)/n) atTop (𝓝 k)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ M > (0:ℝ), Tendsto (fun n ↦ P n {ω | ∃ (c : Bool)
      (A : Matrix (Fin (p n+1)) (Fin (p n+1)) ℝ) (B : Matrix (Fin (q n+1)) (Fin (q n+1)) ℝ)
      (x y η t : ℝ), Aᵀ*A=1 ∧ Bᵀ*B=1 ∧ ℓ ≤ x ∧ ℓ ≤ y ∧ 0 < η ∧
        M/((n:ℝ)*η) < signalColumnTraceError (ccaAnalysisRows (R n) (μ n) c ω) A B x y η t})
      atTop (𝓝 0) := by
  obtain ⟨b, hb, hgram⟩ := gaussian_paired_gram_norm_bound P R μ u v hu hv hρ hi hl hg hk hp hq
  refine ⟨8*b/ℓ, by positivity, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgram (fun _ ↦ zero_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨c,A,B,x,y,η,t,hA,hB,hx,hy,hη,hbad⟩
  refine ⟨c, ?_⟩
  by_contra! hn
  have h := signalColumnTraceError_le (ccaAnalysisRows (R n) (μ n) c ω) A B hA hB hℓ hx hy hη t
  apply (not_lt_of_ge (h.trans ?_)) hbad
  calc _ ≤ 8*b/(n*ℓ*η) := by gcongr
       _ = _ := by ring

end Papers.arxiv_2612_50207.SphericalDesign
