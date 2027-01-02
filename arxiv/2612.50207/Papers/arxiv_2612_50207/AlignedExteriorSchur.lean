/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianNoiseEdgeFromGOE
import Mathlib.Tactic

/-! # Exterior Schur convergence in coordinates aligned with the signal -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "X" n => Fin (p n + 1)
local notation "Y" n => Fin (q n + 1)
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)
local notation "K" n => Fin (p n) ⊕ Fin (q n)

/-- A single pair of deterministic signal frames gives the exterior Schur limit
for both choices of centering, all positive penalties, and every exterior point. -/
theorem gaussian_paired_aligned_exterior_schur_of_fanSunWang
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (X n)) (v : ∀ n, EuclideanSpace ℝ (Y n))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ (A : ∀ n, Matrix (X n) (X n) ℝ) (B : ∀ n, Matrix (Y n) (Y n) ℝ),
      (∀ n, (A n)ᵀ * A n = 1) ∧ (∀ n, (B n)ᵀ * B n = 1) ∧
      (∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1) ∧ (∀ n, (B n)ᵀ *ᵥ v n = Pi.single 0 1) ∧
      ∀ {g k x y : ℝ}, 0 < g → 0 < k → 0 < x → 0 < y →
        Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
        Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
        ∀ t > (candidateEdgeValues g k (x,y)).1, ∀ c : Bool,
          let z := exteriorTracePair g k x y t
          let b := -ρ * exteriorScalarInverse g k (x,y) t / (z.1*z.2)
          HasExteriorSchurLimit P (fun n ↦ ccaAnalysisRows (R n) (μ n) c)
            (fun n ↦ frame (A n) (B n)) (fun n ↦ order (p n) (q n)) x y t !![g/z.1,b; b,k/z.2] := by
  classical
  have each (n : ℕ) : ∃ (A : Matrix (X n) (X n) ℝ) (B : Matrix (Y n) (Y n) ℝ)
      (W : ∀ c : Bool, Ω n → Matrix (Fin (bulkRowCount c n)) (K n) ℝ),
      Aᵀ * A = 1 ∧ Bᵀ * B = 1 ∧ Aᵀ *ᵥ u n = Pi.single 0 1 ∧ Bᵀ *ᵥ v n = Pi.single 0 1 ∧
      ∀ c, 0 < n → ∃ H : RestoredPencil (bulkRowCount c n) (P n)
        (ccaAnalysisRows (R n) (μ n) c) (frame A B) ρ, H.noise = W c := by
    cases n with
    | zero =>
      obtain ⟨A,hA,ha⟩ := exists_frame (u 0) (hu 0)
      obtain ⟨B,hB,hb⟩ := exists_frame (v 0) (hv 0)
      exact ⟨A,B,fun _ ↦ 0,hA,hB,ha,hb,fun _ hn ↦ (Nat.lt_irrefl 0 hn).elim⟩
    | succ m =>
      obtain ⟨A,B,hA,hB,ha,hb,⟨H₀⟩,⟨H₁⟩⟩ := gaussian_empirical_restoration_both
        (P (m+1)) (R (m+1)) (μ (m+1)) (u (m+1)) (v (m+1)) (hu _) (hv _)
        ρ hρ (hi _) (hl _)
      let W (c : Bool) : Ω (m+1) → Matrix (Fin (bulkRowCount c (m+1))) (K (m+1)) ℝ :=
        match c with
        | false => H₀.noise
        | true => H₁.noise
      refine ⟨A,B,W,hA,hB,ha,hb,?_⟩
      rintro (_ | _) _
      · exact ⟨H₀,rfl⟩
      · exact ⟨H₁,rfl⟩
  choose A B W hA hB ha hb hrest using each
  let D : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ :=
    ⟨fun n ↦ frame (A n) (B n),
      fun n ↦ by simp [frame, fromBlocks_transpose, fromBlocks_multiply, hA n, hB n],
      fun c n ↦ W n c, fun c n hn ↦ hrest n c hn⟩
  refine ⟨A,B,hA,hB,ha,hb,?_⟩
  intro g k x y hg hk hx hy hp hq t ht c z b
  let e := (candidateEdgeValues g k (x,y)).1
  have he₁ : e < 1 := (candidateEdge_le_gaussianNoiseBound hg hk hx hy).trans_lt
    (sub_lt_self _ (D.noise_margin_at_one hg hk hx hy hp hq).1)
  let η := (min t 1 - e)/2
  have hm : e < min t 1 := lt_min ht he₁
  have hη : 0 < η := half_pos (sub_pos.mpr hm)
  let δ := 1-(e+η)
  have hcut : e+η < min t 1 := by dsimp only [η]; linarith only [hm]
  have hδ : 0 < δ := sub_pos.mpr (hcut.trans_le (min_le_right ..))
  have htδ : 1-δ < t := by dsimp only [δ]; linarith only [hcut.trans_le (min_le_left t 1)]
  have hstandard := ((hFSW.ambientTranslatedLimits hg hk).shiftedPencilMoments
    (x := x) (y := y) hg hk).upperEdge hg hk hx hy
  have htail := D.noise_edge_of_standard hg hk hx hy hp hq hstandard c η hη
  have hgap : Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y 1 δ (D.noise c n ω)}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hbad hgood
    apply hbad
    intro j
    have hj := hgood j
    change _ + δ ≤ 1
    dsimp only [δ, e]
    linarith only [hj]
  have hentry := D.effective_trace_of_noise_margin hg hk hx hy hp hq c hδ hgap htδ ht
  rw [← exteriorSchur_eq hg hk hx hy ht ρ]
  apply D.schur_limit_of_bulk_limits hρ.le hg hk hx hy hp hq c (sub_pos.mpr htδ)
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hbad hgood
    apply hbad
    intro j
    have hj := hgood j
    linarith
  · intro i j ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hentry i j ε hε)
      (fun _ ↦ zero_le) (fun _ ↦ measure_mono fun _ hw ↦ hw.2)

end Papers.arxiv_2612_50207.SphericalDesign
