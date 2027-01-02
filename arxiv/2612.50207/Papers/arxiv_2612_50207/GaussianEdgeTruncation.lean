/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianLocalPencilCount
public import Papers.arxiv_2612_50207.SelectedEdgeTruncation
public import Papers.arxiv_2612_50207.EdgeTruncationBandwidth
import Mathlib.Tactic

/-! # Gaussian edge truncation for known means and sample centering (Proposition C.2) -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory ProbabilityTheory Set SphericalDesign
open scoped Topology

/-- Under the marginal edge and averaged local law estimates for the two conventions,
one event gives the edge truncation bound for both. Each fit uses its own leading root.
The bound holds for every evaluation level above that root and every ordered ridge
eigenbasis. Only the eventual values of the bandwidth affect the conclusion. -/
theorem gaussian_edgeTruncation_highProbability
    {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n)))
    (T : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (q n)))
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 1) (P n))
    (hp : ∀ n, 0 < p n) {γ x₀ y₀ a : ℝ} (hγ : 0 < γ)
    (hγn : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 γ))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (ha : 0 < a)
    (e : Bool → ∀ n, Ω n → ℝ) (L : Bool → ∀ n, Ω n → ℝ → ℝ)
    (m₀ : Bool → ∀ n, Ω n → ℝ → ℂ) (G : Bool → ∀ n, Set (Ω n))
    (hG : ∀ c, Tendsto (fun n ↦ (P n).real (G c n)ᶜ) atTop (𝓝 0))
    {R₀ A : ℝ} (hR₀ : 0 < R₀) (hA : 0 ≤ A) :
    let d := fun n : ℕ ↦ (n:ℝ)^(-(2/3:ℝ))
    let C := x₀+1 + (1+(a^2)⁻¹)*(gaussianDesignBound (γ+1) 1)^2
    let X := fun c n (ω : Ω n) ↦ ccaAnalysisRows (R n) 0 c ω
    let Y := fun c n (ω : Ω n) ↦ ccaAnalysisRows (T n) 0 c ω
    let err := fun c n ω t ↦
      signedSampleSchurMinEigenvalue n (X c n ω) (Y c n ω) (x n) (y n) (hp n) t - L c n ω t
    (∀ c, ∀ᶠ n in atTop, ∀ ω ∈ G c n,
      a+R₀ ≤ e c n ω ∧ L c n ω (e c n ω-d n) ≤ 0 ∧ 0 ≤ L c n ω (e c n ω+d n)) →
    (∀ c, IsBoundedInProbabilityAtRate P
      (fun n ↦ (G c n).indicator (fun ω ↦ err c n ω (e c n ω-d n))) d) →
    (∀ c, IsBoundedInProbabilityAtRate P
      (fun n ↦ (G c n).indicator (fun ω ↦ err c n ω (e c n ω+d n))) d) →
    (∀ c, ∀ᶠ n : ℕ in atTop, ∀ ω ∈ G c n, ∀ w : ℝ, d n ≤ w → w ≤ C*R₀ →
      (m₀ c n ω w).im ≤ A*Real.sqrt w) →
    (∀ c, HasAveragedLocalLawOn P (G c)
      (fun n ω w ↦ signedSampleSchurNormalizedTrace n (X c n ω) (Y c n ω) (x n) (y n) (e c n ω) w)
      (m₀ c) (1/3) (C*R₀)) →
    ∀ {η : ℕ → ℝ} {ε : ℝ}, EdgeTruncationBandwidth η ε → ∀ {τ : ℝ}, 0 < τ → τ < R₀/8 →
    let S := fun c n (ω : Ω n) ↦ bulkGram n (fromCols (X c n ω) (Y c n ω))
    let dim := fun n : ℕ ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    let K := 2*(γ+1)*A*C*Real.sqrt C
    let bound := fun n : ℕ ↦ 64*K*Real.sqrt τ + 3*((n:ℝ)^(ε-1)/η n)
    let good := fun n (b : ℝ) ↦ {ω : Ω n | ∀ c : Bool,
      HasUniformEdgeTruncation n (S c n ω) (x n) (y n) (dim n) τ (η n) b}
    Tendsto (fun n ↦ (P n).real (good n (bound n))ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real (good n (bound n))) atTop (𝓝 1) ∧
      ∀ b > 64*K*Real.sqrt τ, Tendsto (fun n ↦ (P n).real (good n b)) atTop (𝓝 1) := by
  intro d C X Y err hshape hminus hplus hsqrt hlaw η ε hη τ hτ hτR S dim K bound good
  let admissible := fun n ↦ 0 < η n ∧ η n ≤ R₀
  let η' := fun n ↦ if admissible n then η n else R₀
  have pos (n : ℕ) : 0 < η' n := by
    dsimp only [η']
    split_ifs with h
    · exact h.1
    · exact hR₀
  have cap (n : ℕ) : η' n ≤ R₀ := by
    dsimp only [η']
    split_ifs with h
    · exact h.2
    · exact le_rfl
  have heq : η' =ᶠ[atTop] η := by
    filter_upwards [hη.eventually_pos, hη.tendsto_zero.eventually_lt_const hR₀] with n hn hcap
    simp only [η', show admissible n from ⟨hn, hcap.le⟩, ↓reduceIte]
  have hband : Tendsto (fun n ↦ d n / η' n) atTop (𝓝 0) :=
    hη.confinement.congr' (heq.symm.mono fun n h ↦ congrArg (d n / ·) h)
  let count := fun c n ↦ {ω : Ω n | HasLocalEdgeCount n
    (fun i ↦ selectedRidgeRoot (x n) (y n) i (S c n ω))
    (selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S c n ω)) (η' n) R₀ 2 K ((n:ℝ)^ε)}
  have hcount (c : Bool) : Tendsto (fun n ↦ (P n).real (count c n)ᶜ) atTop (𝓝 0) :=
    (gaussian_localPencilCount_highProbability P R hi hl c (Y c) hp hγ hγn x y hx hy hx₀ hy₀
      ha (e c) (L c) (m₀ c) (G c) (hG c) pos cap hA hη.exponent_pos hband
      (hshape c) (hminus c) (hplus c) (hsqrt c) (hlaw c)).2.2.1
  have hK : 0 ≤ K := by dsimp only [K, C]; positivity
  have hfail : Tendsto (fun n ↦ (P n).real (good n (bound n))ᶜ) atTop (𝓝 0) := by
    have hsum := (hcount false).add (hcount true)
    rw [add_zero] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ), heq, hη.tendsto_zero.eventually_lt_const hτ,
      hx.eventually_const_lt hx₀, hy.eventually_const_lt hy₀] with n hn hηn hsmall hxn hyn
    apply (measureReal_mono (μ := P n)
      (s₂ := (count false n)ᶜ ∪ (count true n)ᶜ) ?_ (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
    intro ω hω
    by_contra outside
    apply hω
    intro c
    have hboth : ω ∈ count c n := by
      cases c
      · exact not_not.mp fun h ↦ outside (Or.inl h)
      · exact not_not.mp fun h ↦ outside (Or.inr h)
    have hS : (S c n ω).PosSemidef := by
      simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_conjTranspose_mul_self (fromCols (X c n ω) (Y c n ω))).smul
          (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
    have hlocal := hboth
    change HasLocalEdgeCount n _ _ (η' n) R₀ 2 K ((n:ℝ)^ε) at hlocal
    rw [hηn] at hlocal
    exact uniformEdgeTruncation_of_selectedLocalEdgeCount n (S c n ω) (x n) (y n) (dim n) hn
      hS hxn hyn (hηn ▸ pos n) hsmall.le hτR hK hlocal
  have hgood := probReal_tendsto_one_of_failure P (fun n ↦ good n (bound n)) hfail
  refine ⟨hfail, hgood, ?_⟩
  intro b hb
  have hlim : Tendsto bound atTop (𝓝 (64*K*Real.sqrt τ)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := 64*K*Real.sqrt τ)).add (hη.remainder.const_mul 3)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood tendsto_const_nhds _
    (.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hlim.eventually_lt_const hb] with n hsmall
  exact measureReal_mono (fun ω (hω : ω ∈ good n (bound n)) ↦
    show ω ∈ good n b from fun c ↦ (hω c).mono hsmall.le)

end Papers.arxiv_2612_50207
