/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ConditionalAveragedLocalLaw
public import Papers.arxiv_2612_50207.DyadicSchurCountAtSize
import Mathlib.Tactic

/-! # The dyadic Schur count conditional on the second view -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

/-- Count all first-view Schur eigenvalues in the window, with multiplicity,
at the conditional center computed from the chosen projection of the second view. -/
noncomputable def ridgeHatConditionalSchurCount {n p q : ℕ} (hn : 0<n) (x y : ℝ)
    (hy : 0<y) (c : Bool) (D : Matrix (Fin n) (Fin q) ℝ × Matrix (Fin n) (Fin p) ℝ)
    (w : ℝ) : ℕ :=
  let Y := schurObservationProjection n c * D.1
  let X := schurObservationProjection n c * D.2
  let e := ridgeHatConditionalEdge p hn x y hy Y
  (Finset.univ.filter (fun i ↦ |signedSampleSchurEigenvalue n X Y x y e i| ≤ w)).card

/-- For any fixed window factor C, a common radius and constant give the
N R^{3/2} + N^ε bound on the whole dyadic grid and for both centerings.
The hypotheses about the second view are its two marginal Gram limits. -/
theorem ridgeHatConditionalEdge_dyadic_count (hFJ : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop)
    (hp : ∀ n, 0 < p n) (PY : ∀ n, Measure (Matrix (Fin (N n)) (Fin (q n)) ℝ))
    [∀ n, IsProbabilityMeasure (PY n)]
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hratio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let Y := fun (c : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    (∀ c, TendsToZeroInProbability PY (fun n D ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n D) j) - (1 + Real.sqrt k)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability PY (fun n D ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n D) j) -
        ∫ s, f s ∂(companionMarchenkoPastur k))) →
    ∀ C : ℝ, 0 < C → ∃ R₀ > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hR : ∀ n, η n ≤ R₀) (a ε : ℝ),
      0 < a → 0 < ε → (∀ᶠ n in atTop, (N n:ℝ)^(-1+a) ≤ C*η n) →
      let grid := fun n ↦ EdgeRadiusGrid.dyadic (hη n) (hR n)
      Tendsto (fun n ↦ ((PY n).prod (gaussianDesignLaw (N n) (p n))).real
        {D | ¬ ∀ (c : Bool) (j : Fin ((grid n).steps+1)),
          let R := (grid n).radius j
          (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c D (C*R) : ℝ) ≤
            K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε}) atTop (𝓝 0) := by
  intro Y hmax hweak C hC
  obtain ⟨G,_,hG,hlaw⟩ := ridgeHatConditionalEdge_averagedLocalLaw hFJ hn hN hp PY x y hx hy
    hg hk hx₀ hy₀ hratio hxlim hylim hmax hweak
  obtain ⟨A,hA,W,hW,hWprob⟩ := ridgeHatConditionalEdge_stieltjes_sqrt hn hN hp PY x y hx hy
    hg hk hx₀ hy₀ hratio hxlim hylim hmax hweak
  let P := fun n ↦ (PY n).prod (gaussianDesignLaw (N n) (p n))
  let ref := fun c n D (w : ℝ) ↦ ridgeHatConditionalStieltjes (p n) (hn n) (x n) (y n) (hy n)
    c (Y c n D) ((w:ℂ)*Complex.I)
  let B := fun n ↦ {D | ∀ (c : Bool) (w : ℝ), (N n:ℝ)⁻¹ ≤ w → w ≤ W →
    (ref c n D w).im ≤ A*Real.sqrt w}
  let E : ∀ n, Set (Matrix (Fin (N n)) (Fin (q n)) ℝ × Matrix (Fin (N n)) (Fin (p n)) ℝ) :=
    fun n ↦ Prod.fst ⁻¹' (G n ∩ B n)
  have hB : Tendsto (fun n ↦ (PY n).real (B n)ᶜ) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (PY n) _)).mpr hWprob
  have hE : Tendsto (fun n ↦ (P n).real (E n)ᶜ) atTop (𝓝 0) := by
    have hb := hG.add hB
    rw [zero_add] at hb
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ ↦ measureReal_nonneg)
    intro n
    have hproj : MeasurePreserving Prod.fst (P n) (PY n) := measurePreserving_fst
    apply (ENNReal.toReal_mono (measure_ne_top (PY n) _) (hproj.measure_preimage_le (G n ∩ B n)ᶜ)).trans
    rw [compl_inter]
    apply measureReal_union_le
  let Γ := g+1
  let R₀ := min W 1 / C
  have hCW : C*R₀ = min W 1 := by dsimp [R₀]; field_simp
  refine ⟨R₀, div_pos (lt_min hW zero_lt_one) hC, 2*Γ*A*C*Real.sqrt C, ?_, ?_⟩
  · dsimp [Γ]; positivity
  intro η hη hR a ε ha hε hs grid
  have one (c : Bool) :
      Tendsto (fun n ↦ (P n).real {D | ¬ ∀ j : Fin ((grid n).steps+1),
        let R := (grid n).radius j
        (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c D (C*R) : ℝ) ≤
          (2*Γ*A*C*Real.sqrt C)*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε}) atTop (𝓝 0) := by
    apply signedSampleSchur_dyadic_count_atSize hn hN P
      (fun n D ↦ schurObservationProjection (N n) c * D.2) (fun n D ↦ Y c n D.1) x y
      (fun n D ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n D.1))
      (fun n D ↦ ref c n D.1) E hE hη hR ha hC hA.le (by dsimp [Γ]; positivity) hs _ _ _ hε
    · filter_upwards [hratio.eventually_lt_const (lt_add_one g)] with n h
      exact ⟨hp n, (div_le_iff₀ (Nat.cast_pos.mpr (hn n))).mp h.le⟩
    · exact .of_forall fun n D hD w hw hwr ↦ hD.2 c w
        (by rw [← Real.rpow_neg_one]; exact (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast hn n : (1:ℝ) ≤ N n) (by linarith : (-1:ℝ) ≤ -1+a)).trans hw)
        (hwr.trans (hCW.le.trans (min_le_left ..)))
    · intro d hd f hf
      filter_upwards [hlaw c a ha d hd f hf] with n h w hw hr
      have sub : E n ⊆ Prod.fst ⁻¹' G n := fun _ hD ↦ hD.1
      exact (measureReal_mono (Set.inter_subset_inter_left _ sub)).trans
        (h w hw (hr.trans (hCW.le.trans (min_le_right ..))))
  have hsum := (one false).add (one true)
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg)
  intro n
  apply (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro D hbad
  obtain ⟨c,hc⟩ := not_forall.mp hbad
  cases c with
  | false => exact Or.inl hc
  | true => exact Or.inr hc

end Papers.arxiv_2612_50207
