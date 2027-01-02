/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianCanonicalGramLimits
public import Papers.arxiv_2612_50207.ConditionalDyadicSchurCount
public import Papers.arxiv_2612_50207.LocalCountRadiusRestriction
public import Papers.arxiv_2612_50207.LocalPencilCount
public import Papers.arxiv_2612_50207.FixedOffsetConfinement
public import Papers.arxiv_2612_50207.EdgeTruncationSupremum
public import Papers.arxiv_2612_50207.PowerEdgeBandwidth
public import Papers.arxiv_2612_50207.QuarticEdgeBandwidth
public import Mathlib.Tactic
public import Papers.arxiv_2612_50207.RandomLevelTraceLimit

-- From GaussianTruncationBandwidths
@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Asymptotics
open scoped Topology

/-- Every bandwidth condition in Lemma C.1 holds along any sample sizes tending to infinity. -/
theorem EdgeTruncationBandwidth.along {η : ℕ → ℝ} {ε : ℝ} {N : ℕ → ℕ}
    (h : EdgeTruncationBandwidth η ε) (hN : Tendsto N atTop atTop) :
    (∀ᶠ n in atTop, 0 < η (N n)) ∧
    Tendsto (fun n ↦ η (N n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (N n : ℝ) ^ (-(2/3) : ℝ) / η (N n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (N n : ℝ) ^ (ε-1) / η (N n)) atTop (𝓝 0) :=
  ⟨hN.eventually h.eventually_pos, h.tendsto_zero.comp hN, h.confinement.comp hN,
    h.remainder.comp hN⟩

/-- Power bandwidths also allow exponents above the range of the quartic condition. -/
theorem powerEdgeBandwidth_along {c κ ε : ℝ} {N : ℕ → ℕ}
    (hc : 0 < c) (hκ : 0 < κ) (hκ₂ : κ < 2/3) (hε : 0 < ε) (hεκ : ε < 1-κ)
    (hN : Tendsto N atTop atTop) :
    let η := fun n : ℕ ↦ c * (N n : ℝ) ^ (-κ)
    (∀ᶠ n in atTop, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (N n : ℝ) ^ (-(2/3) : ℝ) / η n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (N n : ℝ) ^ (ε-1) / η n) atTop (𝓝 0) :=
  (EdgeTruncationBandwidth.power hc hκ hκ₂ hε hεκ).along hN

end Papers.arxiv_2612_50207
end

-- From SchurCenterConfinement
@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory Set SphericalDesign
open scoped Topology

/-- If the smallest Schur eigenvalue at e has absolute value at most x h,
the leading ridge root lies within h of e, provided the lower endpoint is positive. -/
theorem signedSampleSchur_leadingRoot_abs_le_of_center {n r p q : ℕ}
    (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ)
    (hp : 0 < p) (dim : 0 < Fintype.card (Fin p ⊕ Fin q)) (hn : 0 < n)
    {x y e h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ h) (he : 0 < e-h)
    (hres : |signedSampleSchurMinEigenvalue n X Y x y hp e| ≤ x*h) :
    |selectedRidgeRoot x y ⟨0,dim⟩ (bulkGram n (fromCols X Y)) - e| ≤ h := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hres
  obtain ⟨ble, bre⟩ := signedSampleSchurMinEigenvalue_bracket_from_inner n X Y hp dim hn hx hy
    (show 0 ≤ (0:ℝ) by rfl) hh he (by simpa only [sub_zero] using hhi)
    (by simpa only [add_zero,sub_zero] using hlo)
  exact abs_le.mpr ⟨by linarith only [ble], by linarith only [bre]⟩

/-- Tightness of the Schur residual at a random center implies confinement of the
selected leading root at the same scale. The scalar shift vanishes at the center on a
high-probability event on which the center is bounded away from zero. The number of
rows and the divisor N are separate, so the reduction also applies to contrast rows. -/
theorem signedSampleSchur_leadingRoot_confinement_at_center
    {p q r : ℕ → ℕ} {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (P i)] (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
    (X : ∀ i, Ω i → Matrix (Fin (r i)) (Fin (p i)) ℝ)
    (Y : ∀ i, Ω i → Matrix (Fin (r i)) (Fin (q i)) ℝ)
    (hp : ∀ i, 0 < p i) (x y : ℕ → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hpen : ∀ᶠ i in atTop, ℓ ≤ x i ∧ 0 < y i)
    (e L : ∀ i, Ω i → ℝ) (G : ∀ i, Set (Ω i))
    (hG : Tendsto (fun i ↦ (P i).real (G i)ᶜ) atTop (𝓝 0)) {a : ℝ} (ha : 0 < a)
    (hshape : ∀ᶠ i in atTop, ∀ ω ∈ G i, a ≤ e i ω ∧ L i ω = 0)
    {d : ℕ → ℝ} (hd : ∀ᶠ i in atTop, 0 ≤ d i) (hdlim : Tendsto d atTop (𝓝 0))
    (hErr : IsBoundedInProbabilityAtRate P (fun i ω ↦
      signedSampleSchurMinEigenvalue (N i) (X i ω) (Y i ω) (x i) (y i) (hp i) (e i ω) -
        L i ω) d) :
    let dim := fun i ↦ (show 0 < Fintype.card (Fin (p i) ⊕ Fin (q i)) by
      have := hp i
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    IsBoundedInProbabilityAtRate P (fun i ω ↦
      selectedRidgeRoot (x i) (y i) ⟨0,dim i⟩ (bulkGram (N i) (fromCols (X i ω) (Y i ω))) -
        e i ω) d := by
  intro dim ε hε
  obtain ⟨K,hK,hprob⟩ := hErr (ε/2) (half_pos hε)
  let M := K/ℓ
  have hM : 0 < M := div_pos hK hℓ
  have hwidth : Tendsto (fun i ↦ M*d i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdlim.const_mul M
  refine ⟨M,hM,?_⟩
  filter_upwards [hpen,hd,hshape,hwidth.eventually_lt_const ha,hprob,
    hG.eventually_lt_const (half_pos hε)] with i hpeni hdi hGi hwi hprob hbad
  let H (ω : Ω i) := signedSampleSchurMinEigenvalue (N i) (X i ω) (Y i ω) (x i) (y i)
    (hp i) (e i ω)
  let s (ω : Ω i) := selectedRidgeRoot (x i) (y i) ⟨0,dim i⟩
    (bulkGram (N i) (fromCols (X i ω) (Y i ω)))
  have hroom : K*d i ≤ x i*(M*d i) := by
    calc K*d i = ℓ*(M*d i) := by dsimp [M]; field_simp [hℓ.ne']
         _ ≤ _ := mul_le_mul_of_nonneg_right hpeni.1 (mul_nonneg hM.le hdi)
  have cover : {ω | M*d i < |s ω-e i ω|} ⊆ (G i)ᶜ ∪ {ω | K*d i < |H ω-L i ω|} := by
    intro ω hω
    by_cases hm : ω ∈ G i
    · right
      by_contra hsmall
      have hs := hGi ω hm
      change ¬ K*d i < |H ω-L i ω| at hsmall
      rw [hs.2,sub_zero] at hsmall
      have hbound := signedSampleSchur_leadingRoot_abs_le_of_center (X i ω) (Y i ω)
        (hp i) (dim i) (hN i) (hℓ.trans_le hpeni.1) hpeni.2 (mul_nonneg hM.le hdi)
        (sub_pos.mpr (hwi.trans_le hs.1)) ((le_of_not_gt hsmall).trans hroom)
      exact (not_lt_of_ge hbound) hω
    · exact Or.inl hm
  exact ((measureReal_mono (μ := P i) cover).trans (measureReal_union_le _ _)).trans
    ((add_le_add hbad.le hprob).trans_eq (add_halves ε))

end Papers.arxiv_2612_50207
end

-- From GaussianSchurCenter
@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter MeasureTheory Matrix Set WithLp
open scoped Topology BoundedContinuousFunction

/-- For either centering convention, the empirical center is bounded away from zero
and is an exact zero of the finite shifted edge, jointly with probability tending to one. -/
theorem canonicalBulk_conditionalSchurCenter_regular_of_standardGram (hGram : StandardGaussianFeatureGramLimits) {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) :
    let Y := fun n ω ↦ schurObservationProjection (N n) c *
      (canonicalBulkViewPair (N n) (p n) (q n) ω).1
    let E := fun n ω ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y n ω)
    ∃ a > (0 : ℝ), Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real
      {ω | ¬ (a ≤ E n ω ∧ finiteShiftedEdge (p n) (x n)
        (ridgeHatSpectrum (hn n) (y n) (hy n) (Y n ω)) (E n ω) = 0)}) atTop (𝓝 0) := by
  classical
  intro Y E
  let P n := gaussianDesignLaw (N n) (q n)
  let obs (c' : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) :=
    schurObservationProjection (N n) c' * D
  let R := fun n (i : Fin (N n)) (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦ toLp 2 (D i)
  have hrows (c' : Bool) n D : ccaAnalysisRows (R n) 0 c' D = obs c' n D :=
    ccaAnalysisRows_zero_eq_schurProjection (R n) c' D
  have hgram := canonicalGaussianGramLimits_of_standard hGram N q hn hN hk hqRatio
  let e := companionConditionalEdge g k x₀ y₀
  have he : 0 < e := (companionConditionalEdge_spec hg hk hx₀ hy₀).1.1
  let edge n D := ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (obs c n D)
  have hlimit : TendsToZeroInProbability P (fun n D ↦ edge n D - e) := by
    have lim := ridgeHatConditionalEdge_tendsTo_companionConditionalEdge P hn R (fun _ ↦ 0)
      y hy hk hy₀ hylim p (.of_forall hp) x hg hpRatio hx₀ hxlim
      (fun c' ↦ by simpa only [hrows] using (hgram c').1)
      (fun c' f ↦ by simpa only [hrows] using (hgram c').2 f) c
    simpa only [hrows] using lim
  have ha : 0 < e / 2 := half_pos he
  refine ⟨e / 2, ha, ?_⟩
  apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ by
    unfold canonicalBulkLaw
    exact measure_ne_top _ _)).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlimit (e / 2) ha)
    (fun _ ↦ zero_le)
  intro n
  let Z := fun ω ↦ (canonicalBulkViewPair (N n) (p n) (q n) ω).1
  have hZ : MeasurePreserving Z (canonicalBulkLaw (N n) (p n) (q n)) (P n) :=
    measurePreserving_fst.comp (canonicalBulkViewPair_measurePreserving (N n) (p n) (q n))
  let bad := {D | e / 2 ≤ |edge n D - e|}
  refine (measure_mono (t := Z ⁻¹' bad) ?_).trans (hZ.measure_preimage_le bad)
  intro ω hbad
  change e / 2 ≤ |E n ω - e|
  by_contra! hclose
  have hlo : e / 2 ≤ E n ω := by linarith [(abs_lt.mp hclose).1]
  let h := ridgeHatSpectrum (hn n) (y n) (hy n) (Y n ω)
  have htop : 0 < ⨆ j, h j := by
    by_contra! hz
    have hz' : E n ω = 0 := finiteConditionalEdge_eq_zero_of_nonpos (p n) (x n) h hz
    exact (ha.trans_le hlo).ne' hz'
  exact hbad ⟨hlo, (finiteConditionalEdge_spec (hn n) (hp n) (x n) (hx n) h
    (ridgeHatSpectrum_nonneg (hn n) (y n) (hy n) (Y n ω)) htop).2.1⟩

end Papers.arxiv_2612_50207.SphericalDesign
end

-- From GaussianRootConfinement
@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory Set
open scoped Topology

/-- In the canonical Gaussian noise model, the leading ridge root differs from
the empirical conditional edge by `O_P(N^(-2/3))`. Both centering conventions use
the original divisor `N`. The signed Fan–Johnstone estimate is an explicit hypothesis. -/
theorem canonicalBulk_leadingRoot_confinement_of_standardGram (hGram : StandardGaussianFeatureGramLimits)
    (hFJ : FanJohnstoneGaussianLeftEdgeEstimate) {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let e := fun n ω ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y n ω)
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    let s := fun n ω ↦ selectedRidgeRoot (x n) (y n) ⟨0, dim n⟩
      (bulkGram (N n) (fromCols (X n ω) (Y n ω)))
    IsBoundedInProbabilityAtRate (fun n ↦ canonicalBulkLaw (N n) (p n) (q n))
      (fun n ω ↦ s n ω - e n ω) (fun n ↦ (N n : ℝ) ^ (-(2/3 : ℝ))) := by
  intro pair X Y e dim s
  let P := fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
  let L := fun n ω ↦ finiteShiftedEdge (p n) (x n)
    (ridgeHatSpectrum (hn n) (y n) (hy n) (Y n ω)) (e n ω)
  let d := fun n ↦ (N n : ℝ) ^ (-(2/3 : ℝ))
  let (n : ℕ) : IsFiniteMeasure (P n) := by
    dsimp only [P, canonicalBulkLaw]
    infer_instance
  obtain ⟨a, ha, hcenter⟩ := canonicalBulk_conditionalSchurCenter_regular_of_standardGram hGram
    hn hN hp x y hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim c
  let G := fun n ↦ {ω | a ≤ e n ω ∧ L n ω = 0}
  have hG : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0) := hcenter
  have hres : IsBoundedInProbabilityAtRate P (fun n ω ↦
      signedSampleSchurMinEigenvalue (N n) (X n ω) (Y n ω) (x n) (y n) (hp n) (e n ω) -
        L n ω) d := by
    simpa only [conditionalSchurOffset, zero_mul, add_zero] using
      canonicalBulk_schurMinEigenvalue_fixedOffset_of_standardGram hGram hFJ hn hN hp x y hx hy hg hk hx₀ hy₀
        hpRatio hqRatio hxlim hylim c 0
  have hpen : ∀ᶠ n in atTop, x₀/2 ≤ x n ∧ 0 < y n :=
    (hxlim.eventually_const_lt (half_lt_self hx₀)).mono fun n h ↦ ⟨h.le, hy n⟩
  have hd : Tendsto d atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3 : ℝ))).comp
      (tendsto_natCast_atTop_atTop.comp hN)
  exact signedSampleSchur_leadingRoot_confinement_at_center P N hn X Y hp x y (half_pos hx₀)
    hpen e L G hG ha (.of_forall fun _ _ h ↦ h)
    (.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg (N n)) _) hd hres

end Papers.arxiv_2612_50207.SphericalDesign
end

-- From GaussianAveragedLocalLaw
@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

/-- Under the independent Gaussian noise model, the dyadic eigenvalue count holds
simultaneously for both centerings. The only random matrix theorem supplied as a
hypothesis is Fan–Johnstone's Gaussian averaged estimate. -/
theorem canonicalBulk_conditionalSchur_dyadic_count_of_standardGram (hGram : StandardGaussianFeatureGramLimits) (hFJ : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (C : ℝ) (hC : 0<C) :
    ∃ R₀ > (0:ℝ), ∃ K > (0:ℝ), ∀ (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hR : ∀ n, η n ≤ R₀)
      (a ε : ℝ), 0 < a → 0 < ε → (∀ᶠ n in atTop, (N n:ℝ)^(-1+a) ≤ C*η n) →
      let grid := fun n ↦ EdgeRadiusGrid.dyadic (hη n) (hR n)
      Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real
        {ω | ¬ ∀ (c : Bool) (j : Fin ((grid n).steps+1)),
          let R := (grid n).radius j
          (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c
            (canonicalBulkViewPair (N n) (p n) (q n) ω) (C*R) : ℝ) ≤
            K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε}) atTop (𝓝 0) := by
  have gram := canonicalGaussianGramLimits_of_standard hGram N q hn hN hk hqRatio
  obtain ⟨R₀,hR,K,hK,hh⟩ := ridgeHatConditionalEdge_dyadic_count hFJ hn hN hp
    (fun n ↦ gaussianDesignLaw (N n) (q n)) x y hx hy hg hk hx₀ hy₀ hpRatio hxlim hylim
    (fun c ↦ (gram c).1) (fun c f ↦ (gram c).2 f) C hC
  refine ⟨R₀,hR,K,hK,?_⟩
  intro η hη hRη a ε ha hε hscale grid
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hh η hη hRη a ε ha hε hscale) (fun _ ↦ measureReal_nonneg)
  intro n
  let bad : Set (Matrix (Fin (N n)) (Fin (q n)) ℝ × Matrix (Fin (N n)) (Fin (p n)) ℝ) :=
    {D | ¬ ∀ (c : Bool) (j : Fin ((grid n).steps+1)),
      let R := (grid n).radius j
      (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c D (C*R) : ℝ) ≤
        K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε}
  exact ENNReal.toReal_mono (measure_ne_top _ bad) ((canonicalBulkViewPair_measurePreserving
    (N n) (p n) (q n)).measure_preimage_le bad)

end Papers.arxiv_2612_50207.SphericalDesign

end

-- From GaussianPencilIncrements
@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-- A bound on the largest eigenvalue of the observation Gram matrix also
bounds the feature Gram matrix with the original divisor. -/
private theorem featureGram_le_of_rowGramMax {r p : ℕ} (hr : 0 < r) (hp : 0 < p)
    (d : ℕ) (X : Matrix (Fin r) (Fin p) ℝ) {M : ℝ}
    (hm : (⨆ i, rowGramSpectrum d X i) ≤ M) :
    (d : ℝ)⁻¹ • (Xᵀ * X) ≤ M • 1 := by
  let A := (d : ℝ)⁻¹ • (Xᵀ * Xᵀᵀ)
  have hA : A.IsHermitian := (rowGram_posSemidef d Xᵀ).isHermitian
  have hupper : A ≤ algebraMap ℝ _ M := by
    apply le_algebraMap_of_spectrum_le _ hA
    intro z hz
    obtain ⟨i,rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hz
    change rowGramSpectrum d Xᵀ i ≤ M
    rw [rowGramSpectrum_iSup_transpose hr hp d X] at hm
    exact (le_ciSup (finite_range _).bddAbove i).trans hm
  simpa only [A, transpose_transpose, Algebra.algebraMap_eq_smul_one] using hupper

/-- With probability tending to one, all Schur increments above a fixed
positive cutoff obey common lower and upper bounds. The same event works
for both centerings and every second-view matrix. -/
theorem canonicalBulk_schur_increment_of_standardGram (hGram : StandardGaussianFeatureGramLimits) {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hy : ∀ n, 0 < y n) {g x₀ a : ℝ} (hg : 0 < g) (hx₀ : 0 < x₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (ha : 0 < a) :
    ∃ C > (0 : ℝ), Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real
      {ω | ∀ (c : Bool) (Y : Matrix (Fin (N n)) (Fin (q n)) ℝ) (u v : ℝ),
        a ≤ u → u ≤ v →
        let X := schurObservationProjection (N n) c * (canonicalBulkViewPair (N n) (p n) (q n) ω).2
        let H := signedSampleSchur (N n) X Y (x n) (y n)
        (x n*(v-u)) • 1 ≤ H v-H u ∧ H v-H u ≤ (C*(v-u)) • 1}ᶜ) atTop (𝓝 0) := by
  let P := fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
  let (n : ℕ) : IsFiniteMeasure (P n) := by
    dsimp only [P, canonicalBulkLaw]
    infer_instance
  let M := (1 + Real.sqrt g)^2 + 1
  let C := x₀ + 1 + (1+(a^2)⁻¹)*M
  let Z := fun n (ω : CanonicalBulkSample (N n) (p n) (q n)) ↦
    (canonicalBulkViewPair (N n) (p n) (q n) ω).2
  let X := fun n c ω ↦ schurObservationProjection (N n) c * Z n ω
  let bad := fun n c ↦ {ω | M < ⨆ j, rowGramSpectrum (N n) (X n c ω) j}
  have hb (c : Bool) : Tendsto (fun n ↦ (P n).real (bad n c)) atTop (𝓝 0) := by
    let S := fun n (D : Matrix (Fin (N n)) (Fin (p n)) ℝ) ↦
      ⨆ j, rowGramSpectrum (N n) (schurObservationProjection (N n) c * D) j
    let T := fun n ↦ {D | 1 ≤ |S n D - (1 + Real.sqrt g)^2|}
    have ht : Tendsto (fun n ↦ gaussianDesignLaw (N n) (p n) (T n)) atTop (𝓝 0) :=
      (canonicalGaussianGramLimits_of_standard hGram N p hn hN hg hpRatio c).1 1 zero_lt_one
    have ht' := (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top _ (T n))).mpr ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ ↦ measureReal_nonneg)
    intro n
    have hZ : MeasurePreserving (Z n) (P n) (gaussianDesignLaw (N n) (p n)) :=
      measurePreserving_snd.comp (canonicalBulkViewPair_measurePreserving (N n) (p n) (q n))
    have sub : bad n c ⊆ Z n ⁻¹' T n := by
      intro ω hω
      change 1 ≤ |S n (Z n ω) - (1 + Real.sqrt g)^2|
      change (1 + Real.sqrt g)^2 + 1 < S n (Z n ω) at hω
      exact (by linarith : 1 ≤ S n (Z n ω) - (1 + Real.sqrt g)^2).trans (le_abs_self _)
    exact ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono sub).trans
      (hZ.measure_preimage_le (T n)))
  refine ⟨C, by dsimp only [C,M]; positivity, ?_⟩
  have hsum := (hb false).add (hb true)
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [hxlim.eventually_lt_const (lt_add_one x₀)] with n hx
  apply (measureReal_mono (μ := P n) (s₂ := bad n false ∪ bad n true) ?_).trans
    (measureReal_union_le _ _)
  intro ω hω
  by_contra hout
  apply hω
  intro c Y u v hu huv
  have hmax : (⨆ j, rowGramSpectrum (N n) (X n c ω) j) ≤ M := by
    apply le_of_not_gt
    intro h
    cases c with
    | false => exact hout (Or.inl h)
    | true => exact hout (Or.inr h)
  have bounds := signedSampleSchur_increment_order (N n) (X n c ω) Y (x n) (hn n)
    (hy n) ha (featureGram_le_of_rowGramMax (hn n) (hp n) (N n) _ hmax) hu huv
  refine ⟨bounds.1, bounds.2.trans ?_⟩
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  exact mul_le_mul_of_nonneg_right (add_le_add_left hx.le _) (sub_nonneg.mpr huv)

end Papers.arxiv_2612_50207.SphericalDesign
end

-- From GaussianSchurWindows
@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory Set
open scoped Topology

/-- The Schur count at the empirical center holds at every radius between the
bandwidth and a fixed upper radius. The bandwidth may exceed that radius for
finitely many sample sizes. -/
theorem canonicalBulk_schurCount_uniformRadii_of_standardGram (hGram : StandardGaussianFeatureGramLimits) (hFJ : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (C : ℝ) (hC : 0<C) :
    ∃ R₀ > (0:ℝ), ∃ K > (0:ℝ), ∀ (η : ℕ → ℝ), (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
      Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ)) / η n) atTop (𝓝 0) →
      ∀ ε > (0:ℝ), Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real
        {ω | ¬ ∀ (c : Bool) (R : ℝ), η n ≤ R → R ≤ R₀ →
          (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c
            (canonicalBulkViewPair (N n) (p n) (q n) ω) (C*R) : ℝ) ≤
            K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε}) atTop (𝓝 0) := by
  classical
  let (n : ℕ) : IsFiniteMeasure (canonicalBulkLaw (N n) (p n) (q n)) := by
    unfold canonicalBulkLaw
    infer_instance
  obtain ⟨R₀,hR₀,K,hK,hgrid⟩ := canonicalBulk_conditionalSchur_dyadic_count_of_standardGram hGram hFJ
    hn hN hp x y hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim C hC
  refine ⟨R₀,hR₀,4*K,by positivity,?_⟩
  intro η hη hlim hband ε hε
  let η' n := min (η n) R₀
  have hpos n : 0 < η' n := lt_min (hη n) hR₀
  have hle n : η' n ≤ R₀ := min_le_right ..
  have heq : ∀ᶠ n in atTop, η' n = η n :=
    (hlim.eventually_lt_const hR₀).mono fun _ h ↦ min_eq_left h.le
  have hscale : ∀ᶠ n in atTop, (N n:ℝ)^(-1+(1/3:ℝ)) ≤ C*η' n := by
    filter_upwards [heq,hband.eventually_lt_const hC] with n he hh
    rw [he,show (-1:ℝ)+1/3 = -(2/3) by norm_num]
    exact (div_le_iff₀ (hη n)).mp hh.le
  have hfail := hgrid η' hpos hle (1/3) ε (by norm_num) hε hscale
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfail
    (fun _ ↦ measureReal_nonneg)
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  by_contra hbad
  let grid := EdgeRadiusGrid.dyadic (hpos n) (hle n)
  have hcounts : ∀ (c : Bool) (j : Fin (grid.steps+1)),
      let R := grid.radius j
      (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c
        (canonicalBulkViewPair (N n) (p n) (q n) ω) (C*R) : ℝ) ≤
        K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε := not_not.mp hbad
  apply hω
  intro c R hlow hupp
  let pair := canonicalBulkViewPair (N n) (p n) (q n) ω
  let f (r : ℝ) : ℝ := ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c pair (C*r)
  have hf : Monotone f := by
    intro u v huv
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans
      (mul_le_mul_of_nonneg_left huv hC.le)⟩
  exact EdgeRadiusGrid.count_le_of_dyadic (EdgeRadiusGrid.dyadic (hpos n) (hle n))
    (N n) f hf (hpos n).le hK.le (hcounts c) ((min_le_left ..).trans hlow) hupp

end Papers.arxiv_2612_50207.SphericalDesign
end

-- From GaussianLocalPencilCount
@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory Set
open scoped MatrixOrder Topology

private abbrev Typical {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (A : ∀ n, Ω n → Prop) :=
  Tendsto (fun n ↦ (P n).real {ω | ¬ A n ω}) atTop (𝓝 0)

private theorem Typical.mono_eventually {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {A B : ∀ n, Ω n → Prop}
    (hA : Typical P A) (h : ∀ᶠ n in atTop, ∀ ω, A n ω → B n ω) : Typical P B := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [h] with n hi
  exact measureReal_mono (μ := P n) (fun ω hω ha ↦ hω (hi ω ha))

private theorem Typical.both {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {A B : ∀ n, Ω n → Prop}
    (hA : Typical P A) (hB : Typical P B) : Typical P (fun n ω ↦ A n ω ∧ B n ω) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n ↦ (P n).real {ω | ¬ A n ω} + (P n).real {ω | ¬ B n ω}) atTop (𝓝 0)
      by simpa only [add_zero] using hA.add hB) (fun _ ↦ measureReal_nonneg)
  intro n
  apply (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases ha : A n ω
  · exact Or.inr fun hb ↦ hω ⟨ha,hb⟩
  · exact Or.inl ha

/-- With probability tending to one, the actual conditional edge confines the largest
ridge root and bounds the number of pencil roots in every closed window of radius
between the bandwidth and a fixed upper radius. One event works for both centerings.
The last conjunct supplies the local count hypothesis of Lemma C.1. -/
theorem canonicalBulk_localPencilCount_of_standardGram (hGram : StandardGaussianFeatureGramLimits)
    (hEdge : FanJohnstoneGaussianLeftEdgeEstimate) (hLaw : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let e := fun c n ω ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)
    let roots := fun c n ω j ↦ selectedRidgeRoot (x n) (y n) j
      (bulkGram (N n) (fromCols (X c n ω) (Y c n ω)))
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    ∃ R₀ > (0:ℝ), ∃ K > (0:ℝ), ∀ (η : ℕ → ℝ), (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
      Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ)) / η n) atTop (𝓝 0) → ∀ ε > (0:ℝ),
      let good := fun n ↦ {ω | ∀ c : Bool,
        let d := roots c n ω
        let s := d ⟨0,dim n⟩
        |s-e c n ω| ≤ η n ∧
        (∀ R : ℝ, η n ≤ R → R ≤ R₀ →
          ((Finset.univ.filter fun j ↦ |d j-e c n ω| ≤ R).card : ℝ) ≤
            K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε) ∧
        HasLocalEdgeCount (N n) d s (η n) R₀ 2 K ((N n:ℝ)^ε)}
      Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real (good n)ᶜ) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real (good n)) atTop (𝓝 1) := by
  classical
  intro pair X Y e roots dim
  let P n := canonicalBulkLaw (N n) (p n) (q n)
  let (n : ℕ) : IsProbabilityMeasure (P n) := by
    dsimp only [P,canonicalBulkLaw]
    infer_instance
  choose floor hfloor hcenter using fun c ↦ canonicalBulk_conditionalSchurCenter_regular_of_standardGram hGram
    hn hN hp x y hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim c
  let a := min (floor false) (floor true) / 2
  have ha : 0 < a := half_pos (lt_min (hfloor false) (hfloor true))
  have lower (c : Bool) : a+a ≤ floor c := by
    dsimp only [a]
    rw [add_halves]
    cases c
    · exact min_le_left ..
    · exact min_le_right ..
  obtain ⟨C,hC,hinc⟩ := canonicalBulk_schur_increment_of_standardGram hGram (q := q) hn hN hp x y hy
    hg hx₀ hpRatio hxlim ha
  obtain ⟨W,hW,K,hK,hschur⟩ := canonicalBulk_schurCount_uniformRadii_of_standardGram hGram hLaw hn hN hp x y
    hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim C hC
  let R₀ := min a W
  have hR₀ : 0 < R₀ := lt_min ha hW
  refine ⟨R₀,hR₀,K,hK,?_⟩
  intro η hη hlim hband ε hε good
  have hrad := hschur η hη hlim hband ε hε
  let schur := fun n (ω : CanonicalBulkSample (N n) (p n) (q n)) ↦
    ∀ (c : Bool) (R : ℝ), η n ≤ R → R ≤ W →
      (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c (pair n ω) (C*R) : ℝ) ≤
        K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε
  let inc := fun n (ω : CanonicalBulkSample (N n) (p n) (q n)) ↦
    ∀ (c : Bool) (Y' : Matrix (Fin (N n)) (Fin (q n)) ℝ) (u v : ℝ), a ≤ u → u ≤ v →
      let H := signedSampleSchur (N n) (X c n ω) Y' (x n) (y n)
      (x n*(v-u)) • 1 ≤ H v-H u ∧ H v-H u ≤ (C*(v-u)) • 1
  have hi : Typical P inc := hinc
  have hc : Typical P schur := hrad
  let room := fun c n ω ↦ a+a ≤ e c n ω
  let near := fun c n ω ↦ |roots c n ω ⟨0,dim n⟩ - e c n ω| ≤ η n
  have hr (c : Bool) : Typical P (room c) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcenter c)
      (fun _ ↦ measureReal_nonneg)
    intro n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω hcent
    exact hω ((lower c).trans hcent.1)
  have hnear (c : Bool) : Typical P (near c) := by
    have h := canonicalBulk_leadingRoot_confinement_of_standardGram hGram hEdge hn hN hp x y hx hy hg hk hx₀ hy₀
      hpRatio hqRatio hxlim hylim c
    have hprob := (h.bandwidth (.of_forall hη) hband).1
    simpa only [Typical,near, not_le] using hprob
  have both (c : Bool) := Typical.both (hr c) (hnear c)
  have hall := Typical.both (Typical.both hi hc) (Typical.both (both false) (both true))
  have hfail : Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) := by
    change Typical P (fun n ω ↦ ω ∈ good n)
    apply Typical.mono_eventually hall
    filter_upwards [hlim.eventually_lt_const hR₀] with n hsmall
    intro ω hω c
    obtain ⟨hroom,hnr⟩ : room c n ω ∧ near c n ω := by
      cases c
      · exact hω.2.1
      · exact hω.2.2
    have count (R : ℝ) (hlo : η n ≤ R) (hhi : R ≤ R₀) :
        ((Finset.univ.filter fun j ↦ |roots c n ω j-e c n ω| ≤ R).card : ℝ) ≤
          K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε := by
      have margin : a ≤ e c n ω - R := by
        have small := hhi.trans (min_le_left a W)
        change a+a ≤ e c n ω at hroom
        linarith only [small,hroom]
      have cmp := signedSampleSchur_rootCount_le (N n) (X c n ω) (Y c n ω)
        (hn n) (hx n) (hy n) ha hC.le (hω.1.1 c (Y c n ω)) ((hη n).le.trans hlo) margin
      exact (Nat.cast_le.mpr cmp).trans (hω.1.2 c R hlo (hhi.trans (min_le_right ..)))
    refine ⟨hnr,count,e c n ω,EdgeRadiusGrid.dyadic (hη n) hsmall.le,hnr,?_⟩
    intro j
    obtain ⟨lo,hi'⟩ := (EdgeRadiusGrid.dyadic (hη n) hsmall.le).radius_bounds j
    exact count _ lo hi'
  exact ⟨hfail,probReal_tendsto_one_of_failure P good hfail⟩

end Papers.arxiv_2612_50207.SphericalDesign
end

-- From GaussianWeightedTruncation
@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

/-- Equation (sm-tail) for the canonical Gaussian bulk. On one event, both choices of
centering, every ordered pencil basis, and every admissible cutoff satisfy the bound.
The last assertion gives the fixed-cutoff consequence when the bandwidth remainder vanishes. -/
theorem canonicalBulk_weightedEdgeTruncation_of_standardGram (hGram : StandardGaussianFeatureGramLimits)
    (hEdge : FanJohnstoneGaussianLeftEdgeEstimate) (hLaw : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let S := fun c n ω ↦ bulkGram (N n) (fromCols (X c n ω) (Y c n ω))
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    let bounded := fun n ω (τ η b : ℝ) ↦ ∀ (c : Bool),
      let T := S c n ω
      ∀ F : OrderedPencilBasis (ridgeCrossMatrix T) (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ (x n) (y n)),
        let s := F.root ⟨0,dim n⟩
        let values := smoothedEdgeTailNorms (N n) F.root (fun j ↦ edgeModeWeight T (F.basis j)) s τ η
        BddAbove values ∧ sSup values ≤ b
    let P := fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
    ∃ R₀ > (0:ℝ), ∃ K > (0:ℝ), ∀ (η : ℕ → ℝ), (∀ᶠ n in atTop, 0 < η n) →
      Tendsto η atTop (𝓝 0) → Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ)) / η n) atTop (𝓝 0) →
      ∀ ε > (0:ℝ),
        let rem := fun n ↦ (N n:ℝ)^(ε-1) / η n
        let good := fun n ↦ {ω | ∀ τ : ℝ, η n ≤ τ → τ < R₀/8 →
          bounded n ω τ (η n) (64*K*Real.sqrt τ + 3*rem n)}
        Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ (P n).real (good n)) atTop (𝓝 1) ∧
          (Tendsto rem atTop (𝓝 0) → ∀ τ > (0:ℝ), τ < R₀/8 → ∀ b > 64*K*Real.sqrt τ,
            Tendsto (fun n ↦ (P n).real {ω | ¬ bounded n ω τ (η n) b}) atTop (𝓝 0)) := by
  classical
  intro pair X Y S dim bounded P
  let (n : ℕ) : IsProbabilityMeasure (P n) := by
    dsimp only [P,canonicalBulkLaw]
    infer_instance
  obtain ⟨R₀,hR,K,hK,hcount⟩ := canonicalBulk_localPencilCount_of_standardGram hGram hEdge hLaw hn hN hp x y
    hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim
  refine ⟨R₀,hR,K,hK,?_⟩
  intro η hpos hlim hscale ε hε rem good
  let η' n := if 0 < η n then η n else 1
  have hpos' (n : ℕ) : 0 < η' n := by
    dsimp only [η']
    split_ifs with h
    · exact h
    · exact zero_lt_one
  have heq : η' =ᶠ[atTop] η := hpos.mono fun n h ↦ ite_eq_left h
  have hs : Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ)) / η' n) atTop (𝓝 0) := by
    apply hscale.congr'
    filter_upwards [heq] with n he
    rw [he]
  have hcountFail := (hcount η' hpos' (hlim.congr' heq.symm) hs ε hε).1
  have hfail : Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcountFail
      (.of_forall fun _ ↦ measureReal_nonneg)
    filter_upwards [heq,hpos] with n he hη
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hbad horig
    apply hbad
    intro τ hlo hhi c
    have count := (horig c).2.2
    change HasLocalEdgeCount (N n) (fun j ↦ selectedRidgeRoot (x n) (y n) j (S c n ω))
      (selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S c n ω)) (η' n) R₀ 2 K ((N n:ℝ)^ε) at count
    rw [he] at count
    have hS : (S c n ω).PosSemidef := by
      simpa only [S,bulkGram,conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_conjTranspose_mul_self (fromCols (X c n ω) (Y c n ω))).smul
          (inv_nonneg.mpr (Nat.cast_nonneg (N n)) : 0 ≤ (N n:ℝ)⁻¹)
    apply (hasUniformEdgeTruncation_iff_sup _ _ _ _ _ _ _).mp
    exact uniformEdgeTruncation_of_selectedLocalEdgeCount (N n) (S c n ω) (x n) (y n)
      (dim n) (hn n) hS (hx n) (hy n) hη hlo hhi hK.le count
  refine ⟨hfail,probReal_tendsto_one_of_failure P good hfail,?_⟩
  intro hr τ hτ hhi b hb
  have hbound : Tendsto (fun n ↦ 64*K*Real.sqrt τ + 3*rem n) atTop (𝓝 (64*K*Real.sqrt τ)) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x := 64*K*Real.sqrt τ)).add ((tendsto_const_nhds (x := (3:ℝ))).mul hr)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfail
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [hlim.eventually_lt_const hτ,hbound.eventually_lt_const hb] with n hsmall hslack
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hbad hgood
  apply hbad
  intro c T F
  obtain ⟨hfinite,hub⟩ := hgood τ hsmall.le hhi c F
  exact ⟨hfinite,hub.trans hslack.le⟩

end Papers.arxiv_2612_50207.SphericalDesign

end

-- From GaussianEdgeLimits
@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter MeasureTheory Matrix Set WithLp
open scoped Topology

/-- The empirical Schur center for either centering convention converges to the same
deterministic edge along every convergent sequence of positive penalties. -/
theorem canonicalBulk_conditionalEdge_tendsTo_of_standardGram (hGram : StandardGaussianFeatureGramLimits) {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) :
    let Y := fun n ω ↦ schurObservationProjection (N n) c *
      (canonicalBulkViewPair (N n) (p n) (q n) ω).1
    TendsToZeroInProbability (fun n ↦ canonicalBulkLaw (N n) (p n) (q n)) (fun n ω ↦
      ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y n ω) -
        companionConditionalEdge g k x₀ y₀) := by
  intro Y
  let P n := gaussianDesignLaw (N n) (q n)
  let obs (c' : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) :=
    schurObservationProjection (N n) c' * D
  let R := fun n (i : Fin (N n)) (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦ toLp 2 (D i)
  have hrows (c' : Bool) n D : ccaAnalysisRows (R n) 0 c' D = obs c' n D :=
    ccaAnalysisRows_zero_eq_schurProjection (R n) c' D
  have hgram := canonicalGaussianGramLimits_of_standard hGram N q hn hN hk hqRatio
  let edge n D := ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (obs c n D)
  have hlim : TendsToZeroInProbability P (fun n D ↦ edge n D-companionConditionalEdge g k x₀ y₀) := by
    have h := ridgeHatConditionalEdge_tendsTo_companionConditionalEdge P hn R (fun _ ↦ 0)
      y hy hk hy₀ hylim p (.of_forall hp) x hg hpRatio hx₀ hxlim
      (fun c' ↦ by simpa only [hrows] using (hgram c').1)
      (fun c' f ↦ by simpa only [hrows] using (hgram c').2 f) c
    simpa only [hrows] using h
  intro δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim δ hδ) (fun _ ↦ zero_le)
  intro n
  let Z := fun ω ↦ (canonicalBulkViewPair (N n) (p n) (q n) ω).1
  have hZ : MeasurePreserving Z (canonicalBulkLaw (N n) (p n) (q n)) (P n) :=
    measurePreserving_fst.comp (canonicalBulkViewPair_measurePreserving (N n) (p n) (q n))
  exact hZ.measure_preimage_le {D | δ ≤ |edge n D - companionConditionalEdge g k x₀ y₀|}

/-- The leading noise root converges to the deterministic edge. The conditional edge
uses only the marginal Gaussian Gram limits, and the signed left-edge estimate gives
the vanishing distance from the root to that conditional edge. -/
theorem canonicalBulk_leadingRoot_tendsTo_of_standardGram (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let roots := fun c n ω j ↦ selectedRidgeRoot (x n) (y n) j
      (bulkGram (N n) (fromCols (X c n ω) (Y c n ω)))
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    TendsToZeroInProbability (fun n ↦ canonicalBulkLaw (N n) (p n) (q n)) (fun n ω ↦
      roots c n ω ⟨0,dim n⟩ - companionConditionalEdge g k x₀ y₀) := by
  intro pair X Y roots dim δ hδ
  let P n := canonicalBulkLaw (N n) (p n) (q n)
  let (n : ℕ) : IsProbabilityMeasure (P n) := by dsimp only [P,canonicalBulkLaw]; infer_instance
  let E n ω := ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)
  let s n ω := roots c n ω ⟨0,dim n⟩
  let e := companionConditionalEdge g k x₀ y₀
  let d n := (N n : ℝ)^(-(2/3:ℝ))
  have hd : Tendsto d atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3:ℝ))).comp (tendsto_natCast_atTop_atTop.comp hN)
  have he : TendsToZeroInProbability P (fun n ω ↦ E n ω-e) :=
    canonicalBulk_conditionalEdge_tendsTo_of_standardGram hGram hn hN hp x y hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim c
  have hr := canonicalBulk_leadingRoot_confinement_of_standardGram hGram hEdge hn hN hp x y hx hy hg hk hx₀ hy₀
    hpRatio hqRatio hxlim hylim c
  let A := fun n ↦ {ω | δ/2 < |s n ω-E n ω|}
  let B := fun n ↦ {ω | δ/2 ≤ |E n ω-e|}
  have hA : Tendsto (fun n ↦ P n (A n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (A n))).mp
      (hr.bandwidth (η := fun _ ↦ δ/2) (.of_forall fun _ ↦ half_pos hδ)
        (by simpa only [zero_div] using hd.div_const (δ/2))).1
  have hsum := hA.add (he (δ/2) (half_pos hδ))
  rw [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := A n ∪ B n) ?_).trans (measure_union_le _ _)
  intro ω hω
  by_contra h
  have ha : |s n ω-E n ω| ≤ δ/2 := le_of_not_gt fun h' ↦ h (Or.inl h')
  have hb : |E n ω-e| < δ/2 := lt_of_not_ge fun h' ↦ h (Or.inr h')
  change δ ≤ |s n ω-e| at hω
  linarith only [hω.trans (abs_sub_le (s n ω) (E n ω) e),ha,hb]

/-- In any fixed sufficiently small window about the limiting edge, the number of
ordered roots, with multiplicity, is bounded for both centerings on one event. -/
theorem canonicalBulk_fixedWindow_rootCount_of_standardGram (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let roots := fun c n ω j ↦ selectedRidgeRoot (x n) (y n) j
      (bulkGram (N n) (fromCols (X c n ω) (Y c n ω)))
    let e := companionConditionalEdge g k x₀ y₀
    ∃ R₀ > (0:ℝ), ∃ K > (0:ℝ), ∀ r > (0:ℝ), 2*r ≤ R₀ →
      let good := fun n ↦ {ω | ∀ c : Bool,
        ((Finset.univ.filter fun j ↦ |roots c n ω j-e| ≤ r).card : ℝ) ≤
          K*(N n)*(2*r*Real.sqrt (2*r)) + (N n:ℝ)^(1/2:ℝ)}
      Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real (good n)ᶜ) atTop (𝓝 0) := by
  classical
  intro pair X Y roots e
  let P n := canonicalBulkLaw (N n) (p n) (q n)
  let (n : ℕ) : IsFiniteMeasure (P n) := by dsimp only [P,canonicalBulkLaw]; infer_instance
  let E c n ω := ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)
  obtain ⟨R₀,hR,K,hK,hcount⟩ := canonicalBulk_localPencilCount_of_standardGram hGram hEdge hLaw hn hN hp x y
    hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim
  refine ⟨R₀,hR,K,hK,?_⟩
  intro r hr hcap good
  let η := fun n ↦ 1 * (N n : ℝ)^(-(1/3:ℝ))
  have hη (n : ℕ) : 0 < η n := by
    dsimp only [η]
    exact mul_pos zero_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hn n) _)
  have bw := powerEdgeBandwidth_along (c := 1) (κ := 1/3) (ε := 1/2) zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hN
  have counted := (hcount η hη bw.2.1 bw.2.2.1 (1/2) (by norm_num)).1
  let far := fun c n ↦ {ω | r ≤ |E c n ω-e|}
  have hfar (c : Bool) : Tendsto (fun n ↦ (P n).real (far c n)) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (far c n))).mpr
    exact canonicalBulk_conditionalEdge_tendsTo_of_standardGram hGram hn hN hp x y hy hg hk hx₀ hy₀ hpRatio hqRatio
      hxlim hylim c r hr
  have hall := (counted.add (hfar false)).add (hfar true)
  simp only [add_zero] at hall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hall
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [bw.2.1.eventually_lt_const (show 0 < 2*r by positivity)] with n hsmall
  apply (measureReal_mono (s₂ := (_ ∪ far false n) ∪ far true n) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  intro ω hbad
  by_contra hout
  apply hbad
  intro c
  have hcounts := (not_not.mp (fun h ↦ hout (Or.inl (Or.inl h))) c).2.1
  have hnear : |E c n ω-e| < r := by
    apply lt_of_not_ge
    intro h
    cases c
    · exact hout (Or.inl (Or.inr h))
    · exact hout (Or.inr h)
  refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hcounts (2*r) hsmall.le hcap)
  intro j hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have hj' : |roots c n ω j-e| ≤ r := (Finset.mem_filter.mp hj).2
  have htri := abs_sub_le (roots c n ω j) e (E c n ω)
  rw [abs_sub_comm e] at htri
  linarith

end Papers.arxiv_2612_50207.SphericalDesign
end

-- From GaussianRandomLevelTrace
@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

/-- The two Fan–Johnstone estimates supply every local input to the random-level
limit for both Gaussian centerings with the original divisor. -/
theorem canonicalBulk_randomLevelEdgeEstimates_of_standardGram (hGram : StandardGaussianFeatureGramLimits)
    (hEdge : FanJohnstoneGaussianLeftEdgeEstimate) (hLaw : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n:ℝ)/N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n:ℝ)/N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀))
    (η : ℕ → ℝ) (hpos : ∀ᶠ n in atTop, 0 < η n) (hη : Tendsto η atTop (𝓝 0))
    (hscale : Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ))/η n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hrem : Tendsto (fun n ↦ (N n:ℝ)^(ε-1)/η n) atTop (𝓝 0)) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let S := fun c n ω ↦ bulkGram (N n) (fromCols (X c n ω) (Y c n ω))
    let P := fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
    let e := companionConditionalEdge g k x₀ y₀
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum,Fintype.card_fin]
      omega)
    RandomLevelEdgeEstimates N P S x y η dim e := by
  intro pair X Y S P e dim
  let (n : ℕ) : IsProbabilityMeasure (P n) := by dsimp only [P,canonicalBulkLaw]; infer_instance
  refine ⟨?_,?_,?_⟩
  · exact canonicalBulk_leadingRoot_tendsTo_of_standardGram hGram hEdge hn hN hp x y hx hy hg hk hx₀ hy₀
      hpRatio hqRatio hxlim hylim
  · exact canonicalBulk_fixedWindow_rootCount_of_standardGram hGram hEdge hLaw hn hN hp x y hx hy hg hk hx₀ hy₀
      hpRatio hqRatio hxlim hylim
  · obtain ⟨R,hR,K,hK,h⟩ := canonicalBulk_weightedEdgeTruncation_of_standardGram hGram hEdge hLaw hn hN hp x y
      hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim
    refine ⟨R/8,by positivity,64*K,by positivity,?_⟩
    intro u hu huR b hb
    have hfail := (h η hpos hη hscale ε hε).2.2 hrem u hu huR b hb
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfail
      (fun _ ↦ measureReal_nonneg)
    intro n
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hbad hall
    apply hbad
    intro c
    exact (hasUniformEdgeTruncation_iff_sup (S c n ω) (x n) (y n) (dim n) u (η n) b).mpr (hall c)

end Papers.arxiv_2612_50207.SphericalDesign
end
