/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ConditionalEdgeStieltjes
public import Papers.arxiv_2612_50207.FanJohnstoneSchurSpectrum
public import Papers.arxiv_2612_50207.SchurLocalLawCount
public import Papers.arxiv_2612_50207.FanJohnstoneAspectScales

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory Set
open scoped Topology

/-- The feature-normalized Stieltjes transform of a signed sample covariance. -/
noncomputable def signedCovarianceNormalizedTrace {n p : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (v : ℂ) : ℂ :=
  (((((n : ℝ)⁻¹ • (Xᵀ * W * X)).map Complex.ofReal) - v • 1)⁻¹).trace / ((p : ℝ) : ℂ)

/-- Gaussian deterministic-weight form of the averaged bound of Fan and Johnstone,
Theorem 3.5. The feature dimension is their normalization dimension. In their
notation the design is X/√p and the population eigenvalues are (p/n)r.
Remark 1.1 permits real symmetric weights by orthogonal invariance of the Gaussian
design. The uniform tail is imposed only near a regular left edge. -/
def FanJohnstoneGaussianAveragedEstimate : Prop :=
  ∀ (lo hi b B K : ℝ), 0 < lo → 0 < b → 0 < K → ∃ d > (0 : ℝ),
    ∀ (a ε D : ℝ), 0 < a → 0 < ε → 0 < D → ∃ n₀ : ℕ,
    ∀ (n p : ℕ), 0 < n → 0 < p → n₀ ≤ n → (p : ℝ)/n ∈ Icc lo hi →
    ∀ (r : Fin n → ℝ) (u : ℝ), u ∈ Icc b B →
    (∀ j, |r j| ≤ K ∧ b ≤ 1 + u*r j) → finiteEdgeEquation r u = (p : ℝ)/n →
    -deriv (deriv (finiteEdgeMap ((p : ℝ)/n) r)) u ∈ Icc b B →
    ∀ (W : Matrix (Fin n) (Fin n) ℝ), W.IsHermitian →
    W.charpoly = (diagonal r).charpoly → ∀ (v : ℂ),
    |v.re - finiteEdgeMap ((p : ℝ)/n) r u| < d → (p : ℝ)^(-1+a) ≤ v.im → v.im ≤ 1 →
    (gaussianDesignLaw n p).real {X | (p : ℝ)^ε / ((p : ℝ)*v.im) <
      ‖signedCovarianceNormalizedTrace W X v - finiteSignedStieltjes ((p : ℝ)/n) r v‖}
      ≤ (p : ℝ)^(-D)

/-- Moving the scalar ridge shift from the Schur matrix to the spectral argument
preserves its normalized resolvent trace. -/
theorem signedSampleSchurNormalizedTrace_eq_fanJohnstone {n p q : ℕ} (c : Bool)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ)
    (x y t w : ℝ) :
    signedSampleSchurNormalizedTrace n (schurObservationProjection n c * X)
      (schurObservationProjection n c * Y) x y t w =
    signedCovarianceNormalizedTrace (fanJohnstoneSchurWeight n c Y y t) X
      ((w : ℂ)*Complex.I - (t*x : ℝ)) := by
  unfold signedSampleSchurNormalizedTrace
  rw [signedSampleSchur_eq_fanJohnstone]
  apply congrArg (fun A : Matrix (Fin p) (Fin p) ℂ ↦ A⁻¹.trace / ((p : ℝ) : ℂ))
  ext i j
  by_cases hij : i = j
  · subst j
    simp [fanJohnstoneSignedCovariance, Matrix.map_apply]
    ring
  · simp [fanJohnstoneSignedCovariance, Matrix.map_apply, hij]

private theorem schurWeight_effective_charpoly {n q : ℕ} (hn : 0 < n) (c : Bool)
    (Y : Matrix (Fin n) (Fin q) ℝ) (y t : ℝ) (hy : 0 < y) (ht : 0 < t) :
    let h := ridgeHatSpectrum hn y hy (schurObservationProjection n c * Y)
    (fanJohnstoneSchurWeight n c Y y t).charpoly =
      (diagonal (finiteSchurWeights (effectiveSchurHat c h (schurZeroMode hn h) t) t)).charpoly := by
  intro h
  cases c with
  | false =>
    simpa only [effectiveSchurHat, Bool.false_eq_true, ite_false, h, schurObservationProjection,
      Matrix.one_mul] using fanJohnstoneSchurWeight_known_charpoly hn Y y t hy
  | true =>
    exact fanJohnstoneSchurWeight_centered_charpoly hn Y y t hy ht (schurZeroMode hn h)
      (schurZeroMode_spec hn h (centeredRidgeHatSpectrum_exists_zero hn y hy Y))

/-- Conditional on a second view satisfying the edge regularity bounds, the
averaged local law holds in the original sample-size normalization. The same
constants work for either centering and any admissible imaginary part. -/
theorem fanJohnstone_averaged_fixed_design_tail (hFJ : FanJohnstoneGaussianAveragedEstimate)
    {lo hi b B K a ε D : ℝ} (hlo : 0 < lo) (hb : 0 < b) (hK : 0 < K)
    (ha : 0 < a) (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ {p q : ℕ} (hn : 0 < n) (_hp : 0 < p), (p : ℝ)/n ∈ Icc lo hi →
    ∀ (c : Bool) (Y : Matrix (Fin n) (Fin q) ℝ) (x y : ℝ) (hy : 0 < y),
    ConditionalEdgeTransformRegular hn p x c
      (ridgeHatSpectrum hn y hy (schurObservationProjection n c * Y)) b B K →
    ∀ w : ℝ, (n : ℝ)^(-1+a) ≤ w → w ≤ 1 →
    (gaussianDesignLaw n p).real {X | (n : ℝ)^ε/((n : ℝ)*w) <
      ‖signedSampleSchurNormalizedTrace n (schurObservationProjection n c * X)
        (schurObservationProjection n c * Y) x y
        (ridgeHatConditionalEdge p hn x y hy (schurObservationProjection n c * Y)) w -
      ridgeHatConditionalStieltjes p hn x y hy c (schurObservationProjection n c * Y)
        ((w : ℂ)*Complex.I)‖} ≤ (n : ℝ)^(-D) := by
  obtain ⟨d,hd,hlocal⟩ := hFJ lo hi b B K hlo hb hK
  obtain ⟨n₀,hF⟩ := hlocal (a/2) (ε/2) (2*D) (half_pos ha) (half_pos hε) (by positivity)
  filter_upwards [eventually_ge_atTop n₀,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (K/d)),
    fanJohnstone_aspect_scales (hi := hi) hlo ha hε hD] with n hcut hlarge hsc
  intro p q hn hp hratio c Y x y hy hreg w hw hw₁
  let h := ridgeHatSpectrum hn y hy (schurObservationProjection n c * Y)
  let e := finiteConditionalEdge p x h
  let k := effectiveSchurHat c h (schurZeroMode hn h) e
  let r := finiteSchurWeights k e
  let u := finiteSchurCriticalPoint p k e
  let γ := (p : ℝ)/n
  let L := finiteShiftedEdge p x k e
  let v := (w : ℂ)*Complex.I - (e*x : ℝ)
  obtain ⟨he,hu,hr,heq,hcurv,hL,_⟩ := hreg
  have hn' := Nat.cast_pos (α := ℝ).mpr hn
  have hw' := (Real.rpow_pos_of_pos hn' (-1+a)).trans_le hw
  have hvi : v.im = w := by simp [v]
  have hre : v.re - finiteEdgeMap γ r u = -L := by
    simp [v,L,finiteShiftedEdge,γ,r,u]
    ring
  have hnear : |v.re - finiteEdgeMap γ r u| < d := by
    rw [hre, abs_neg, abs_of_nonpos hL.2]
    calc
      -L ≤ e/n := by linarith only [hL.1]
      _ ≤ K/n := div_le_div_of_nonneg_right he.2 hn'.le
      _ < d := (div_lt_iff₀ hn').mpr (by linarith only [(div_lt_iff₀ hd).mp hlarge])
  obtain ⟨hwidth,herr,hprob⟩ := hsc p hn hp hratio
  have htail := hF n p hn hp hcut hratio r u hu hr heq hcurv
    (fanJohnstoneSchurWeight n c Y y e) (fanJohnstoneSchurWeight_isHermitian n c Y y e)
    (schurWeight_effective_charpoly hn c Y y e hy he.1) v hnear
    (hvi ▸ hwidth.trans hw) (hvi ▸ hw₁)
  refine (measureReal_mono ?_).trans (htail.trans hprob)
  intro X hX
  change (n : ℝ)^ε / ((n : ℝ)*w) < ‖_ - finiteSignedStieltjes γ r v‖ at hX
  rw [signedSampleSchurNormalizedTrace_eq_fanJohnstone] at hX
  change (p : ℝ)^(ε/2) / ((p : ℝ)*v.im) < ‖_ - finiteSignedStieltjes γ r v‖
  apply lt_of_le_of_lt _ hX
  rw [hvi]
  simpa only [div_div] using div_le_div_of_nonneg_right herr hw'.le

end Papers.arxiv_2612_50207
