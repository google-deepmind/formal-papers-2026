/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FanJohnstoneOffsetRegularity
public import Papers.arxiv_2612_50207.FanJohnstoneSchurSpectrum
public import Papers.arxiv_2612_50207.FanJohnstoneMarginalTransfer
public import Papers.arxiv_2612_50207.FanJohnstoneSchurMeasurability
import Mathlib.Tactic

/-! # The two marginal Schur estimates of Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Matrix Set
open scoped Topology BoundedContinuousFunction

/-- Fan and Johnstone's inverse Stieltjes transform at m agrees exactly with
the scalar map in the paper at u=(p/n)m, for arbitrary signed weights. -/
theorem fanJohnstone_inverseStieltjes_normalization {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (r : Fin n → ℝ) (m : ℝ) :
    let γ := (p : ℝ)/n
    (-1/m) + (p : ℝ)⁻¹ * ∑ j, (γ*r j)/(1 + m*(γ*r j)) =
      finiteEdgeMap γ r (γ*m) := by
  intro γ
  have hp' : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hg : γ ≠ 0 := div_ne_zero hp' hn'
  have hscale : (p : ℝ)⁻¹ * γ = (n : ℝ)⁻¹ := by dsimp [γ]; field_simp
  unfold finiteEdgeMap
  rw [show -γ / (γ*m) = -1/m by
    by_cases hm : m = 0
    · simp [hm]
    · field_simp [hg,hm]]
  congr 1
  simp_rw [show ∀ j, (γ*r j)/(1+m*(γ*r j)) = γ * (r j/(1+(γ*m)*r j)) by
    intro j
    rw [show m*(γ*r j) = (γ*m)*r j by ring, mul_div_assoc]]
  rw [← Finset.mul_sum, ← mul_assoc, hscale]

/-- For either centering and any fixed signed offset, the least Schur eigenvalue
differs from the manuscript's conditional edge by O_P(N^(−2/3)), with the original
Gram divisor N. The first view has independent standard Gaussian entries and is
independent of the second view. The latter enters through its two Gram limits. -/
theorem schurMinEigenvalue_fixedOffset_of_fanJohnstone (hFJ : FanJohnstoneGaussianLeftEdgeEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (PY : ∀ n, Measure (Matrix (Fin (N n)) (Fin (q n)) ℝ))
    [∀ n, IsProbabilityMeasure (PY n)] (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hratio : Tendsto (fun n ↦ (p n : ℝ)/N n) atTop (𝓝 g))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let Y := fun (c : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    (∀ c, TendsToZeroInProbability PY (fun n D ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n D) j) - (1+Real.sqrt k)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability PY (fun n D ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n D) j) -
        ∫ s, f s ∂(companionMarchenkoPastur k))) →
    ∀ (c : Bool) (z : ℝ),
      let t := fun n D ↦ conditionalSchurOffset (p n) (hn n) (x n) (y n) (hy n) (Y c n D) z
      IsBoundedInProbabilityAtRate (fun n ↦ (PY n).prod (gaussianDesignLaw (N n) (p n)))
        (fun n ω ↦ signedSampleSchurMinEigenvalue (N n) (schurObservationProjection (N n) c * ω.2)
          (Y c n ω.1) (x n) (y n) (hp n) (t n ω.1) -
          finiteShiftedEdge (p n) (x n) (ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n ω.1))
            (t n ω.1)) (fun n ↦ (N n : ℝ)^(-(2/3 : ℝ))) := by
  intro Y hmax hweak c z t
  obtain ⟨b,hb,B,hB,K,hK,hreg⟩ := fanJohnstone_offset_regular hn hN hp PY x y hy
    hg hk hx₀ hy₀ hratio hxlim hylim c z hmax hweak
  let h n D := ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n D)
  let j n D := schurZeroMode (hn n) (h n D)
  let G n := {D | FanJohnstoneRegularAt (p n) (x n) c (h n D) (j n D) b B K (t n D)}
  have hG : Tendsto (fun n ↦ (PY n).real (G n)ᶜ) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (PY n) _)).mpr hreg
  apply prod_isBoundedInProbabilityAtRate_of_uniform_fiber PY
    (fun n ↦ gaussianDesignLaw (N n) (p n)) G _ _ hG
  · intro n
    have hY : Measurable (fun ω : Matrix (Fin (N n)) (Fin (q n)) ℝ ×
        Matrix (Fin (N n)) (Fin (p n)) ℝ ↦ Y c n ω.1) :=
      (continuous_const.matrix_mul continuous_id).measurable.comp measurable_fst
    have hT := ((ridgeHatConditionalEdge_measurable (q := q n) (hn n) (hp n)
      (hx n) (hy n)).comp hY).add_const (z * (N n : ℝ)^(-(2/3 : ℝ)))
    have hX : Measurable (fun ω : Matrix (Fin (N n)) (Fin (q n)) ℝ ×
        Matrix (Fin (N n)) (Fin (p n)) ℝ ↦ schurObservationProjection (N n) c * ω.2) :=
      (continuous_const.matrix_mul continuous_id).measurable.comp measurable_snd
    exact ridgeHatSchurResidual_measurable (hn n) (hp n) (x n) (y n) (hy n) _ _ _ hX hY hT
  · intro ε hε
    obtain ⟨D₀,hD,n₀,hfiber⟩ := fanJohnstone_fixed_design_tail (hi := g+1) (B := B)
      hFJ (half_pos hg) hb hK hε
    refine ⟨D₀,hD,?_⟩
    filter_upwards [hN.eventually (eventually_ge_atTop n₀),
      hratio.eventually_const_lt (half_lt_self hg), hratio.eventually_lt_const (lt_add_one g)]
      with n hcut hlow hhigh
    intro D hDgood
    have hj : c = true → h n D (j n D) = 0 := by
      rintro rfl
      exact schurZeroMode_spec _ _ (centeredRidgeHatSpectrum_exists_zero (hn n) (y n) (hy n) D)
    apply hfiber (hn n) (hp n) hcut ⟨hlow.le,hhigh.le⟩ c D _ _ _ _ (j n D) hj hDgood
    cases c with
    | false =>
      simpa only [effectiveSchurHat,Bool.false_eq_true,ite_false,h,Y,schurObservationProjection,
        Matrix.one_mul] using fanJohnstoneSchurWeight_known_charpoly (hn n) D (y n) (t n D) (hy n)
    | true =>
      exact fanJohnstoneSchurWeight_centered_charpoly (hn n) D (y n) (t n D) (hy n)
        hDgood.1 (j n D) (hj rfl)

end Papers.arxiv_2612_50207
