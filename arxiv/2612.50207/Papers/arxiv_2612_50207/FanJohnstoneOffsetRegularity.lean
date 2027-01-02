/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FanJohnstoneFiber
public import Papers.arxiv_2612_50207.FanJohnstoneHatRegularity
public import Papers.arxiv_2612_50207.EmpiricalSchurEdgeSigns
public import Papers.arxiv_2612_50207.CenteredRidgeHatKernel
public import Papers.arxiv_2612_50207.HatSpectralEdgeProbability
public import Papers.arxiv_2612_50207.WeakBulkScalarCompact
import Mathlib.Tactic

/-! # Conditional regularity at the two offsets in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Matrix Set WithLp
open scoped Topology BoundedContinuousFunction

/-- An index of a zero hat eigenvalue, when the observed hat matrix has a kernel.
For known means the choice does not enter the effective weights. -/
noncomputable def schurZeroMode {n : ℕ} (hn : 0 < n) (h : Fin n → ℝ) : Fin n := by
  classical
  exact if h₀ : ∃ j, h j = 0 then h₀.choose else ⟨0,hn⟩

theorem schurZeroMode_spec {n : ℕ} (hn : 0 < n) (h : Fin n → ℝ) (h₀ : ∃ j, h j = 0) :
    h (schurZeroMode hn h) = 0 := by simpa [schurZeroMode, h₀] using h₀.choose_spec

/-- A signed offset `z` from the conditional center computed with the original divisor. -/
noncomputable abbrev conditionalSchurOffset {n q : ℕ} (p : ℕ) (hn : 0 < n) (x y : ℝ)
    (hy : 0 < y) (Y : Matrix (Fin n) (Fin q) ℝ) (z : ℝ) : ℝ :=
  ridgeHatConditionalEdge p hn x y hy Y + z * (n : ℝ)^(-(2/3 : ℝ))

theorem eventFilter_failure_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Good : ∀ n, Ω n → Prop)
    (h : ∀ᶠ a : Σ n, Ω n in asymptoticEventFilter P, Good a.1 a.2) :
    Tendsto (fun n ↦ P n {ω | ¬Good n ω}) atTop (𝓝 0) := h

theorem effectiveSchurHat_mem_Icc {n : ℕ} (c : Bool) (h : Fin n → ℝ) (j : Fin n)
    (t : ℝ) (i : Fin n) {M : ℝ} (hi : h i ∈ Icc 0 M) (ht : t^2 ∈ Icc 0 M) :
    effectiveSchurHat c h j t i ∈ Icc 0 M := by
  cases c with
  | false => exact hi
  | true =>
    by_cases hij : i = j
    · simpa [effectiveSchurHat, hij] using ht
    · simpa [effectiveSchurHat, Function.update_of_ne hij] using hi

/-- The regularity estimates apply to the actual signed covariance weights at
each fixed offset under either centering. -/
theorem fanJohnstone_offset_regular {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (PY : ∀ n, Measure (Matrix (Fin (N n)) (Fin (q n)) ℝ))
    (x y : ℕ → ℝ) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hratio : Tendsto (fun n ↦ (p n : ℝ)/N n) atTop (𝓝 g))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) (z : ℝ) :
    let Y := fun (c : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    (∀ c, TendsToZeroInProbability PY (fun n D ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n D) j) - (1+Real.sqrt k)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability PY (fun n D ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n D) j) -
        ∫ s, f s ∂(companionMarchenkoPastur k))) →
    ∃ b > (0 : ℝ), ∃ B > (0 : ℝ), ∃ K > (0 : ℝ),
      Tendsto (fun n ↦ PY n {D | ¬
        let h := ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n D)
        FanJohnstoneRegularAt (p n) (x n) c h (schurZeroMode (hn n) h) b B K
          (conditionalSchurOffset (p n) (hn n) (x n) (y n) (hy n) (Y c n D) z)}) atTop (𝓝 0) := by
  classical
  intro Y hmax hweak
  let R := fun n (i : Fin (N n)) (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦ toLp 2 (D i)
  have hyrows (c' : Bool) n D : ccaAnalysisRows (R n) 0 c' D = Y c' n D :=
    ccaAnalysisRows_zero_eq_schurProjection (R n) c' D
  obtain ⟨hm,hw⟩ := ridgeHatSpectralLimits_companionMarchenkoPastur PY hn R (fun _ ↦ 0)
    y hy hk hy₀ hylim (by simpa only [hyrows] using hmax) (by simpa only [hyrows] using hweak)
  have hE := ridgeHatConditionalEdge_tendsTo_companionConditionalEdge PY hn R (fun _ ↦ 0)
    y hy hk hy₀ hylim p (.of_forall hp) x hg hratio hx₀ hxlim
    (by simpa only [hyrows] using hmax) (by simpa only [hyrows] using hweak)
  simp only [hyrows] at hm hw hE
  let μ := companionHatLaw k y₀
  let H := companionHatEdge k y₀
  let e := companionConditionalEdge g k x₀ y₀
  have hedge := (companionConditionalEdge_spec hg hk hx₀ hy₀).1
  have he : 0 < e := hedge.1
  have heH : e^2 < H := (Real.lt_sqrt he.le).mp hedge.2
  obtain ⟨hu,huEq⟩ := companionSchurCriticalPoint_spec hg hk hy₀ he heH
  have hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H :=
    ridgeHatLaw_ae_mem (sq_nonneg _) hy₀ (companionMarchenkoPastur_ae_mem k hk)
  let Ω n := Matrix (Fin (N n)) (Fin (q n)) ℝ
  let F := asymptoticEventFilter PY
  let I (a : Σ n, Ω n) := a.1
  have hI : Tendsto I F atTop := eventFilter_tendsto_sampleIndex PY
  let h (a : Σ n, Ω n) := ridgeHatSpectrum (hn a.1) (y a.1) (hy a.1) (Y c a.1 a.2)
  let j (a : Σ n, Ω n) := schurZeroMode (hn a.1) (h a)
  let T (a : Σ n, Ω n) := conditionalSchurOffset (p a.1) (hn a.1) (x a.1) (y a.1)
    (hy a.1) (Y c a.1 a.2) z
  let E n D := ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n D)
  have hE' : Tendsto (fun a : Σ n, Ω n ↦ E a.1 a.2) F (𝓝 e) :=
    (tendsto_asymptoticEventFilter PY E e).mpr (hE c)
  have hnlim : Tendsto (N ∘ I) F atTop := hN.comp hI
  have hsmall : Tendsto (fun a ↦ (N (I a) : ℝ)^(-(2/3 : ℝ))) F (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3 : ℝ))).comp
      (tendsto_natCast_atTop_atTop.comp hnlim)
  have hT : Tendsto T F (𝓝 e) := by simpa only [mul_zero,add_zero] using hE'.add (hsmall.const_mul z)
  have hmax' : Tendsto (fun a ↦ ⨆ i, h a i) F (𝓝 H) :=
    (tendsto_asymptoticEventFilter PY (fun n D ↦ ⨆ i, h ⟨n,D⟩ i) H).mpr (hm c)
  have hweak' : HasWeakHatLimit F (N ∘ I) h μ := fun f ↦
    (tendsto_asymptoticEventFilter PY (fun n D ↦ (N n : ℝ)⁻¹ * ∑ i, f (h ⟨n,D⟩ i))
      (∫ s, f s ∂μ)).mpr (hw c f)
  have hnn (a : Σ n, Ω n) := ridgeHatSpectrum_nonneg (hn a.1) (y a.1) (hy a.1) (Y c a.1 a.2)
  have hj : c = true → ∀ᶠ a in F, h a (j a) = 0 := by
    intro hc
    filter_upwards with a
    apply schurZeroMode_spec
    change ∃ i, ridgeHatSpectrum (hn a.1) (y a.1) (hy a.1)
      (schurObservationProjection (N a.1) c * a.2) i = 0
    rw [hc]
    exact centeredRidgeHatSpectrum_exists_zero (hn a.1) (y a.1) (hy a.1) a.2
  obtain ⟨b,hb,B,hB,hreg⟩ := hatSpectral_effective_regular F (N ∘ I) (p ∘ I) h (x ∘ I)
    T μ c j he heH hg hx₀ hu hT hmax' (.of_forall fun a ↦ ⟨hn a.1,hp a.1⟩)
    (hratio.comp hI) (hxlim.comp hI) (.of_forall hnn) hs hweak' huEq hnlim hj
  let K := (e+1) + (H+1)/(e/2)
  have hH : 0 < H := (sq_nonneg e).trans_lt heH
  have hfrac : 0 < (H+1)/(e/2) := by positivity
  refine ⟨b,hb,B,hB,K,show 0 < (e+1) + (H+1)/(e/2) by positivity,?_⟩
  apply eventFilter_failure_tendsto PY (fun n D ↦
    FanJohnstoneRegularAt (p n) (x n) c (h ⟨n,D⟩) (j ⟨n,D⟩) b B K (T ⟨n,D⟩))
  filter_upwards [hreg,hT.eventually_const_lt (half_lt_self he),
    hT.eventually_lt_const (lt_add_one e),hmax'.eventually_lt_const (lt_add_one H),
    (hT.pow 2).eventually_lt hmax' heH] with a ha hl hr hm' htop
  have ht : 0 < T a := (half_pos he).trans hl
  have htK : T a ≤ K := hr.le.trans (le_add_of_nonneg_right hfrac.le)
  refine ⟨ht,(Real.lt_sqrt ht.le).mpr htop,htK,ha,?_⟩
  intro i
  have horig : h a i ≤ ⨆ l, h a l := le_ciSup (finite_range _).bddAbove _
  have heff := effectiveSchurHat_mem_Icc c (h a) (j a) (T a) i
    ⟨hnn a i,horig.trans hm'.le⟩ ⟨sq_nonneg _,htop.le.trans hm'.le⟩
  have hdiv := div_le_div₀ (by linarith only [hH] : 0 ≤ H+1) heff.2 (half_pos he) hl.le
  change |T a - effectiveSchurHat c (h a) (j a) (T a) i / T a| ≤ K
  rw [abs_le]
  dsimp only [K]
  constructor <;> linarith only [ht,hr,hdiv,div_nonneg heff.1 ht.le,hfrac]

end Papers.arxiv_2612_50207
