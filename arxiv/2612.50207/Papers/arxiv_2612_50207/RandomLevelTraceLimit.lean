/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RandomLevelBoundary
public import Papers.arxiv_2612_50207.EmpiricalCutoffTail
public import Papers.arxiv_2612_50207.CutoffTraceAtSize
public import Papers.arxiv_2612_50207.LimitingCutoffTail
import Mathlib.Tactic

/-! # Removing the spectral cutoff at a data-dependent exterior level -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory Set SphericalDesign
open scoped Topology BoundedContinuousFunction Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Gram" n => Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ

/-- The local conclusions of Proposition C.2 used to pass from bounded continuous
tests to the singular test at the upper edge. Counts include multiplicities. -/
structure RandomLevelEdgeEstimates (N : ℕ → ℕ) (P : ∀ n, Measure (Ω n))
    (S : Bool → ∀ n, Ω n → Gram n) (x y η : ℕ → ℝ)
    (dim : ∀ n, 0 < Fintype.card (Fin (p n) ⊕ Fin (q n))) (e : ℝ) : Prop where
  leading : ∀ c, TendsToZeroInProbability P (fun n ω ↦
    selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S c n ω)-e)
  count : ∃ R > (0:ℝ), ∃ K > (0:ℝ), ∀ u > 0, 2*u ≤ R →
    Tendsto (fun n ↦ (P n).real {ω | ¬ ∀ c : Bool,
      ((Finset.univ.filter fun j ↦ |selectedRidgeRoot (x n) (y n) j (S c n ω)-e| ≤ u).card : ℝ)
        ≤ K*(N n)*(2*u*Real.sqrt (2*u))+(N n:ℝ)^(1/2:ℝ)}) atTop (𝓝 0)
  truncation : ∃ R > (0:ℝ), ∃ A > (0:ℝ), ∀ u > 0, u < R → ∀ b > A*Real.sqrt u,
    Tendsto (fun n ↦ (P n).real {ω | ¬ ∀ c : Bool,
      HasUniformEdgeTruncation (N n) (S c n ω) (x n) (y n) (dim n) u (η n) b}) atTop (𝓝 0)

/-- A common matrix weak limit and Gaussian edge bounds give the same random-level
trace limit for the two centerings. The same prescribed weak limit works for every admissible bandwidth and level.
The level can equal the top root, and its limit can equal the boundary. -/
theorem smoothedRidgeTrace_randomLevel_for_measure
    (N : ℕ → ℕ) (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : Bool → ∀ n, Ω n → Gram n) (x y η : ℕ → ℝ)
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop)
    (dim : ∀ n, 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)))
    {M e : ℝ} (hM : 0 ≤ M) (hdim : ∀ᶠ n in atTop, ((p n+q n:ℕ):ℝ)/N n ≤ M)
    (hS : ∀ c n ω, (S c n ω).PosSemidef) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hη : Tendsto η atTop (𝓝 0)) (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htr : ∀ D, MeasurableSet D → (μ D).trace = ν.real D)
    (weak : ∀ c, HasRidgeMatrixWeakLimitAtSize N P (S c) x y μ)
    (hloc : RandomLevelEdgeEstimates N P S x y η dim e) :
    (∀ᵐ z ∂ν, z ≤ e) ∧ ν {e} = 0 ∧ ∀ t₀ ≥ e,
        μ.Integrable (fun z ↦ (t₀-z)⁻¹) ∧ ∀ t : Bool → ∀ n, Ω n → ℝ,
        (∀ c, TendsToZeroInProbability P (fun n ω ↦ t c n ω-t₀)) →
        (∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), ∀ c,
          selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S c n ω) ≤ t c n ω) →
        ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤
          ‖smoothedRidgeTrace (N n) (S c n ω) (x n) (y n) (η n) (t c n ω) -
            (-(∫ᵛ z, (t₀-z)⁻¹ ∂•μ))‖}) atTop (𝓝 0) := by
  have dom := matrixTrace_variation_le μ ν hpos htr
  let _ : IsFiniteMeasure μ.variation := isFiniteMeasure_of_le ν dom
  obtain ⟨R,hR,K,_,count⟩ := hloc.count
  have bd := ridgeTrace_boundary_of_windowCounts P (S false) x y ν hn hN dim
    (hS false) hx hy hR ((weak false).trace hpos htr) (hloc.leading false) (K := K) (by
      intro u hu huR
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (count u hu huR)
        (fun _ ↦ measureReal_nonneg)
      exact fun n ↦ measureReal_mono (fun ω hbad hall ↦ hbad (hall false)) (measure_ne_top _ _))
  obtain ⟨W,hW,A,_,tail⟩ := hloc.truncation
  refine ⟨bd.1,bd.2.1,?_⟩
  intro t₀ he
  have limitTail {τ : ℝ} (hτ : 0 < τ) (hτR : 2*τ ≤ R/4) :=
    limitingInverse_integrable_and_cutoff_tail μ ν dom bd.1 bd.2.1 bd.2.2.1
      (fun r hr hcap ↦ (bd.2.2.2 r hr hcap).2) he hτ hτR
  refine ⟨(limitTail (τ := R/16) (by positivity) (by linarith)).1,?_⟩
  intro t ht above δ hδ
  have eps : 0 < δ/3 := by positivity
  have small (a b : ℝ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, a*Real.sqrt (b*τ) < δ/3 := by
    have h : Continuous (fun τ : ℝ ↦ a*Real.sqrt (b*τ)) := by fun_prop
    have h₀ : Tendsto (fun τ : ℝ ↦ a*Real.sqrt (b*τ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h₀.eventually_lt_const eps
  have cap : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < min (R/8) (W/3) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (lt_min (by positivity) (by positivity))
  have posτ : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  obtain ⟨τ,hτ,hr,hemp,hlim⟩ := (posτ.and
    (cap.and ((small A 3).and (small (8*(8*K)) 2)))).exists
  have hτR := lt_min_iff.mp hr
  let χ := fixedEdgeCutoff e τ
  let target := -(∫ᵛ z, (t₀-z)⁻¹ ∂•μ)
  let cutTarget := -(∫ᵛ z, χ z*(t₀-z)⁻¹ ∂•μ)
  have hlimTail : ‖cutTarget-target‖ < δ/3 := by
    apply lt_of_le_of_lt _ hlim
    simpa only [cutTarget,target,neg_sub_neg] using (limitTail hτ (by linarith [hτR.1])).2
  let good := fun n ↦ {ω | ∀ c : Bool,
    HasUniformEdgeTruncation (N n) (S c n ω) (x n) (y n) (dim n) (3*τ) (η n) (δ/3)}
  have hg : Tendsto (fun n ↦ P n (good n)ᶜ) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (good n)ᶜ)).mp
      (tail (3*τ) (by positivity) (by linarith [hτR.2]) (δ/3) hemp)
  let bad := fun c n ↦ {ω | δ ≤ ‖smoothedRidgeTrace (N n) (S c n ω) (x n) (y n)
    (η n) (t c n ω) - target‖}
  have each (c : Bool) : Tendsto (fun n ↦ P n (bad c n)) atTop (𝓝 0) := by
    let s n ω := selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S c n ω)
    let cut n ω := cutoffSmoothedRidgeTrace (N n) (S c n ω) (x n) (y n) χ (η n) (t c n ω)
    have hcut := (cutoffSmoothedRidgeTraceAtSize_tendsTo N P (S c) x y μ (weak c) hM hdim
      (.of_forall (hS c)) (.of_forall fun n ↦ ⟨hx n,hy n⟩) hτ he χ
      (fixedEdgeCutoff_spec e hτ).1 (fixedEdgeCutoff_spec e hτ).2.2 hη (t c) (ht c)).2 (δ/3) eps
    have hcut' : Tendsto (fun n ↦ P n {ω | δ/3 ≤ ‖cut n ω-cutTarget‖}) atTop (𝓝 0) := by
      simpa only [abs_of_nonneg (norm_nonneg _)] using hcut
    have hall := (hg.add hcut').add (hloc.leading c τ hτ)
    simp only [add_zero] at hall
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hall (.of_forall fun _ ↦ zero_le)
    filter_upwards [above] with n habove
    refine (measure_mono_ae (t := ((good n)ᶜ ∪ {ω | δ/3 ≤ ‖cut n ω-cutTarget‖}) ∪
      {ω | τ ≤ |s n ω-e|}) ?_).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    filter_upwards [habove] with ω hlevel
    intro hbad
    by_contra hout
    have hg' : ω ∈ good n := by
      by_contra h
      exact hout (Or.inl (Or.inl h))
    have hcut'' : ‖cut n ω-cutTarget‖ < δ/3 :=
      lt_of_not_ge fun h ↦ hout (Or.inl (Or.inr h))
    have hclose : s n ω ≤ e+τ := by
      have h := (abs_lt.mp (lt_of_not_ge (fun h ↦ hout (Or.inr h)) : |s n ω-e| < τ)).2
      linarith
    have hbound := smoothedRidgeTrace_sub_cutoff_le (N n) (S c n ω) (x n) (y n) (dim n)
      (hS c n ω) (hx n) (hy n) hτ hclose (hlevel c) (hg' c)
    let Z := smoothedRidgeTrace (N n) (S c n ω) (x n) (y n) (η n) (t c n ω)
    change δ ≤ ‖Z-target‖ at hbad
    change ‖Z-cut n ω‖ ≤ δ/3 at hbound
    have h₁ := dist_triangle Z (cut n ω) target
    have h₂ := dist_triangle (cut n ω) cutTarget target
    simp only [dist_eq_norm] at h₁ h₂
    linarith only [hbad,hbound,hcut'',hlimTail,h₁,h₂]
  have both := (each false).add (each true)
  rw [add_zero] at both
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds both (fun _ ↦ zero_le)
  intro n
  refine (measure_mono (t := bad false n ∪ bad true n) ?_).trans (measure_union_le _ _)
  rintro ω ⟨c,hc⟩
  cases c
  · exact Or.inl hc
  · exact Or.inr hc

/-- A common matrix weak limit and Gaussian edge bounds give the same random-level
trace limit for the two centerings. The limit measure is chosen before the level.
The level can equal the top root, and its limit can equal the boundary. -/
theorem smoothedRidgeTrace_randomLevel_of_weakLimit
    (N : ℕ → ℕ) (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : Bool → ∀ n, Ω n → Gram n) (x y η : ℕ → ℝ)
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop)
    (dim : ∀ n, 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)))
    {M e : ℝ} (hM : 0 ≤ M) (hdim : ∀ᶠ n in atTop, ((p n+q n:ℕ):ℝ)/N n ≤ M)
    (hS : ∀ c n ω, (S c n ω).PosSemidef) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hη : Tendsto η atTop (𝓝 0)) (hw : HasCommonRidgeMatrixWeakLimitAtSize N P S x y)
    (hloc : RandomLevelEdgeEstimates N P S x y η dim e) :
    ∃ (μ : VectorMeasure ℝ Two) (ν : Measure ℝ), IsFiniteMeasure ν ∧
      (∀ D, MeasurableSet D → (μ D).PosSemidef) ∧
      (∀ D, MeasurableSet D → (μ D).trace = ν.real D) ∧
      (∀ c, HasRidgeMatrixWeakLimitAtSize N P (S c) x y μ) ∧
      (∀ᵐ z ∂ν, z ≤ e) ∧ ν {e} = 0 ∧ ∀ t₀ ≥ e,
        μ.Integrable (fun z ↦ (t₀-z)⁻¹) ∧ ∀ t : Bool → ∀ n, Ω n → ℝ,
        (∀ c, TendsToZeroInProbability P (fun n ω ↦ t c n ω-t₀)) →
        (∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), ∀ c,
          selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S c n ω) ≤ t c n ω) →
        ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤
          ‖smoothedRidgeTrace (N n) (S c n ω) (x n) (y n) (η n) (t c n ω) -
            (-(∫ᵛ z, (t₀-z)⁻¹ ∂•μ))‖}) atTop (𝓝 0) := by
  obtain ⟨μ,ν,hν,hpos,htr,weak⟩ := hw
  let _ : IsFiniteMeasure ν := hν
  exact ⟨μ,ν,hν,hpos,htr,weak,smoothedRidgeTrace_randomLevel_for_measure
    N P S x y η hn hN dim hM hdim hS hx hy hη μ ν hpos htr weak hloc⟩

end Papers.arxiv_2612_50207
