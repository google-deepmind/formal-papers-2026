/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatRegularityNeighborhood
public import Papers.arxiv_2612_50207.DysonConditionalEdge
public import Papers.arxiv_2612_50207.HatSpectralEdgeProbability
public import Papers.arxiv_2612_50207.WeakBulkScalarCompact

/-! # A common interval of regularity for both empirical conditional edges -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

private theorem tendsto_with_centering {α β : Type*} {l : Filter α} {f : α × Bool → β}
    {v : Filter β} (h : ∀ c, Tendsto (fun a ↦ f (a,c)) l v) :
    Tendsto f (l ×ˢ (⊤ : Filter Bool)) v := by
  intro s hs
  exact mem_prod_top.mpr (eventually_all.mpr fun c ↦ h c hs)

/-- Under the weak and largest-eigenvalue Gram limits, fixed positive constants
work for both centering conventions and every level within a fixed radius of the
corresponding empirical edge. Penalties may vary along converging sequences. -/
theorem ridgeHatConditionalEdge_uniform_regularity {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    {N q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (R : ∀ n, Fin (N n) → Ω n → EuclideanSpace ℝ (Fin (q n)))
    (m : ∀ n, EuclideanSpace ℝ (Fin (q n))) (y : ℕ → ℝ) (hy : ∀ n, 0 < y n)
    {γy y₀ : ℝ} (hγy : 0 < γy) (hy₀ : 0 < y₀) (hyLim : Tendsto y atTop (𝓝 y₀))
    (p : ℕ → ℕ) (hp : ∀ᶠ n in atTop, 0 < p n) (x : ℕ → ℝ) {γx x₀ : ℝ}
    (hγx : 0 < γx) (hγ : Tendsto (fun n ↦ (p n : ℝ)/N n) atTop (𝓝 γx))
    (hx₀ : 0 < x₀) (hx : Tendsto x atTop (𝓝 x₀)) :
    let Y := fun (c : Bool) n (ω : Ω n) ↦ ccaAnalysisRows (R n) (m n) c ω
    let h := fun c n (ω : Ω n) ↦ ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n ω)
    let E := fun c n (ω : Ω n) ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)
    (∀ c, TendsToZeroInProbability P (fun n ω ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n ω) j) - (1+Real.sqrt γy)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n ω) j) -
        ∫ s, f s ∂(companionMarchenkoPastur γy))) →
    ∃ r > (0 : ℝ), ∃ b > (0 : ℝ), ∃ B > (0 : ℝ),
      Tendsto (fun n ↦ P n {ω | ¬ ∀ c (t : ℝ), |t-E c n ω| ≤ r →
        SchurEdgeRegularAt (p n) (x n) (h c n ω) b B t}) atTop (𝓝 0) := by
  intro Y h E hmax hweak
  let μ := companionHatLaw γy y₀
  let H := companionHatEdge γy y₀
  let e := companionConditionalEdge γx γy x₀ y₀
  have hedge := (companionConditionalEdge_spec hγx hγy hx₀ hy₀).1
  have he : 0 < e := hedge.1
  have hH : e^2 < H := (Real.lt_sqrt he.le).mp hedge.2
  have hu := companionSchurCriticalPoint_spec hγx hγy hy₀ he hH
  have hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H :=
    ridgeHatLaw_ae_mem (sq_nonneg _) hy₀ (companionMarchenkoPastur_ae_mem γy hγy)
  obtain ⟨hM,hW⟩ := ridgeHatSpectralLimits_companionMarchenkoPastur
    P hn R m y hy hγy hy₀ hyLim hmax hweak
  have hE := ridgeHatConditionalEdge_tendsTo_companionConditionalEdge
    P hn R m y hy hγy hy₀ hyLim p hp x hγx hγ hx₀ hx hmax hweak
  let L := asymptoticEventFilter P
  let F := L ×ˢ (⊤ : Filter Bool)
  let I (a : (Σ n, Ω n) × Bool) := a.1.1
  let k (a : (Σ n, Ω n) × Bool) := h a.2 a.1.1 a.1.2
  let edge (a : (Σ n, Ω n) × Bool) := E a.2 a.1.1 a.1.2
  have hI : Tendsto I F atTop := (eventFilter_tendsto_sampleIndex P).comp
    (tendsto_fst : Tendsto Prod.fst F L)
  have hdim : ∀ᶠ a in F, 0 < N (I a) ∧ 0 < p (I a) :=
    (hI.eventually hp).mono fun a ha ↦ ⟨hn (I a),ha⟩
  have hnn : ∀ᶠ a in F, ∀ j, 0 ≤ k a j := .of_forall fun a ↦
    ridgeHatSpectrum_nonneg (hn (I a)) (y (I a)) (hy (I a)) (Y a.2 (I a) a.1.2)
  have hcenter : Tendsto edge F (𝓝 e) := tendsto_with_centering fun c ↦
    (tendsto_asymptoticEventFilter P (E c) e).mpr (hE c)
  have hm : Tendsto (fun a ↦ ⨆ j, k a j) F (𝓝 H) := tendsto_with_centering fun c ↦
    (tendsto_asymptoticEventFilter P (fun n ω ↦ ⨆ j, h c n ω j) H).mpr (hM c)
  have hw : HasWeakHatLimit F (N ∘ I) k μ := fun f ↦ tendsto_with_centering fun c ↦
    (tendsto_asymptoticEventFilter P (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ j, f (h c n ω j))
      (∫ s, f s ∂μ)).mpr (hW c f)
  obtain ⟨r,hr,b,hb,B,hB,hreg⟩ := hatSpectral_regular_near_center F (N ∘ I) (p ∘ I) k (x ∘ I)
    edge μ he hH hγx hx₀ hu.1 hcenter hm hdim (hγ.comp hI) (hx.comp hI) hnn hs hw hu.2
  refine ⟨r,hr,b,hb,B,hB,?_⟩
  change ∀ᶠ a : Σ n, Ω n in L, ∀ c (t : ℝ), |t-E c a.1 a.2| ≤ r →
    SchurEdgeRegularAt (p a.1) (x a.1) (h c a.1 a.2) b B t
  exact mem_prod_top.mp hreg

end Papers.arxiv_2612_50207
