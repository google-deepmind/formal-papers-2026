/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExpectedTraceSpectralInputs
public import Papers.arxiv_2612_50207.ReducedGaussianBulkRows
public import Papers.arxiv_2612_50207.DyadicSchurCount
import Mathlib.Tactic

/-! # Moving bulk estimates under the standard Gaussian sampling law -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω D : ℕ → Type*}
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (D n)]

/-- Spectral tail bounds on the canonical data space transfer to any realization with
the same law. The estimates only require upper bounds for preimages of exceptional sets. -/
theorem HasMovingBulkTraceEstimatesOn.comp_hasLaw
    {P : ∀ n, Measure (Ω n)} {Q : ∀ n, Measure (D n)} [∀ n, IsProbabilityMeasure (Q n)]
    {T : ∀ n, Ω n → D n} (hT : ∀ n, HasLaw (T n) (Q n) (P n))
    {X : Bool → ∀ n, D n → Matrix (Fin n) (Fin (p n)) ℝ}
    {Y : Bool → ∀ n, D n → Matrix (Fin n) (Fin (q n)) ℝ}
    {hp : ∀ n, 0 < p n} {g k : ℝ} {K : Set (ℝ × ℝ)}
    (H : HasMovingBulkTraceEstimatesOn Q X Y hp g k K) :
    HasMovingBulkTraceEstimatesOn P (fun c n ω ↦ X c n (T n ω))
      (fun c n ω ↦ Y c n (T n ω)) hp g k K := by
  have outer (n : ℕ) (s : Set (D n)) : P n (T n ⁻¹' s) ≤ Q n s :=
    (Measure.le_map_apply (hT n).aemeasurable s).trans_eq (by rw [(hT n).map_eq])
  have realOuter (n : ℕ) (s : Set (D n)) :
      (P n).real (T n ⁻¹' s) ≤ (Q n).real s :=
    ENNReal.toReal_mono (measure_ne_top _ _) (outer n s)
  have prob (f : ∀ n, D n → ℝ) (hf : TendsToZeroInProbability Q f) :
      TendsToZeroInProbability P (fun n ω ↦ f n (T n ω)) := fun ε hε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf ε hε)
      (fun _ ↦ zero_le) (fun n ↦ outer n {x | ε ≤ |f n x|})
  have rate (f : ∀ n, D n → ℝ) (d : ℕ → ℝ) (hf : IsBoundedInProbabilityAtRate Q f d) :
      IsBoundedInProbabilityAtRate P (fun n ω ↦ f n (T n ω)) d := by
    intro ε hε
    obtain ⟨M,hM,hh⟩ := hf ε hε
    exact ⟨M,hM,hh.mono fun n hn ↦ (realOuter n {x | M*d n < |f n x|}).trans hn⟩
  intro z hz z₀ hz₀ hlim
  obtain ⟨hlocal,μ,ν,hν,hpsd,htr,hsupp,hweak⟩ := H z hz z₀ hz₀ hlim
  refine ⟨?_,μ,ν,hν,hpsd,htr,hsupp,fun c f ↦ prob _ (hweak c f)⟩
  obtain ⟨a,r,A,e,L,m,G,ha,hr,hA,he,hG,hbr,hlo,hhi,hsq,havg⟩ := hlocal
  refine ⟨a,r,A,(fun c n ω ↦ e c n (T n ω)),(fun c n ω ↦ L c n (T n ω)),
    (fun c n ω ↦ m c n (T n ω)),(fun c n ↦ T n ⁻¹' G c n),ha,hr,hA,
    (fun c ↦ prob _ (he c)),?_,?_,?_,?_,?_,?_⟩
  · exact fun c ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hG c)
      (fun _ ↦ measureReal_nonneg) (fun n ↦ realOuter n (G c n)ᶜ)
  · exact fun c ↦ (hbr c).mono fun n hn ω hω ↦ hn (T n ω) hω
  · intro c
    convert rate _ _ (hlo c) using 2
    rename_i n
    funext ω
    by_cases h : T n ω ∈ G c n <;> simp [Set.indicator, h]
  · intro c
    convert rate _ _ (hhi c) using 2
    rename_i n
    funext ω
    by_cases h : T n ω ∈ G c n <;> simp [Set.indicator, h]
  · exact fun c ↦ (hsq c).mono fun n hn ω hω ↦ hn (T n ω) hω
  · intro c δ hδ D₀ hD₀
    filter_upwards [havg c δ hδ D₀ hD₀] with n hn
    intro w hw hw'
    exact (realOuter n (G c n ∩ {d | (n:ℝ)^δ / ((n:ℝ)*w) <
      ‖signedSampleSchurNormalizedTrace n (X c n d) (Y c n d) (z n).1 (z n).2 (e c n d) w -
        m c n d w‖})).trans (hn w hw hw')

local notation "Noise[" n "," p "," q "]" => Fin n → EuclideanSpace ℝ (Fin (p n) ⊕ Fin (q n))

/-- The only bulk hypothesis needed for all population orientations is the moving
trace estimate on the product law of independent standard Gaussian noise rows. -/
def StandardGaussianMovingBulkEstimates (p q : ℕ → ℕ)
    (hp : ∀ n, 0 < p n) (g k : ℝ) (K : Set (ℝ × ℝ)) : Prop :=
  HasMovingBulkTraceEstimatesOn
    (fun n ↦ Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 :
      Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ))
    (fun c n ↦ ccaAnalysisRows (fun i (d : Noise[n,p,q]) ↦ toLp 2 (d i ∘ Sum.inl)) 0 c)
    (fun c n ↦ ccaAnalysisRows (fun i (d : Noise[n,p,q]) ↦ toLp 2 (d i ∘ Sum.inr)) 0 c)
    hp g k K

/-- An aligned Gaussian bulk block has the canonical row law, simultaneously for
known means and sample centering. Both centerings use the same raw rows. -/
theorem StandardGaussianMovingBulkEstimates.of_aligned_rows
    {hp : ∀ n, 0 < p n} {g k : ℝ} {K : Set (ℝ × ℝ)}
    (hbulk : StandardGaussianMovingBulkEstimates p q hp g k K)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (m : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    (A : ∀ n, Matrix (Fin (p n+1)) (Fin (p n+1)) ℝ)
    (B : ∀ n, Matrix (Fin (q n+1)) (Fin (q n+1)) ℝ)
    (hA : ∀ n, (A n)ᵀ*A n=1) (hB : ∀ n, (B n)ᵀ*B n=1)
    (ha : ∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1) (hb : ∀ n, (B n)ᵀ *ᵥ v n = Pi.single 0 1) :
    HasMovingBulkTraceEstimatesOn P
      (fun c n ↦ ccaAnalysisRows (reducedBulkXRow (R n) (m n) (A n) (B n)) 0 c)
      (fun c n ↦ ccaAnalysisRows (reducedBulkYRow (R n) (m n) (A n) (B n)) 0 c)
      hp g k K := by
  let T := fun n (ω : Ω n) (i : Fin n) ↦ reducedBulkRow (R n) (m n) (A n) (B n) i ω
  have laws (n : ℕ) : HasLaw (T n) (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 1) (P n) := by
    obtain ⟨hind,hrow⟩ := reducedBulkRow_gaussian (R n) (m n) (u n) (v n) (hu n) (hv n)
      ρ hρ (hi n) (hl n) (A n) (B n) (hA n) (hB n) (ha n) (hb n)
    exact hind.hasLaw_pi hrow
  apply HasMovingBulkTraceEstimatesOn.comp_hasLaw laws hbulk

end Papers.arxiv_2612_50207.SphericalDesign
