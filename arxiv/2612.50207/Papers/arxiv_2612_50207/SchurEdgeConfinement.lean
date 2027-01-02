/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SmallestSchurSign
public import Papers.arxiv_2612_50207.LocalEdgeSlope
public import Papers.arxiv_2612_50207.EdgeConfinementRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Confinement of the leading pencil root at the Gaussian edge in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign MeasureTheory Filter Set
open scoped Topology

/-- Tightness of a marginal edge error at a fixed scaled offset M from the center.
The tail constant is common to the offsets. For each fixed M the cutoff in n may
depend on M. The error is restricted to the event where the edge estimates apply. -/
def HasMarginalEdgeEstimateOn {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (G : ∀ n, Set (Ω n)) (err : ∀ n, Ω n → ℝ → ℝ)
    (d : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 0 < M → ∀ᶠ n in atTop,
    (P n).real (G n ∩ {ω | K*d n < |err n ω M|}) ≤ δ

/-- The probability that the leading root misses the bracket is bounded by the
exceptional event probability plus the two marginal error probabilities. -/
theorem signedSampleSchur_confinement_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {r p q : ℕ} (n : ℕ)
    (X : Ω → Matrix (Fin r) (Fin p) ℝ) (Y : Ω → Matrix (Fin r) (Fin q) ℝ)
    (hp : 0 < p) (dim : 0 < Fintype.card (Fin p ⊕ Fin q))
    {x y : ℝ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    (G : Set Ω) (e : Ω → ℝ) (L : Ω → ℝ → ℝ) {c h : ℝ} (hh : 0 ≤ h)
    (hedge : ∀ ω ∈ G, 0 < e ω-h ∧ L ω (e ω-h) ≤ -c*h ∧ c*h ≤ L ω (e ω+h)) :
    let s := fun ω ↦ selectedRidgeRoot x y ⟨0,dim⟩ (bulkGram n (fromCols (X ω) (Y ω)))
    let err := fun ω t ↦ signedSampleSchurMinEigenvalue n (X ω) (Y ω) x y hp t - L ω t
    P.real {ω | h < |s ω - e ω|} ≤ P.real Gᶜ +
      P.real (G ∩ {ω | c*h < |err ω (e ω-h)|}) + P.real (G ∩ {ω | c*h < |err ω (e ω+h)|}) := by
  intro s err
  let badL := G ∩ {ω | c*h < |err ω (e ω-h)|}
  let badU := G ∩ {ω | c*h < |err ω (e ω+h)|}
  have cover : {ω | h < |s ω - e ω|} ⊆ (Gᶜ ∪ badL) ∪ badU := by
    intro ω hω
    by_cases hg : ω ∈ G
    · by_cases hl : c*h < |err ω (e ω-h)|
      · exact Or.inl (Or.inr ⟨hg, hl⟩)
      by_cases hu : c*h < |err ω (e ω+h)|
      · exact Or.inr ⟨hg, hu⟩
      obtain ⟨hpos, hlo, hhi⟩ := hedge ω hg
      have h₁ := (abs_le.mp (le_of_not_gt hl)).2
      have h₂ := (abs_le.mp (le_of_not_gt hu)).1
      dsimp only [err] at h₁ h₂
      obtain ⟨hs₁, hs₂⟩ := signedSampleSchurMinEigenvalue_bracket n (X ω) (Y ω) hp dim hn hx hy
        hpos (show 0 < e ω+h by linarith only [hpos, hh]) (by linarith only [h₁, hlo])
        (by linarith only [h₂, hhi])
      change e ω-h ≤ s ω at hs₁
      change s ω ≤ e ω+h at hs₂
      have close : |s ω - e ω| ≤ h := abs_le.mpr
        ⟨by linarith only [hs₁], by linarith only [hs₂]⟩
      exact False.elim ((not_lt_of_ge close) hω)
    · exact Or.inl (Or.inl hg)
  exact (measureReal_mono cover).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))

/-- Confinement at rate n^(−2/3) from the two marginal edge estimates and a
positive lower bound on the conditional edge derivative near its sample-dependent zero. -/
theorem signedSampleSchur_leadingRoot_confinement
    {p q r : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Ω n → Matrix (Fin (r n)) (Fin (p n)) ℝ)
    (Y : ∀ n, Ω n → Matrix (Fin (r n)) (Fin (q n)) ℝ)
    (hp : ∀ n, 0 < p n) (x y : ℕ → ℝ) (hpen : ∀ᶠ n in atTop, 0 < x n ∧ 0 < y n)
    (e : ∀ n, Ω n → ℝ) (L : ∀ n, Ω n → ℝ → ℝ)
    (G : ∀ n, Set (Ω n)) (hG : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0))
    {e₀ b c : ℝ} (he₀ : 0 < e₀) (hb : 0 < b) (hc : 0 < c)
    (hedge : ∀ᶠ n in atTop, ∀ ω ∈ G n, e₀ ≤ e n ω ∧ L n ω (e n ω) = 0 ∧
      ∀ t ∈ Ioo (e n ω-b) (e n ω+b),
        DifferentiableAt ℝ (L n ω) t ∧ c ≤ deriv (L n ω) t) :
    let d := fun n : ℕ ↦ (n:ℝ)^(-(2/3 : ℝ))
    let dim := fun n : ℕ ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    let s := fun n ω ↦ selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩
      (bulkGram n (fromCols (X n ω) (Y n ω)))
    let err := fun n ω t ↦ signedSampleSchurMinEigenvalue n (X n ω) (Y n ω) (x n) (y n) (hp n) t
      - L n ω t
    HasMarginalEdgeEstimateOn P G (fun n ω M ↦ err n ω (e n ω-M*d n)) d →
    HasMarginalEdgeEstimateOn P G (fun n ω M ↦ err n ω (e n ω+M*d n)) d →
    IsBoundedInProbabilityAtRate P (fun n ω ↦ s n ω - e n ω) d := by
  intro d dim s err hminus hplus δ hδ
  have hδ₃ : 0 < δ/3 := by positivity
  obtain ⟨K₁, hK₁, h₁⟩ := hminus (δ/3) hδ₃
  obtain ⟨K₂, _, h₂⟩ := hplus (δ/3) hδ₃
  let M := max K₁ K₂ / c
  have hM : 0 < M := div_pos (hK₁.trans_le (le_max_left _ _)) hc
  have hMc : c*M = max K₁ K₂ := by dsimp [M]; field_simp
  have hd : Tendsto d atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have hwidth := hd.const_mul M
  rw [mul_zero] at hwidth
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), hpen, hedge, hG.eventually_lt_const hδ₃,
    hwidth.eventually_lt_const hb, hwidth.eventually_lt_const he₀, h₁ M hM, h₂ M hM]
    with n hn hxy hreg hbase hnb hne hlo hhi
  have hd₀ : 0 ≤ d n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hh : 0 ≤ M*d n := mul_nonneg hM.le hd₀
  have tail := signedSampleSchur_confinement_tail_le (P n) n (X n) (Y n) (hp n) (dim n) hn
    hxy.1 hxy.2 (G n) (e n) (L n) (c := c) (h := M*d n) hh (by
      intro ω hω
      obtain ⟨he, hz, hder⟩ := hreg ω hω
      obtain ⟨left, right⟩ := edge_signs_of_local_slope hz (fun t ht ↦ (hder t ht).1.hasDerivAt)
        (fun t ht ↦ (hder t ht).2) hh hnb
      exact ⟨sub_pos.mpr (hne.trans_le he), left, right⟩)
  have enlarge (Z : Ω n → ℝ) {K : ℝ} (hK : K ≤ max K₁ K₂) :
      (P n).real (G n ∩ {ω | c*(M*d n) < |Z ω|}) ≤ (P n).real (G n ∩ {ω | K*d n < |Z ω|}) := by
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    have hk : K*d n ≤ c*(M*d n) := by
      rw [← mul_assoc, hMc]
      exact mul_le_mul_of_nonneg_right hK hd₀
    exact ⟨hω.1, hk.trans_lt hω.2⟩
  have hleft := (enlarge (fun ω ↦ err n ω (e n ω-M*d n)) (le_max_left K₁ K₂)).trans hlo
  have hright := (enlarge (fun ω ↦ err n ω (e n ω+M*d n)) (le_max_right K₁ K₂)).trans hhi
  exact tail.trans ((add_le_add (add_le_add hbase.le hleft) hright).trans (by linarith))

end Papers.arxiv_2612_50207
