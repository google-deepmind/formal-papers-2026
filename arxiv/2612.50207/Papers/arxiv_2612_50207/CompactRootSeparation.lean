/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.StrongSignalSeparation
public import Papers.arxiv_2612_50207.CompactUniformError
import Mathlib.Tactic

/-! # From pointwise spectral limits to uniform separation (Lemma B.2)

The relative change of the ridge denominator controls the Rayleigh quotient.
This gives a deterministic modulus on a positive penalty set for every Gram
matrix, so the finite-net argument needs no probabilistic bound on its norm.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp Set Filter MeasureTheory
open scoped Topology

section Roots
variable {p q : ℕ}
local notation "J" => Fin p ⊕ Fin q
local notation "M" => Matrix J J ℝ

private theorem quotient_change {m d e h ℓ : ℝ} (hd : 0 < d) (he : 0 < e)
    (hℓ : 0 < ℓ) (hm : |m/d| ≤ 1)
    (hde : ℓ*|e-d| ≤ h*e) : |m/d-m/e| ≤ h/ℓ := by
  rw [show m/d-m/e = (m/d)*(e-d)/e by field_simp, abs_div, abs_mul, abs_of_pos he]
  apply (div_le_iff₀ he).2
  calc
    _ ≤ 1*|e-d| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    _ ≤ (h/ℓ)*e := by
      rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ hℓ]
      linarith only [hde]

/-- Every ordered signed root changes by at most the sup-norm change in the two
penalties divided by their common positive lower bound. -/
theorem selectedRidgeRoot_sub_le_relative (S : M) (hS : S.PosSemidef)
    (k : Fin (Fintype.card J)) {ℓ : ℝ} (hℓ : 0 < ℓ) {z w : ℝ × ℝ}
    (hz : ℓ ≤ z.1 ∧ ℓ ≤ z.2) (hw : ℓ ≤ w.1 ∧ ℓ ≤ w.2) :
    selectedRidgeRoot z.1 z.2 k S - selectedRidgeRoot w.1 w.2 k S ≤ dist z w / ℓ := by
  let B (a : ℝ × ℝ) := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ a.1 a.2
  obtain ⟨F,hF,_⟩ := selectedRidgeBasis_spec S hS (hℓ.trans_le hz.1) (hℓ.trans_le hz.2)
  obtain ⟨G,hG,_⟩ := selectedRidgeBasis_spec S hS (hℓ.trans_le hw.1) (hℓ.trans_le hw.2)
  obtain ⟨v,hv,hn,hu⟩ := (G.courantFischer k).2 _ (F.leading_finrank k).ge
  have hl := (F.courantFischer k).1 v hv hn
  let d (a : ℝ × ℝ) := v ⬝ᵥ (B a *ᵥ v)
  let m := v ⬝ᵥ (ridgeCrossMatrix S *ᵥ v)
  let a := v ∘ Sum.inl
  let b := v ∘ Sum.inr
  let X := ‖toLp 2 a‖^2
  let Y := ‖toLp 2 b‖^2
  let base := a ⬝ᵥ (S.toBlocks₁₁ *ᵥ a) + b ⬝ᵥ (S.toBlocks₂₂ *ᵥ b)
  have hbase : 0 ≤ base := by
    apply add_nonneg
    · have h : S.toBlocks₁₁.PosSemidef := hS.submatrix Sum.inl
      simpa only [star_trivial] using h.dotProduct_mulVec_nonneg a
    · have h : S.toBlocks₂₂.PosSemidef := hS.submatrix Sum.inr
      simpa only [star_trivial] using h.dotProduct_mulVec_nonneg b
  have form (s : ℝ × ℝ) : d s = base + s.1*X + s.2*Y := by
    simp [d, B, ridgeMatrix, fromBlocks_mulVec, dotProduct_block, add_mulVec, dotProduct_add,
      smul_mulVec, dotProduct_smul, dot_self_eq_normSq, base, X, Y, a, b]
    ring
  have hd : 0 < d z := by simpa only [star_trivial] using F.metric_pos.dotProduct_mulVec_pos hn
  have he : 0 < d w := by simpa only [star_trivial] using G.metric_pos.dotProduct_mulVec_pos hn
  have hm := (ridgeRayleighQuotient_abs_lt_one S hS (hℓ.trans_le hz.1) (hℓ.trans_le hz.2) v hn).le
  have hX : 0 ≤ X := sq_nonneg _
  have hY : 0 ≤ Y := sq_nonneg _
  have hδ : |d w - d z| ≤ dist z w * (X+Y) := by
    rw [form w, form z, show base+w.1*X+w.2*Y-(base+z.1*X+z.2*Y) =
      (w.1-z.1)*X + (w.2-z.2)*Y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hX, abs_of_nonneg hY, mul_add]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm w.1, abs_sub_comm w.2]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hY)
  have hden : ℓ*(X+Y) ≤ d w := by
    rw [form w, mul_add]
    linarith only [hbase, mul_le_mul_of_nonneg_right hw.1 hX, mul_le_mul_of_nonneg_right hw.2 hY]
  have hc : ℓ * |d w-d z| ≤ dist z w * d w := calc
    _ ≤ ℓ*(dist z w*(X+Y)) := mul_le_mul_of_nonneg_left hδ hℓ.le
    _ = dist z w*(ℓ*(X+Y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden dist_nonneg
  have hs := (le_abs_self _).trans (quotient_change (m := m) hd he hℓ hm hc)
  change F.root k ≤ m/d z at hl
  change m/d w ≤ G.root k at hu
  rw [← hF, ← hG]
  linarith only [hs, hl, hu]

end Roots

/-- Compact form of the separation lemma. A continuous positive lower limit for
the gap and fixed-penalty lower-tail control give uniform separation for both
fits on one event. The input is pointwise in the penalty and centering convention. -/
theorem compact_separation_of_pointwise_gap {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {p q : ℕ → ℕ} (D : ∀ n, Bool → Ω n → Matrix (Fin n) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (dim : ∀ n, 2 ≤ Fintype.card (Fin (p n) ⊕ Fin (q n)))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hne : K.Nonempty)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hp : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2)
    (f : (ℝ × ℝ) → ℝ) (hf : ContinuousOn f K) (hpos : ∀ z ∈ K, 0 < f z)
    (htail : ∀ z ∈ K, ∀ c : Bool, ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | leadingRidgeGap (dim n) z.1 z.2 (empiricalGram (D n c ω)) < f z - ε}) atTop (𝓝 0)) :
    ∃ g : ℝ, 0 < g ∧ Tendsto (fun n ↦ (P n).real {ω | ∀ c : Bool,
      uniformRidgeSeparation (D n c ω) (dim n) K g}) atTop (𝓝 1) := by
  classical
  obtain ⟨s,hs,hmin⟩ := hK.exists_isMinOn hne hf
  let δ := f s
  have hδ : 0 < δ := hpos s hs
  let gap (n) (c : Bool) (ω : Ω n) (z : ℝ × ℝ) :=
    leadingRidgeGap (dim n) z.1 z.2 (empiricalGram (D n c ω))
  let bad (c : Bool) (n) := {ω | ∃ z ∈ K, δ/2 < δ-gap n c ω z}
  have hbad (c : Bool) : Tendsto (fun n ↦ (P n).real (bad c n)) atTop (𝓝 0) := by
    apply compact_uniform_error_of_lipschitz P K hK (fun n ω z ↦ δ-gap n c ω z)
      (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ.nullMeasurableSet) (by simp)
      (C := 2/ℓ) (by positivity) _ _ (δ/2) (half_pos hδ)
    · intro n ω _ z hz w hw
      let S := empiricalGram (D n c ω)
      have hS := empiricalGram_posSemidef (D n c ω)
      have h₁ := selectedRidgeRoot_sub_le_relative S hS ((0 : Fin 2).castLE (dim n)) hℓ (hp w hw) (hp z hz)
      have h₂ := selectedRidgeRoot_sub_le_relative S hS ((1 : Fin 2).castLE (dim n)) hℓ (hp z hz) (hp w hw)
      rw [dist_comm w z] at h₁
      change δ-(_-_) ≤ δ-(_-_) + 2/ℓ*dist z w
      rw [show 2/ℓ*dist z w = dist z w/ℓ + dist z w/ℓ by ring]
      linarith only [h₁, h₂]
    · intro z hz ε hε
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (htail z hz c ε hε) (fun _ ↦ measureReal_nonneg)
      intro n
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      change ε < δ-gap n c ω z at hω
      change gap n c ω z < f z-ε
      have hle : δ ≤ f z := hmin hz
      linarith
  refine ⟨δ/2, half_pos hδ, ?_⟩
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).sub ((hbad false).add (hbad true))
  simp only [zero_add, sub_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
  intro n
  let good := {ω | ∀ c : Bool, uniformRidgeSeparation (D n c ω) (dim n) K (δ/2)}
  have cover : (univ : Set (Ω n)) ⊆ good ∪ (bad false n ∪ bad true n) := by
    intro ω _
    by_cases hb : ω ∈ bad false n ∪ bad true n
    · exact Or.inr hb
    apply Or.inl
    intro c
    have hn : ω ∉ bad c n := by
      cases c
      · exact fun h ↦ hb (Or.inl h)
      · exact fun h ↦ hb (Or.inr h)
    have lower (z : K) : δ/2 ≤ gap n c ω z := by
      by_contra! h
      exact hn ⟨z, z.property, by linarith⟩
    let _ : Nonempty K := hne.to_subtype
    refine ⟨lt_of_lt_of_le (show 0 < δ/2/2 by positivity) (le_ciInf fun z ↦ ?_),
      le_ciInf lower⟩
    exact (div_le_div_of_nonneg_right (lower z) (by norm_num)).trans
      (half_leadingRidgeGap_le_root _ (empiricalGram_posSemidef _) _ (hℓ.trans_le (hp z z.2).1)
        (hℓ.trans_le (hp z z.2).2))
  have hu := (measureReal_mono (μ := P n) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [probReal_univ] at hu
  change 1 - _ ≤ (P n).real good
  linarith only [hu]

end Papers.arxiv_2612_50207
