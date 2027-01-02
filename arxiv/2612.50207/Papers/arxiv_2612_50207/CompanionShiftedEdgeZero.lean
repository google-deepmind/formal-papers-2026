/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionShiftedEdgeContinuity
public import Papers.arxiv_2612_50207.CompanionShiftedEdgeMonotone
public import Papers.arxiv_2612_50207.CompanionShiftedEdgeLeft
public import Papers.arxiv_2612_50207.CompanionShiftedEdgeRight
public import Papers.arxiv_2612_50207.CompanionCriticalPointLimits
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # The unique zero of the population shifted edge in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction

/-- The shifted edge crosses zero exactly once between zero and the square root
of the upper endpoint of the ridge hat spectrum. -/
theorem companionShiftedEdge_existsUnique_zero {γx γy x y : ℝ} (hγx : 0 < γx)
    (hγy : 0 < γy) (hx : 0 < x) (hy : 0 < y) :
    ∃! t : ℝ, t ∈ Ioo 0 (Real.sqrt (companionHatEdge γy y)) ∧
      companionShiftedEdge γx γy x y t = 0 := by
  let b := Real.sqrt (companionHatEdge γy y)
  let L := companionShiftedEdge γx γy x y
  have hb : 0 < b := by dsimp [b,companionHatEdge]; positivity
  have hleft : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  obtain ⟨a,ha,hneg⟩ := (hleft.and
    (companionShiftedEdge_neg_near_zero (x := x) hγx hγy hy)).exists
  have hright : ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b := Ioo_mem_nhdsLT ha.2
  obtain ⟨d,hd,hpos⟩ := (hright.and
    (companionShiftedEdge_pos_near_right hγx hγy hx hy)).exists
  have hc : ContinuousOn L (Icc a d) :=
    (companionShiftedEdge_continuousOn hγx hγy hy).mono
      (fun t ht ↦ ⟨ha.1.trans_le ht.1, ht.2.trans_lt hd.2⟩)
  obtain ⟨e, he, he₀⟩ := intermediate_value_Ioo hd.1.le hc
    (show 0 ∈ Ioo (L a) (L d) from ⟨hneg,hpos⟩)
  have heU : e ∈ Ioo 0 b := ⟨ha.1.trans he.1,he.2.trans hd.2⟩
  refine ⟨e,⟨heU,he₀⟩,?_⟩
  rintro t ⟨ht,ht₀⟩
  exact (companionShiftedEdge_strictMonoOn hγx hγy hx hy).injOn ht heU (ht₀.trans he₀.symm)

/-- The deterministic center selected by the population signed-covariance equation. -/
noncomputable def companionConditionalEdge (γx γy x y : ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Ioo 0 (Real.sqrt (companionHatEdge γy y)) ∧
    companionShiftedEdge γx γy x y t = 0}

/-- The center is an interior zero, and the shifted edge has the sign of the
displacement from the center throughout the admissible interval. -/
theorem companionConditionalEdge_spec {γx γy x y : ℝ} (hγx : 0 < γx) (hγy : 0 < γy)
    (hx : 0 < x) (hy : 0 < y) :
    let e := companionConditionalEdge γx γy x y
    let U := Ioo 0 (Real.sqrt (companionHatEdge γy y))
    let L := companionShiftedEdge γx γy x y
    e ∈ U ∧ L e = 0 ∧ ∀ t ∈ U, (L t < 0 ↔ t < e) ∧ (0 < L t ↔ e < t) := by
  let D := {t : ℝ | t ∈ Ioo 0 (Real.sqrt (companionHatEdge γy y)) ∧
    companionShiftedEdge γx γy x y t = 0}
  obtain ⟨e,he,huniq⟩ := companionShiftedEdge_existsUnique_zero hγx hγy hx hy
  have hleast : IsLeast D e := ⟨he,fun t ht ↦ (huniq t ht).ge⟩
  have heq : companionConditionalEdge γx γy x y = e := hleast.csInf_eq
  dsimp only
  rw [heq]
  refine ⟨he.1,he.2,?_⟩
  intro t ht
  have hmono := companionShiftedEdge_strictMonoOn hγx hγy hx hy
  rw [← he.2]
  exact ⟨hmono.lt_iff_lt ht he.1,hmono.lt_iff_lt he.1 ht⟩

/-- For each centering the random conditional center tends to the population zero
under the Gram weak law and largest-eigenvalue limit, with no assumed scalar zero. -/
theorem ridgeHatConditionalEdge_tendsTo_companionConditionalEdge {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    {N q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (R : ∀ n, Fin (N n) → Ω n → EuclideanSpace ℝ (Fin (q n)))
    (m : ∀ n, EuclideanSpace ℝ (Fin (q n))) (y : ℕ → ℝ) (hy : ∀ n, 0 < y n)
    {γy y₀ : ℝ} (hγy : 0 < γy) (hy₀ : 0 < y₀) (hyLim : Tendsto y atTop (𝓝 y₀))
    (p : ℕ → ℕ) (hp : ∀ᶠ n in atTop, 0 < p n) (x : ℕ → ℝ) {γx x₀ : ℝ}
    (hγx : 0 < γx) (hγ : Tendsto (fun n ↦ (p n : ℝ)/N n) atTop (𝓝 γx))
    (hx₀ : 0 < x₀) (hx : Tendsto x atTop (𝓝 x₀)) :
    let Y := fun (c : Bool) n (ω : Ω n) ↦ ccaAnalysisRows (R n) (m n) c ω
    (∀ c, TendsToZeroInProbability P (fun n ω ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n ω) j) - (1+Real.sqrt γy)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n ω) j) -
        ∫ s, f s ∂(companionMarchenkoPastur γy))) →
    ∀ c, TendsToZeroInProbability P (fun n ω ↦
      ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω) -
        companionConditionalEdge γx γy x₀ y₀) := by
  intro Y hmax hweak c
  obtain ⟨he,hzero,_⟩ := companionConditionalEdge_spec hγx hγy hx₀ hy₀
  exact (ridgeHatCriticalPointLimits_of_companionGramLimits P hn R m y hy hγy hy₀ hyLim
    p hp x hγx hγ hx he.1 ((Real.lt_sqrt he.1.le).mp he.2) hmax hweak c).2.2 hx₀ hzero

end Papers.arxiv_2612_50207
