/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurRootProbability
public import Papers.arxiv_2612_50207.ContinuousExteriorSchur
public import Papers.arxiv_2612_50207.SignalSchurNormLimit
public import Papers.arxiv_2612_50207.EmpiricalSchurOrder
public import Papers.arxiv_2612_50207.TwoSchurOrderNorm
public import Papers.arxiv_2612_50207.CompactExteriorBrackets
import Mathlib.Tactic

/-! # Uniform convergence of the empirical signal Schur complement in the exterior -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

private abbrev Point := (ℝ × ℝ) × ℝ
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {p q : ℕ → ℕ}
variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
local notation "J" n => Fin (p n) ⊕ Fin (q n)

/-- The two penalties and the level can vary together, provided the level stays
strictly above the noise edge. -/
theorem isOpen_schur_exterior {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    IsOpen {a : (ℝ × ℝ) × ℝ | 0 < a.1.1 ∧ 0 < a.1.2 ∧ (candidateEdgeValues g k a.1).1 < a.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨z,t⟩ ⟨hx,hy,ht⟩
  have cx : ContinuousAt (fun a : Point ↦ a.1.1) (z,t) := by fun_prop
  have cy : ContinuousAt (fun a : Point ↦ a.1.2) (z,t) := by fun_prop
  have ce : ContinuousAt (fun a : Point ↦ (candidateEdgeValues g k a.1).1) (z,t) :=
    ((candidateEdgeValues_analyticOnNhd hg hk z ⟨hx,hy⟩).continuousAt.fst).comp_of_eq
      (f := (Prod.fst : Point → ℝ × ℝ)) (x := (z,t)) continuousAt_fst rfl
  exact (cx.tendsto.eventually_const_lt hx).and
    ((cy.tendsto.eventually_const_lt hy).and (ce.eventually_lt continuousAt_snd ht))

theorem outlierSignalSchur_isHermitian (g k x y ρ t : ℝ) :
    (outlierSignalSchur g k x y ρ t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Pointwise exterior Schur limits in common coordinates imply uniform convergence
in operator norm on compact subsets of the exterior. On the same event all bulk
blocks are positive definite, under both choices of centering. -/
theorem compact_empirical_schur_of_pointwise
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Z : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ)
    (U : ∀ n, Matrix (J n) (J n) ℝ) (e : ∀ n, Fin 2 ⊕ κ n ≃ J n)
    {g k ρ : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hpoint : ∀ (a : (ℝ × ℝ) × ℝ), 0 < a.1.1 → 0 < a.1.2 →
      (candidateEdgeValues g k a.1).1 < a.2 → ∀ c,
      HasExteriorSchurLimit P (Z c) U e a.1.1 a.1.2 a.2
        (outlierSignalSchur g k a.1.1 a.1.2 ρ a.2))
    {L : Set ((ℝ × ℝ) × ℝ)} (hL : IsCompact L)
    (hpos : ∀ a ∈ L, 0 < a.1.1 ∧ 0 < a.1.2 ∧ (candidateEdgeValues g k a.1).1 < a.2)
    {ε : ℝ} (hε : 0 < ε) :
    let H := fun c n (ω : Ω n) (a : (ℝ × ℝ) × ℝ) ↦
      empiricalShiftedBlocks (Z c n ω) a.1.1 a.1.2 a.2 (U n) (e n)
    let M := fun a : (ℝ × ℝ) × ℝ ↦ outlierSignalSchur g k a.1.1 a.1.2 ρ a.2
    Tendsto (fun n ↦ P n {ω | ∃ c a, a ∈ L ∧ (¬(H c n ω a).toBlocks₂₂.PosDef ∨
      ε ≤ ‖signalSchurComplement (H c n ω a) - M a‖)}) atTop (𝓝 0) := by
  classical
  intro H M
  let V := {a : Point | 0 < a.1.1 ∧ 0 < a.1.2 ∧ (candidateEdgeValues g k a.1).1 < a.2}
  have hV : IsOpen V := isOpen_schur_exterior hg hk
  have cont : ContinuousOn M V := fun a ha ↦
    (outlierSignalSchur_joint_continuousAt (ρ := ρ) hg hk ha.1 ha.2.1 ha.2.2).continuousWithinAt
  let τ := ε/4
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨D,hD,cover⟩ := compact_order_brackets hL (show L ⊆ V from fun ⦃a⦄ ha ↦ hpos a ha) hV cont hτ
  let F := (Finset.univ : Finset Bool) ×ˢ D
  let E := fun c n (ω : Ω n) a ↦ signalSchurComplement (H c n ω a)
  let bad (j : Bool × Point) n := {ω : Ω n | ¬(H j.1 n ω j.2).toBlocks₂₂.PosDef ∨
    τ ≤ ‖E j.1 n ω j.2 - M j.2‖}
  have tail (j) (hj : j ∈ F) : Tendsto (fun n ↦ P n (bad j n)) atTop (𝓝 0) := by
    have ha := hD j.2 (Finset.mem_product.mp hj).2
    have h := hpoint j.2 ha.1 ha.2.1 ha.2.2 j.1
    have hbulk := (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mp h.bulk
    have herr := signalSchurNormLimit_of_entries P (fun n ω ↦ E j.1 n ω j.2) (M j.2) h.entries τ hτ
    simp only [abs_of_nonneg (norm_nonneg _)] at herr
    have hs := hbulk.add herr
    rw [zero_add] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ zero_le)
      (fun n ↦ by simp only [bad, Set.ofPred_or]; exact measure_union_le _ _)
  have hs : Tendsto (fun n ↦ ∑ j ∈ F, P n (bad j n)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum F tail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := ⋃ j ∈ F, bad j n) ?_).trans (measure_biUnion_finset_le F _)
  rintro ω ⟨c,z,hz,fail⟩
  obtain ⟨a,ha,b,hb,haz,hzb,hMa,hMb⟩ := cover z hz
  by_contra hn
  have good (y : Point) (hy : y ∈ D) :
      (H c n ω y).toBlocks₂₂.PosDef ∧ ‖E c n ω y - M y‖ < τ := by
    have hg' : ω ∉ bad (c,y) n := fun hh ↦ hn (mem_iUnion₂.mpr
      ⟨(c,y),Finset.mem_product.mpr ⟨Finset.mem_univ _,hy⟩,hh⟩)
    exact ⟨of_not_not (fun h ↦ hg' (Or.inl h)),lt_of_not_ge (fun h ↦ hg' (Or.inr h))⟩
  have monotone (x y : Point) (hx : x ∈ V) (hxy : x ≤ y)
      (hbulk : (H c n ω x).toBlocks₂₂.PosDef) :
      (H c n ω y).toBlocks₂₂.PosDef ∧ E c n ω x ≤ E c n ω y :=
    empiricalSchur_mono (Z c n ω) (U n) (e n) hx.1 hx.2.1
      ((candidateEdgeValues_spec hg hk hx.1 hx.2.1).1.1.trans hx.2.2).le hxy.1 hxy.2 hbulk
  obtain ⟨hbulk,haz'⟩ := monotone a z (hD a ha) haz (good a ha).1
  have hzb' := (monotone z b (hpos z hz) hzb hbulk).2
  have endpoint (y : Point) (hy : y ∈ D) (hM : dist (M y) (M z) < τ) :
      ‖E c n ω y - M z‖ ≤ 2*τ := by
    rw [← dist_eq_norm]
    exact (dist_triangle _ (M y) _).trans (by
      rw [dist_eq_norm (E c n ω y) (M y)]
      linarith only [(good y hy).2,hM])
  have herm (y : Point) : (E c n ω y).IsHermitian :=
    empiricalSignalSchur_isHermitian (Z c n ω) (U n) (e n) y.1.1 y.1.2 y.2
  have bound := two_norm_sub_le_of_bracket (herm a) (herm z) (herm b)
    (outlierSignalSchur_isHermitian g k z.1.1 z.1.2 ρ z.2) haz' hzb' (endpoint a ha hMa) (endpoint b hb hMb)
  rcases fail with h | h
  · exact h hbulk
  · have hlt : 2*τ < ε := by dsimp only [τ]; linarith
    exact (bound.trans_lt hlt).not_ge h

end Papers.arxiv_2612_50207.SphericalDesign
