/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! # Identifying the deterministic centers of random trace entries -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set MeasureTheory Matrix WithLp
open scoped Topology Matrix.Norms.L2Operator

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- If a scalar observable concentrates about a deterministic sequence and converges
in probability to a constant, the deterministic sequence converges to that constant.
The same conclusion holds when the probability bounds are outer probabilities. -/
theorem deterministicCenter_tendsto_of_real_tails (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, Ω n → ℝ) (a : ℕ → ℝ) (b : ℝ)
    (hX : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω-b|}) atTop (𝓝 0))
    (hC : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω-a n|}) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let badB (n : ℕ) := {ω : Ω n | ε/2 ≤ |X n ω-b|}
  let badA (n : ℕ) := {ω : Ω n | ε/2 ≤ |X n ω-a n|}
  have small : Tendsto (fun n ↦ (P n).real (badB n) + (P n).real (badA n)) atTop (𝓝 0) := by
    simpa only [add_zero] using (hX (ε/2) (half_pos hε)).add (hC (ε/2) (half_pos hε))
  filter_upwards [small.eventually_lt_const zero_lt_one] with n hn
  have hprob := (measureReal_union_le (μ := P n) (badB n) (badA n)).trans_lt hn
  have outside : ∃ ω, ω ∉ badB n ∪ badA n := by
    by_contra! h
    have all : badB n ∪ badA n = univ := eq_univ_of_forall h
    simp [all] at hprob
  obtain ⟨ω,hω⟩ := outside
  have h₁ : |X n ω-b| < ε/2 := lt_of_not_ge fun h ↦ hω (Or.inl h)
  have h₂ : |X n ω-a n| < ε/2 := lt_of_not_ge fun h ↦ hω (Or.inr h)
  rw [Real.dist_eq]
  have htri := abs_sub_le (a n) (X n ω) b
  rw [abs_sub_comm (a n) (X n ω)] at htri
  linarith only [htri,h₁,h₂]

variable {d C : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℝ

/-- A joint operator-norm probability bound gives the scalar entry probability
bound for each member of the family, including each centering convention. -/
theorem matrixEntry_real_tail_of_opNorm (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (F : C → ∀ n, Ω n → Mat) (B : Mat)
    (hF : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ ‖F c n ω-B‖}) atTop (𝓝 0))
    (c : C) (i j : d) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |F c n ω i j-B i j|}) atTop (𝓝 0) := by
  have entry (A : Mat) : |A i j| ≤ ‖A‖ := by
    let e := EuclideanSpace.single j (1:ℝ)
    let z := toLp 2 (A *ᵥ ofLp e)
    have h₁ : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
    have h₂ : ‖z‖ ≤ ‖A‖*‖e‖ := A.l2_opNorm_mulVec e
    simpa [e, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂
  intro ε hε
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hF ε hε)
  rw [ENNReal.toReal_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ measureReal_nonneg)
  intro n
  apply measureReal_mono (μ := P n)
  intro ω hω
  exact ⟨c,hω.trans (entry (F c n ω-B))⟩

/-- When the observed entry concentrates about its expectation, a joint matrix
limit identifies the expectation without any moment convergence assumption. -/
theorem expectedMatrixEntry_tendsto_of_tails (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (F : C → ∀ n, Ω n → Mat) (B : Mat)
    (hF : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ ‖F c n ω-B‖}) atTop (𝓝 0))
    (c : C) (i j : d)
    (hC : ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ |F c n ω i j - ∫ w, F c n w i j ∂P n|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ w, F c n w i j ∂P n) atTop (𝓝 (B i j)) :=
  deterministicCenter_tendsto_of_real_tails P (fun n ω ↦ F c n ω i j) _ _
    (matrixEntry_real_tail_of_opNorm P F B hF c i j) hC

end Papers.arxiv_2612_50207
