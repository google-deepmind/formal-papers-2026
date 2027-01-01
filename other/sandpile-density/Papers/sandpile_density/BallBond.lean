module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortClusterModel
public import Papers.sandpile_density.Foundations.PercolationLocal
public import Papers.sandpile_density.Foundations.PercolationRiemannSum

/-!
# Comparing bond coordinates and the infinite cluster

Both models index an edge by its lower endpoint and a positive coordinate
direction. A negative step at a site reads the edge indexed one unit below
that site.
-/

namespace Papers.sandpile_density

@[expose] public section

open MeasureTheory ProbabilityTheory SandpileBall
open scoped NNReal

namespace SandpileIntegration

variable {d : ℕ}

theorem ball_unitVec (i : Fin d) : unitVec i = Sandpile.ClusterExpansion.unitVec i := by
  funext j
  simp [unitVec, Pi.single_apply, Sandpile.ClusterExpansion.unitVec]

open Sandpile.ClusterExpansion (stepSite stepDelta stepBond) in
theorem ball_openAdj (ω : Config d) (x y : Site d) :
    OpenAdj ω x y ↔ Sandpile.ClusterExpansion.OpenAdj ω x y := by
  constructor
  · rintro ⟨i, ⟨h, ho⟩ | ⟨h, ho⟩⟩
    · exact ⟨(i, true), by simpa [stepSite, stepDelta, ball_unitVec] using h, ho⟩
    · subst x
      exact ⟨(i, false), by simp [stepSite, stepDelta, ball_unitVec],
        by simpa [stepBond, ball_unitVec] using ho⟩
  · rintro ⟨⟨i, b⟩, rfl, ho⟩
    refine ⟨i, ?_⟩
    cases b
    · right
      simp only [stepSite, stepDelta, Bool.false_eq_true, ite_false, ← sub_eq_add_neg,
        ball_unitVec, sub_add_cancel, true_and]
      exact ho
    · exact Or.inl ⟨by simp [stepSite, stepDelta, ball_unitVec], ho⟩

theorem ball_cluster (ω : Config d) (x : Site d) :
    cluster ω x =
      {y | Relation.ReflTransGen (Sandpile.ClusterExpansion.OpenAdj ω) x y} := by
  ext y
  change (openGraph ω).Reachable x y ↔ _
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have h : (openGraph ω).Adj = Sandpile.ClusterExpansion.OpenAdj ω :=
    funext fun a => funext fun b => propext (ball_openAdj ω a b)
  rw [h]
  rfl

theorem ball_inf_event (d : ℕ) :
    {ω : Config d | (0 : Site d) ∈ infiniteCluster ω} =
      Sandpile.ClusterExpansion.InfClusterEvent d := by
  ext ω
  change (cluster ω 0).Infinite ↔ (Sandpile.ClusterExpansion.OpenCluster ω).Infinite
  rw [ball_cluster]
  rfl

/-- Equality of the product laws, with no density or criticality assumption. -/
theorem ball_percolation (d : ℕ) (p : unitInterval) :
    percolation d p = Sandpile.ClusterExpansion.bernoulliPercolation d p := by
  have he : Sandpile.ClusterExpansion.bernBool p = bernoulliMeasure true false p := by
    rw [Sandpile.ClusterExpansion.bernBool,
      Sandpile.ClusterExpansion.clampUnit_eq_self p.property.1 p.property.2,
      bernoulliMeasure_def]
    change ENNReal.ofReal ((unitInterval.toNNReal p : ℝ≥0) : ℝ) • Measure.dirac true +
      ENNReal.ofReal ((unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0) : ℝ) •
        Measure.dirac false = _
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    rfl
  rw [Sandpile.ClusterExpansion.bernoulliPercolation, he]
  rfl

theorem ball_theta (d : ℕ) (p : unitInterval) :
    percolationProbability d p = Sandpile.ClusterExpansion.theta d p := by
  rw [percolationProbability, ball_inf_event, ball_percolation]
  rfl

end SandpileIntegration

end

end Papers.sandpile_density
