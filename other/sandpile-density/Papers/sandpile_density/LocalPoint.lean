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

public import Papers.sandpile_density.LocalOutside

/-!
# From rational cubes to a lower bound on an open set

A point of the open set outside the closed ball has a neighbourhood
containing a rational cube disjoint from the ball. A positive lower bound
on every such cube excludes that possibility. The sphere contributes no
Lebesgue mass.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

variable {d : ℕ}

/-- The box with this rational lower corner and rational side length. -/
def rationalCube (a : Fin d → ℚ) (l : ℚ) : Set (Space d) :=
  axisBox (fun i => (a i : ℝ)) (fun i => ((a i + l : ℚ) : ℝ))

theorem ball_local_lower (hd : 2 ≤ d) {ρ R L : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hL : L ≤ ρ) {O : Set (Space d)} (hO : IsOpen O)
    (hbox : ∀ (a : Fin d → ℚ) (l : ℚ), 0 < l → (0 : Space d) ∉ rationalCube a l →
      rationalCube a l ⊆ O →
      L ≤ ρ * volume.real (rationalCube a l ∩ Metric.ball 0 R) / volume.real (rationalCube a l)) :
    ∀ᵐ x ∂volume.restrict O, L ≤ (Metric.ball (0 : Space d) R).indicator (fun _ => ρ) x := by
  rcases le_or_gt L 0 with hneg | hpos
  · exact Eventually.of_forall fun x => hneg.trans (Set.indicator_nonneg (fun _ _ => hρ.le) x)
  have hsub : O ⊆ Metric.closedBall (0 : Space d) R := by
    intro x hx
    by_contra hn
    obtain ⟨a, l, hl, hcube⟩ := exists_rational_cube hd
      (hO.inter (Metric.isClosed_closedBall (x := (0 : Space d)) (ε := R)).isOpen_compl)
      ⟨x, hx, hn⟩
    have hzero : (0 : Space d) ∉ rationalCube a l := fun hz =>
      (hcube hz).2 (Metric.mem_closedBall_self hR.le)
    have hdis : rationalCube a l ∩ Metric.ball (0 : Space d) R = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun y hy =>
        (hcube hy.1).2 (Metric.ball_subset_closedBall hy.2)
    have h := hbox a l hl hzero (fun _ hy => (hcube hy).1)
    rw [hdis] at h
    simp only [measureReal_empty, mul_zero, zero_div] at h
    exact hpos.not_ge h
  have : NeZero d := ⟨by omega⟩
  have hnull : ∀ᵐ x ∂(volume : Measure (Space d)), x ∉ Metric.sphere (0 : Space d) R := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      Measure.addHaar_sphere (volume : Measure (Space d)) (0 : Space d) R
  rw [ae_restrict_iff' hO.measurableSet]
  filter_upwards [hnull] with x hx hxO
  have hin : x ∈ Metric.ball (0 : Space d) R :=
    Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp (hsub hxO))
      (fun he => hx (Metric.mem_sphere.mpr he)))
  rw [Set.indicator_of_mem hin]
  exact hL

end SandpileIntegration

end

end Papers.sandpile_density
