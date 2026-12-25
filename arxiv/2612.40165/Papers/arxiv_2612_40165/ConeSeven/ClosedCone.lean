/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The closed convex cone of a collection of triples

The closure is taken in the usual topology on the finite product of three
copies of the reals. Membership of an axis is a limiting statement. It does
not require a single polytope to realize a nonzero point on that axis.
-/

noncomputable section

namespace Cubical.ConeSeven

/-- Coordinates 0, 1, 2 represent the long cubical entries 1, 2, 3. -/
abbrev Triple := Fin 3 → ℝ

/-- The nonnegative orthant of `ℝ³`. -/
def orthant : PointedCone ℝ Triple := PointedCone.positive ℝ Triple

/-- Topological closure of the finite nonnegative linear combinations. -/
def closedHull (S : Set Triple) : PointedCone ℝ Triple :=
  PointedCone.closure (PointedCone.hull ℝ S)

@[simp] theorem mem_orthant {x : Triple} : x ∈ orthant ↔ ∀ i, 0 ≤ x i := Iff.rfl

theorem closed_closedHull (S : Set Triple) : IsClosed (closedHull S : Set Triple) :=
  isClosed_closure

theorem convex_closedHull (S : Set Triple) : Convex ℝ (closedHull S : Set Triple) :=
  PointedCone.convex _

theorem subset_closedHull (S : Set Triple) : S ⊆ closedHull S :=
  fun _ hx => subset_closure (PointedCone.subset_hull hx)

/-- Universal property, including the zero element of the cone. -/
theorem closedHull_le {S : Set Triple} {K : PointedCone ℝ Triple}
    (hK : IsClosed (K : Set Triple)) : closedHull S ≤ K ↔ S ⊆ K := by
  constructor
  · intro h x hx
    exact h (subset_closedHull S hx)
  · intro h
    have hh : PointedCone.hull ℝ S ≤ K := Submodule.span_le.mpr h
    exact closure_minimal hh hK

/-- The easy inclusion reduces to the individual coordinate inequalities. -/
theorem closedHull_le_orthant_iff (S : Set Triple) :
    closedHull S ≤ orthant ↔ ∀ x ∈ S, ∀ i, 0 ≤ x i := by
  have hc : IsClosed (orthant : Set Triple) := isClosed_Ici
  exact (closedHull_le hc).trans (by simp [Set.subset_def])

/-- The unit vector on coordinate `i`. -/
def axis (i : Fin 3) : Triple := Pi.single i 1

@[simp] theorem axis_apply (i j : Fin 3) : axis i j = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [axis, h]

/-- Every orthant point is a nonnegative linear combination of the axes. -/
theorem orthant_le_iff_axes {K : PointedCone ℝ Triple} :
    orthant ≤ K ↔ ∀ i, axis i ∈ K := by
  constructor
  · intro h i
    exact h (mem_orthant.mpr fun j => by simp [axis_apply]; split <;> norm_num)
  · intro h x hx
    have hex : ∑ i, x i • axis i = x := by
      ext j
      simp [Finset.sum_apply, axis_apply]
    rw [← hex]
    exact K.sum_mem (fun i _ => PointedCone.smul_mem K (mem_orthant.mp hx i) (h i))

/-- The ray criterion used by the Adin–Kalmanovich–Nevo construction. -/
theorem axis_mem_of_dominating_coordinate {S : Set Triple} {i : Fin 3}
    (h : ∀ ε : ℝ, 0 < ε → ∃ x ∈ S, 0 < x i ∧ ∀ j, j ≠ i → |x j| < ε * x i) :
    axis i ∈ closedHull S := by
  change axis i ∈ closure (PointedCone.hull ℝ S : Set Triple)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨x, hx, hi, hsmall⟩ := h ε hε
  refine ⟨(x i)⁻¹ • x, PointedCone.smul_mem _ (inv_nonneg.mpr hi.le)
    (PointedCone.subset_hull hx), (dist_pi_lt_iff hε).mpr ?_⟩
  intro j
  rw [Pi.smul_apply, smul_eq_mul, axis_apply]
  by_cases hji : j = i
  · subst j
    simpa [hi.ne'] using hε
  rw [ite_eq_right hji, Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_inv, abs_of_pos hi,
    inv_mul_eq_div]
  exact (div_lt_iff₀ hi).mpr (hsmall j hji)

/-- A positive point on an axis supplies the axis without taking a limit. -/
theorem axis_mem_of_multiple {S : Set Triple} {i : Fin 3} {a : ℝ}
    (ha : 0 < a) (h : a • axis i ∈ S) : axis i ∈ closedHull S :=
  (PointedCone.smul_mem_iff _ ha).mp (subset_closedHull S h)

end Cubical.ConeSeven

end
end Papers.arxiv_2612_40165
