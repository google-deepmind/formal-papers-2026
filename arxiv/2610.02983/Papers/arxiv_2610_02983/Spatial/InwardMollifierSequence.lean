module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Geometry.ConvexCompactExhaustion
public import Papers.arxiv_2610_02983.Spatial.InteriorWeakPoincare
public import Papers.arxiv_2610_02983.Spatial.InwardSmoothDerivatives

/-! A single geometric choice of shrinking kernels remains inside the original
open convex domain at every inward image of its entire closure. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem exists_inward_mollifier_sequence (hS : IsOpen S) (hc : Convex ℝ S)
    (hb : Bornology.IsBounded S) {a : SpatialCoordinates d} (ha : a ∈ S) :
    ∃ φ : ℕ → ℕ, (∀ n, n ≤ φ n) ∧ Tendsto φ atTop atTop ∧
      ∀ n, ∀ x ∈ closure S, ∀ y ∈ tsupport (spatialMollifier d (φ n)).value,
        inwardRatio n • x+(1-inwardRatio n) • a-y ∈ S := by
  have hbuffer (n : ℕ) : ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ convexInnerCompact S a n,
      ∀ y ∈ tsupport (spatialMollifier d m).value, x-y ∈ S :=
    eventually_atTop.mp (compact_mollifier_eventually_inside hS
      (convexInnerCompact_compact hb a n) (convexInnerCompact_subset hS hc ha n))
  choose N hN using hbuffer
  let φ := fun n => max n (N n)
  have hle (n : ℕ) : n ≤ φ n := le_max_left _ _
  refine ⟨φ,hle,tendsto_atTop_mono hle tendsto_id,?_⟩
  intro n x hx y hy
  apply hN n (φ n) (le_max_right _ _) _ _ y hy
  refine ⟨x,hx,?_⟩
  change a+inwardRatio n • (x-a)=inwardRatio n • x+(1-inwardRatio n) • a
  module

end Papers.arxiv_2610_02983
