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

public import Papers.arxiv_2610_02983.Spatial.SpatialTestDerivative
public import Papers.arxiv_2610_02983.Spatial.SobolevJet
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

/-! A genuine compactly supported smooth cutoff inside an arbitrary open
Euclidean domain, equal to one on a prescribed compact subset. -/
public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S K : Set (SpatialCoordinates d)}

theorem exists_spatialTest_eq_one_on_compact (hS : IsOpen S) (hK : IsCompact K)
    (hKS : K ⊆ S) : ∃ η : SpatialTest S, ∀ x ∈ K, η.value x = 1 := by
  obtain ⟨δ,hδ,hd⟩ := hK.exists_cthickening_subset_open hS hKS
  obtain ⟨f,hf,_,hsupp,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_thickening : IsOpen (thickening δ K)) hK.isClosed (self_subset_thickening hδ K)
  have ht : tsupport f ⊆ cthickening δ K := by
    rw [tsupport,hsupp]
    exact closure_thickening_subset_cthickening δ K
  exact ⟨⟨f,hf,(hK.cthickening).of_isClosed_subset isClosed_closure ht,ht.trans hd⟩,
    fun x hx => (h1 x).mp hx⟩

end Papers.arxiv_2610_02983
