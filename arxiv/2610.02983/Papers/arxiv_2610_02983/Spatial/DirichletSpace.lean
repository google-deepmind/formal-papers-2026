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

public import Papers.arxiv_2610_02983.Spatial.SpatialTestSobolev
public import Papers.arxiv_2610_02983.Spatial.SobolevTopology
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! H¹₀ is defined by the closure of genuine compactly supported smooth
functions in the weak H¹ graph norm. Its scalar realization is dense in L²
and closed in H¹; no pointwise boundary characterization is assumed. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} (S : Set (SpatialCoordinates d))

/-- The closed span of spatial test jets in the first-order weak Sobolev space. -/
@[expose] def dirichletJetSpace : Submodule ℝ (WeakSobolevJet d 1 (volume.restrict S) S) :=
  (Submodule.span ℝ (Set.range (fun φ : SpatialTest S => φ.sobolevJet))).topologicalClosure

/-- The image of the Dirichlet jet space under the map taking the scalar value of a jet. -/
@[expose] def dirichletSubspace : Submodule ℝ (Lp ℝ 2 (volume.restrict S)) :=
  (dirichletJetSpace S).map WeakSobolevJet.value

theorem dirichletSubspace_sobolev : dirichletSubspace S ≤
    sobolevSubspace d 1 (volume.restrict S) S := by
  rintro _ ⟨u,_,rfl⟩
  exact ⟨u,rfl⟩

theorem test_mem_dirichletJetSpace (φ : SpatialTest S) : φ.sobolevJet ∈ dirichletJetSpace S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self φ))

theorem test_mem_dirichletSubspace (φ : SpatialTest S)
    : φ.toLp (volume.restrict S) ∈ dirichletSubspace S :=
  ⟨φ.sobolevJet,test_mem_dirichletJetSpace S φ,φ.sobolevJet_value⟩

theorem mem_dirichletJetSpace_iff (hS : IsOpen S) (u : WeakSobolevJet d 1 (volume.restrict S) S) :
    u ∈ dirichletJetSpace S ↔ WeakSobolevJet.value u ∈ dirichletSubspace S := by
  constructor
  · intro hu
    exact ⟨u,hu,rfl⟩
  · rintro ⟨v,hv,hvu⟩
    have he := WeakSobolevJet.value_injective hS (ae_restrict_mem hS.measurableSet) hvu
    rwa [he] at hv

theorem dirichletSubspace_closed (hS : IsOpen S) :
    IsClosed {u : WeakSobolevJet d 1 (volume.restrict S) S | WeakSobolevJet.value u ∈
        dirichletSubspace S} := by
  have he : {u : WeakSobolevJet d 1 (volume.restrict S) S | WeakSobolevJet.value u ∈
      dirichletSubspace S} =
      (dirichletJetSpace S : Set (WeakSobolevJet d 1 (volume.restrict S) S)) := by
    ext u
    exact (mem_dirichletJetSpace_iff S hS u).symm
  rw [he]
  exact Submodule.isClosed_topologicalClosure _

theorem dirichletSubspace_dense (hS : IsOpen S) :
    Dense (dirichletSubspace S : Set (Lp ℝ 2 (volume.restrict S))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  apply spatial_eq_zero_of_tests hS (ae_restrict_mem hS.measurableSet)
  intro φ
  exact ((dirichletSubspace S).mem_orthogonal' u).mp hu _ (test_mem_dirichletSubspace S φ)

end Papers.arxiv_2610_02983
