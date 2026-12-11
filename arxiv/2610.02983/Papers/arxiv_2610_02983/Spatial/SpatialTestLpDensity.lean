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

public import Papers.arxiv_2610_02983.Spatial.SpatialTestOperations

/-! The original compactly supported smooth tests are dense in the physical L² space. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

theorem spatialTest_toLp_denseRange {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) :
    DenseRange (fun φ : SpatialTest S => φ.toLp (volume.restrict S)) := by
  let P := Submodule.span ℝ (Set.range (fun φ : SpatialTest S => φ.sobolevJet))
  let D := P.map WeakSobolevJet.value
  have hd : Dense (D : Set (Lp ℝ 2 (volume.restrict S))) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    apply spatial_eq_zero_of_tests hS (ae_restrict_mem hS.measurableSet)
    intro φ
    exact (D.mem_orthogonal' u).mp hu _
      ⟨φ.sobolevJet,Submodule.subset_span (Set.mem_range_self φ),φ.sobolevJet_value⟩
  have he : (D : Set (Lp ℝ 2 (volume.restrict S)))=
      Set.range (fun φ : SpatialTest S => φ.toLp (volume.restrict S)) := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨φ,rfl⟩ := exists_test_of_mem_test_span hS hv
      exact ⟨φ,φ.sobolevJet_value.symm⟩
    · rintro ⟨φ,rfl⟩
      exact ⟨φ.sobolevJet,Submodule.subset_span (Set.mem_range_self φ),φ.sobolevJet_value⟩
  rwa [he] at hd

end Papers.arxiv_2610_02983
