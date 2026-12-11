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

public import Papers.arxiv_2610_02983.Control.P1TestInterpolation
public import Papers.arxiv_2610_02983.Spatial.SpatialTestOperations

/-! Original smooth tests are dense in the actual Dirichlet energy norm. -/
public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology BigOperators NNReal
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem exists_dirichlet_test_sequence {S : Set (SpatialCoordinates d)} (hS : IsOpen S)
    (w : DirichletEnergyState S) :
    ∃ ψ : ℕ → SpatialTest S, Tendsto (fun n => (ψ n).dirichletState) atTop (𝓝 w) := by
  have hm : SobolevHilbert.toJet w.val ∈ dirichletJetSpace S :=
    (mem_dirichletJetSpace_iff S hS _).mpr w.property
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hm
  choose ψ hψ using fun n => exists_test_of_mem_test_span hS (hu n)
  refine ⟨ψ,?_⟩
  apply tendsto_subtype_rng.mpr
  have hh := SobolevHilbert.ofJet.continuous.tendsto _ |>.comp ht
  have he : SobolevHilbert.ofJet (SobolevHilbert.toJet w.val)=w.val :=
    SobolevHilbert.jetEquiv.symm_apply_apply w.val
  rw [he] at hh
  simpa only [Function.comp_def,← hψ,SpatialTest.dirichletState] using hh

end Papers.arxiv_2610_02983
