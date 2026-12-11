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

public import Papers.arxiv_2610_02983.Spatial.SmoothDirichletGraph
public import Papers.arxiv_2610_02983.Spatial.BoxDirichletRegularity
public import Papers.arxiv_2610_02983.Continuous.RegularTimeCore

/-! Actual smooth zero-boundary states are dense in the full box Dirichlet operator graph. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

private theorem box_graph_h2_jet (hd : 0 < d) (a b : Fin d → ℝ) (hpos : ∀ i, a i < b i) :
    let S := openCoordinateBox a b
    let B := (boundedDirichletOriginalForm (openCoordinateBox_isOpen a b) hd
      (openCoordinateBox_isBounded a b)).model
    ∀ z : B.operatorGraph, ∃ u : WeakSobolevJet d 2 (volume.restrict S) S,
      WeakSobolevJet.value u = B.graphH z ∧
      WeakSobolevJet.truncate (by decide : 1 ≤ 2) u ∈ dirichletJetSpace S ∧
      negativeLaplacian u = B.graphA z := by
  intro S B z
  have hS : IsOpen S := openCoordinateBox_isOpen a b
  have hb : Bornology.IsBounded S := openCoordinateBox_isBounded a b
  have hDomainWitness := box_dirichlet_domain_le_h2 hd a b hpos (B.graphDomain z).property
  let u := hDomainWitness.choose
  have hDomainWitnessSpec := hDomainWitness.choose_spec
  have hu := hDomainWitnessSpec
  have humem : WeakSobolevJet.value u ∈ dirichletSubspace S := by
    rw [hu]
    exact (boundedDirichletOriginalForm hS hd hb).domain_le (B.graphDomain z).property
  have hu0 : WeakSobolevJet.truncate (by decide : 1 ≤ 2) u ∈ dirichletJetSpace S :=
    (mem_dirichletJetSpace_iff S hS _).mpr humem
  have he : dirichletH2DomainElement hS hd hb u humem=B.graphDomain z :=
    Subtype.ext hu
  have hAu : negativeLaplacian u=B.graphA z := by
    have h := dirichletH2DomainElement_operator hS hd hb u humem
    rw [he,B.graphDomain_operator] at h
    exact h.symm
  exact ⟨u,hu,hu0,hAu⟩

theorem exists_box_smooth_operator_graph_approximation (hd : 0 < d) (a b : Fin d → ℝ)
    (hpos : ∀ i, a i < b i) :
    let B := (boundedDirichletOriginalForm (openCoordinateBox_isOpen a b) hd
      (openCoordinateBox_isBounded a b)).model
    ∀ z : B.operatorGraph,
      ∃ U : ℕ → SpatialTest (univ : Set (SpatialCoordinates d)),
        ∃ Z : ℕ → B.operatorGraph,
          (∀ n, ∀ x ∈ frontier (openCoordinateBox a b), (U n).value x=0) ∧
          (∀ n, B.graphH (Z n)=(U n).toLp (volume.restrict (openCoordinateBox a b))) ∧
          (∀ n, B.graphA (Z n)= -(U n).laplacianOnLp (openCoordinateBox a b)) ∧
          Tendsto Z atTop (𝓝 z) := by
  intro B z
  let S := openCoordinateBox a b
  have hS : IsOpen S := openCoordinateBox_isOpen a b
  have hb : Bornology.IsBounded S := openCoordinateBox_isBounded a b
  have jet := box_graph_h2_jet hd a b hpos z
  let u := jet.choose
  have hu : WeakSobolevJet.value u = B.graphH z := jet.choose_spec.1
  have hu0 := jet.choose_spec.2.1
  have hAu : negativeLaplacian u = B.graphA z := jet.choose_spec.2.2
  have hApproximation := exists_box_dirichlet_compact_h2_approximation a b hpos u hu0
  let U := hApproximation.choose
  have hApproximationSpec := hApproximation.choose_spec
  have hbdy := hApproximationSpec.1
  have h0 := hApproximationSpec.2.1
  have h2 := hApproximationSpec.2.2.2
  have domain (n : ℕ) := (U n).exists_dirichlet_domain_of_boundary hS hd hb
    (openCoordinateBox_convex a b) (openCoordinateBox_nonempty a b hpos) (hbdy n)
  let zn := fun n => (domain n).choose
  have hzn (n : ℕ) : (zn n : Lp ℝ 2 (volume.restrict S)) = (U n).toLp (volume.restrict S) :=
    (domain n).choose_spec.1
  have hAn (n : ℕ) : B.operator (zn n) = -(U n).laplacianOnLp S := (domain n).choose_spec.2
  let Z := fun n => B.graphOfDomain (zn n)
  refine ⟨U,Z,hbdy,hzn,hAn,?_⟩
  have ht0 : Tendsto (fun n => (U n).toLp (volume.restrict S)) atTop (𝓝 (B.graphH z)) := by
    have ht := lp_tendsto_of_representative_L2_error (fun n => (U n).toLp (volume.restrict S))
      (WeakSobolevJet.value u) (fun n => (U n).value)
        (fun n => (U n).toLp_ae (volume.restrict S)) h0
    rw [← hu]
    exact ht
  have htA : Tendsto (fun n => -(U n).laplacianOnLp S) atTop (𝓝 (B.graphA z)) := by
    rw [← hAu]
    exact SpatialTest.laplacianOnLp_tendsto U u h2
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n => ((zn n : Lp ℝ 2 (volume.restrict S)), B.operator (zn n))) atTop
    (𝓝 (B.graphH z, B.graphA z))
  simpa only [hzn,hAn] using ht0.prodMk_nhds htA

end Papers.arxiv_2610_02983
