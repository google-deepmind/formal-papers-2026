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
public import Papers.arxiv_2610_02983.Spatial.WeakConvexHessian
public import Papers.arxiv_2610_02983.Spatial.ClassicalHarmonicTimeCore
public import Papers.arxiv_2610_02983.Continuous.RegularTimeCore
/-! The actual smooth inner-domain Dirichlet operator and periodic graph density. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

private theorem graph_states_of_smooth_approximation (hS : IsOpen S) (hd : 0 < d)
    (hb : Bornology.IsBounded S) (z : (boundedDirichletOriginalForm hS hd hb).model.operatorGraph)
    (U : ℕ → SpatialTest (univ : Set (SpatialCoordinates d)))
    (hUD : ∀ n, WeakSobolevJet.truncate (by decide : 1 ≤ 2) ((U n).allOrderJetOn S 2) ∈
      dirichletJetSpace S)
    (ht0 : Tendsto (fun n => (U n).toLp (volume.restrict S)) atTop
      (𝓝 ((boundedDirichletOriginalForm hS hd hb).model.graphH z)))
    (htA : Tendsto (fun n => -(U n).laplacianOnLp S) atTop
      (𝓝 ((boundedDirichletOriginalForm hS hd hb).model.graphA z))) :
    let B := (boundedDirichletOriginalForm hS hd hb).model
    ∃ Z : ℕ → B.operatorGraph,
      (∀ n, B.graphH (Z n)=(U n).toLp (volume.restrict S)) ∧
      (∀ n, B.graphA (Z n)= -(U n).laplacianOnLp S) ∧ Tendsto Z atTop (𝓝 z) := by
  let B := (boundedDirichletOriginalForm hS hd hb).model
  have hmem (n : ℕ) : WeakSobolevJet.value ((U n).allOrderJetOn S 2)∈dirichletSubspace S :=
    (mem_dirichletJetSpace_iff S hS _).mp (hUD n)
  let zn (n : ℕ) := dirichletH2DomainElement hS hd hb ((U n).allOrderJetOn S 2) (hmem n)
  let Z (n : ℕ) := B.graphOfDomain (zn n)
  have hzn (n : ℕ) : (zn n : Lp ℝ 2 (volume.restrict S))=(U n).toLp (volume.restrict S) :=
    (U n).allOrderJetOn_value S 2
  have hAn (n : ℕ) : B.operator (zn n)= -(U n).laplacianOnLp S :=
    (dirichletH2DomainElement_operator hS hd hb _ _).trans ((U n).allOrderJetOn_negativeLaplacian S)
  refine ⟨Z,hzn,hAn,?_⟩
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n => ((zn n : Lp ℝ 2 (volume.restrict S)), B.operator (zn n))) atTop
    (𝓝 (B.graphH z, B.graphA z))
  simpa only [hzn,hAn] using ht0.prodMk_nhds htA

theorem exists_smooth_operator_graph_approximation_of_H2 (hS : IsOpen S) (hd : 0 < d)
    (hb : Bornology.IsBounded S)
    (z : (boundedDirichletOriginalForm hS hd hb).model.operatorGraph)
    (u : WeakSobolevJet d 2 (volume.restrict S) S)
    (hv : WeakSobolevJet.value u = (boundedDirichletOriginalForm hS hd hb).model.graphH z)
    (hA : negativeLaplacian u = (boundedDirichletOriginalForm hS hd hb).model.graphA z)
    (hu : HasSmoothDirichletH2Approximation u) :
    let B := (boundedDirichletOriginalForm hS hd hb).model
    ∃ U : ℕ → SpatialTest (univ : Set (SpatialCoordinates d)), ∃ Z : ℕ → B.operatorGraph,
      (∀ n, ∀ x ∈ frontier S, (U n).value x=0) ∧
      (∀ n, B.graphH (Z n)=(U n).toLp (volume.restrict S)) ∧
      (∀ n, B.graphA (Z n)= -(U n).laplacianOnLp S) ∧ Tendsto Z atTop (𝓝 z) := by
  let B := (boundedDirichletOriginalForm hS hd hb).model
  let U := Exists.choose hu
  have hUb := (Exists.choose_spec hu).1
  have hUD := (Exists.choose_spec hu).2.1
  have ht := (Exists.choose_spec hu).2.2
  have ht0 : Tendsto (fun n => (U n).toLp (volume.restrict S)) atTop (𝓝 (B.graphH z)) := by
    have hh := (WeakSobolevJet.valueCLM.continuous.tendsto u).comp ht
    simpa only [Function.comp_def,WeakSobolevJet.valueCLM_apply,SpatialTest.allOrderJetOn_value,hv]
        using hh
  have htA : Tendsto (fun n => -(U n).laplacianOnLp S) atTop (𝓝 (B.graphA z)) := by
    have hh := ((negativeLaplacian (d := d) (S := S)).continuous.tendsto u).comp ht
    simpa only [Function.comp_def,SpatialTest.allOrderJetOn_negativeLaplacian,hA] using hh
  have lifted := graph_states_of_smooth_approximation hS hd hb z U hUD ht0 htA
  exact ⟨U,lifted.choose,hUb,lifted.choose_spec⟩

theorem exists_halfspaceSmoothInner_operator_graph_approximation {ι : Type*} [Fintype ι]
    (hd : 0 < d) (ℓ : ι → SpatialCoordinates d →L[ℝ] ℝ) (b : ι → ℝ) (n : ℕ)
    (hbounded : Bornology.IsBounded {x | ∀ i, b i<ℓ i x})
    {c : SpatialCoordinates d} (hc : c ∈ halfspaceSmoothInner ℓ b n) :
    let S := halfspaceSmoothInner ℓ b n
    let hS := halfspaceSmoothInner_open ℓ b n
    let hb := (halfspaceSmoothInner_compact ℓ b hbounded n).isBounded.subset subset_closure
    let B := (boundedDirichletOriginalForm hS hd hb).model
    ∀ z : B.operatorGraph,
      ∃ U : ℕ → SpatialTest (univ : Set (SpatialCoordinates d)), ∃ Z : ℕ → B.operatorGraph,
        (∀ k, ∀ x ∈ frontier S, (U k).value x=0) ∧
        (∀ k, B.graphH (Z k)=(U k).toLp (volume.restrict S)) ∧
        (∀ k, B.graphA (Z k)= -(U k).laplacianOnLp S) ∧ Tendsto Z atTop (𝓝 z) := by
  intro S hS hb B z
  have graph := (dirichlet_operator_graph_iff hS hd hb (B.graphH z) (B.graphA z)).mp
    ⟨B.graphDomain z,rfl,B.graphDomain_operator z⟩
  let u := graph.choose
  have huz := graph.choose_spec.1
  have hu := graph.choose_spec.2.1
  have regularity := halfspaceSmoothInner_dirichlet_H2 ℓ b n hbounded hc u hu
    (B.graphA z) graph.choose_spec.2.2
  let v := regularity.choose
  have hv : WeakSobolevJet.truncate (by decide : 1 ≤ 2) v = u := regularity.choose_spec.1
  have hvf := regularity.choose_spec.2
  have hvD : WeakSobolevJet.truncate (by decide : 1≤2) v∈dirichletJetSpace S := by rwa [hv]
  apply exists_smooth_operator_graph_approximation_of_H2 hS hd hb z v
    ((congrArg WeakSobolevJet.value hv).trans huz) hvf
  exact halfspaceSmoothInner_strong_h2_approximation hd ℓ b n hbounded hc ⟨v,hvD⟩

theorem halfspaceSmoothInner_classicalTimeCore_dense {ι : Type*} [Fintype ι]
    (hd : 0 < d) (ℓ : ι → SpatialCoordinates d →L[ℝ] ℝ) (b : ι → ℝ) (n : ℕ)
    (hbounded : Bornology.IsBounded {x | ∀ i, b i<ℓ i x})
    {c : SpatialCoordinates d} (hc : c ∈ halfspaceSmoothInner ℓ b n) (g : TimeGrid) :
    let hS := halfspaceSmoothInner_open ℓ b n
    let hb := (halfspaceSmoothInner_compact ℓ b hbounded n).isBounded.subset subset_closure
    Dense (classicalDirichletTimeCore hS hd hb g : Set
      ((boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g)) := by
  intro hS hb
  let B := (boundedDirichletOriginalForm hS hd hb).model
  let K := classicalDirichletTimeCore hS hd hb g
  apply B.dense_of_harmonic_approximation g K
  intro j x y
  have approx (z : B.operatorGraph) :=
    exists_halfspaceSmoothInner_operator_graph_approximation hd ℓ b n hbounded hc z
  let U (z : B.operatorGraph) := (approx z).choose
  let Z (z : B.operatorGraph) := (approx z).choose_spec.choose
  have spec (z : B.operatorGraph) := (approx z).choose_spec.choose_spec
  refine ⟨Z x,Z y,(spec x).2.2.2,(spec y).2.2.2,?_⟩
  intro k
  exact harmonicGraph_mem_classicalDirichletTimeCore hS hd hb g j (Z x k) (Z y k) (U x k) (U y k)
    ((spec x).2.1 k) ((spec y).2.1 k) ((spec x).2.2.1 k) ((spec y).2.2.1 k)
    ((spec x).1 k) ((spec y).1 k)

end Papers.arxiv_2610_02983
