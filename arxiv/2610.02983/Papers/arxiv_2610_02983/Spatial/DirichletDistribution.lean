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

public import Papers.arxiv_2610_02983.Spatial.DirichletLaplacian

/-! The full form-operator graph is exactly the distributional negative
divergence of the actual weak gradient on H¹₀, with an L² right side. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

/-- The weak equation −Δu = f tested by pairing the gradient of u with the gradient of each
spatial test function. -/
@[expose]
def IsWeakNegativeLaplacian (u : WeakSobolevJet d 1 (volume.restrict S) S)
    (f : Lp ℝ 2 (volume.restrict S)) : Prop :=
  ∀ φ : SpatialTest S, weakGradientPairing u φ.sobolevJet = inner ℝ f (φ.toLp (volume.restrict S))

theorem isWeakNegativeLaplacian_iff_dirichlet (hS : IsOpen S)
    (u : WeakSobolevJet d 1 (volume.restrict S) S) (f : Lp ℝ 2 (volume.restrict S)) :
    IsWeakNegativeLaplacian u f ↔ ∀ v : WeakSobolevJet d 1 (volume.restrict S) S,
      v ∈ dirichletJetSpace S → weakGradientPairing u v = inner ℝ f (WeakSobolevJet.value v) := by
  constructor
  · intro h v hv
    have hc : IsClosed {w : WeakSobolevJet d 1 (volume.restrict S) S |
        weakGradientPairing u w = inner ℝ f (WeakSobolevJet.value w)} :=
      isClosed_eq (weakGradientPairing u).continuous (continuous_const.inner
          WeakSobolevJet.valueCLM.continuous)
    apply closure_minimal (s :=
      (Submodule.span ℝ (Set.range (fun φ : SpatialTest S => φ.sobolevJet)) : Set _)) _ hc hv
    intro w hw
    obtain ⟨φ,rfl⟩ := exists_test_of_mem_test_span hS hw
    change weakGradientPairing u φ.sobolevJet = inner ℝ f (WeakSobolevJet.value φ.sobolevJet)
    rw [φ.sobolevJet_value]
    exact h φ
  · intro h φ
    simpa only [φ.sobolevJet_value] using h φ.sobolevJet (test_mem_dirichletJetSpace S φ)

theorem negativeLaplacian_isWeak (u : WeakSobolevJet d 2 (volume.restrict S) S) :
    IsWeakNegativeLaplacian (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u) (negativeLaplacian u) :=
  negativeLaplacian_test u

/-- A first-order jet in the Dirichlet jet space regarded as a state of the Dirichlet energy
space. -/
@[expose]
def dirichletJetEnergy (u : WeakSobolevJet d 1 (volume.restrict S) S)
    (hu : u ∈ dirichletJetSpace S) : DirichletEnergy S :=
  ⟨SobolevHilbert.ofJet u,⟨u,hu,rfl⟩⟩

theorem dirichlet_operator_graph_iff (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (x f : Lp ℝ 2 (volume.restrict S)) :
    (∃ z : (boundedDirichletOriginalForm hS hd hb).model.domain,
      (z : Lp ℝ 2 (volume.restrict S)) = x ∧
        (boundedDirichletOriginalForm hS hd hb).model.operator z = f) ↔
    ∃ u : WeakSobolevJet d 1 (volume.restrict S) S,
      WeakSobolevJet.value u = x ∧ u ∈ dirichletJetSpace S ∧ IsWeakNegativeLaplacian u f := by
  rw [(boundedDirichletOriginalForm hS hd hb).model.operator_isAssociated x f]
  constructor
  · rintro ⟨v,hv,hf⟩
    refine ⟨SobolevHilbert.toJet v.val,hv,(mem_dirichletJetSpace_iff S hS _).mpr v.property,?_⟩
    intro φ
    have hh := hf (dirichletJetEnergy φ.sobolevJet (test_mem_dirichletJetSpace S φ))
    change weakGradientPairing (SobolevHilbert.toJet v.val) φ.sobolevJet =
      inner ℝ f (WeakSobolevJet.value φ.sobolevJet) at hh
    simpa only [φ.sobolevJet_value] using hh
  · rintro ⟨u,hux,hu,hf⟩
    refine ⟨dirichletJetEnergy u hu,hux,?_⟩
    intro v
    exact (isWeakNegativeLaplacian_iff_dirichlet hS u f).mp hf (SobolevHilbert.toJet v.val)
      ((mem_dirichletJetSpace_iff S hS _).mpr v.property)

end Papers.arxiv_2610_02983
