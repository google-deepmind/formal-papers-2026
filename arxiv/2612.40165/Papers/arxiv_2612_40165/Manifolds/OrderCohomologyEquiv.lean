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

public import Papers.arxiv_2612_40165.Manifolds.OrderCohomology

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Relabelling the order complex

An order isomorphism carries strictly ascending chains to strictly ascending
chains. It commutes with every face deletion, hence also with the alternating
coboundary over any field.
-/

noncomputable section

namespace Cubical.PL.OrderCohomology

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Transport the comparability graph along an order isomorphism. -/
def comparableIso (e : P ≃o Q) : comparableGraph P ≃g comparableGraph Q where
  __ := e.toEquiv
  map_rel_iff' := by
    intro x y
    change (e x < e y ∨ e y < e x) ↔ x < y ∨ y < x
    rw [OrderIso.lt_iff_lt, OrderIso.lt_iff_lt]

/-- Postcompose each chain with an order isomorphism. -/
def simplexEquiv (e : P ≃o Q) (q : ℕ) : Simplex P q ≃ Simplex Q q where
  toFun s := s.trans e.toOrderEmbedding
  invFun s := s.trans e.symm.toOrderEmbedding
  left_inv s := by ext i; exact e.symm_apply_apply _
  right_inv s := by ext i; exact e.apply_symm_apply _

variable (k : Type*) [Field k] (e : P ≃o Q)

/-- Pull cochains back along the induced bijection of chains. -/
def pull (q : ℕ) : Cochain k Q q ≃ₗ[k] Cochain k P q :=
  LinearEquiv.funCongrLeft k k (simplexEquiv e q)

theorem pull_coboundary (q : ℕ) (f : Cochain k Q q) :
    pull k e (q + 1) (coboundary k Q q f) = coboundary k P q (pull k e q f) := rfl

theorem pull_kernel (q : ℕ) :
    (LinearMap.ker (coboundary k Q q)).map (pull k e q).toLinearMap =
      LinearMap.ker (coboundary k P q) := by
  ext f
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [LinearMap.mem_ker] at hg ⊢
    rw [LinearEquiv.coe_toLinearMap, ← pull_coboundary, hg, map_zero]
  · intro hf
    obtain ⟨g, rfl⟩ := (pull k e q).surjective f
    refine ⟨g, ?_, rfl⟩
    rw [LinearMap.mem_ker] at hf ⊢
    apply (pull k e (q + 1)).injective
    rw [pull_coboundary, hf, map_zero]

theorem pull_range (q : ℕ) :
    (LinearMap.range (coboundary k Q q)).map (pull k e (q + 1)).toLinearMap =
      LinearMap.range (coboundary k P q) := by
  ext f
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨pull k e q g, (pull_coboundary k e q g).symm⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨h, rfl⟩ := (pull k e q).surjective g
    exact ⟨_, ⟨h, rfl⟩, pull_coboundary k e q h⟩

/-- All three cohomological conditions are preserved, including exactness
in degrees other than the top one. -/
theorem IsSphere.of_orderIso {k : Type*} [Field k] {n : ℕ} (h : IsSphere k Q n)
    (e : P ≃o Q) : IsSphere k P n := by
  refine ⟨?_, fun q hq => ?_, fun q hq => ?_⟩
  · exact (LinearEquiv.funCongrLeft k k
      (comparableIso e).connectedComponentEquiv).finrank_eq.symm.trans
      h.zero
  · rw [← pull_kernel k e, ← pull_range k e]
    exact Submodule.map_mono (h.exact q hq)
  · rw [← ((pull k e (q + 1)).ofSubmodules _ _ (pull_kernel k e (q + 1))).finrank_eq,
      ← ((pull k e (q + 1)).ofSubmodules _ _ (pull_range k e q)).finrank_eq]
    exact h.top q hq

end Cubical.PL.OrderCohomology

end

end Papers.arxiv_2612_40165
