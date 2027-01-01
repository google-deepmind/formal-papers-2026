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

public import Papers.arxiv_2612_40165.Rigidity.FacetRank
public import Papers.arxiv_2612_40165.Rigidity.FacetDetermination

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Equality, restriction and the black coordinate projection

We retain the scalar variables while taking the rank of the subsystem.
This avoids choosing a preferred neighbour for each scalar. The difference
between its number of equations and its number of scalar coordinates is
exactly the sum of the multiplicities minus one over the nonempty fibres.
-/

open Module
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical

variable {B W E F : Type*} {d : ℕ}
  {b : E → B} {w : E → W} {p : W → Fin d → ℝ}

section Exact

variable [Fintype B] [Fintype W] [Fintype E]

/-- Equality in the one-sided count gives independent equations, and
the restriction to a facet of the limiting dimension is surjective. -/
theorem sharp_restriction {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (f : solutionSpace d b w p →ₗ[ℝ] V)
    (hinj : Function.Injective f)
    (heq : d * Fintype.card B + Fintype.card W = Fintype.card E + finrank ℝ V) :
    Function.Surjective (bipartiteSystem d b w p) ∧ Function.Surjective f ∧
      finrank ℝ (solutionSpace d b w p) = finrank ℝ V := by
  let L := bipartiteSystem d b w p
  have hr := L.finrank_range_add_finrank_ker
  rw [finrank_motion] at hr
  have hker : finrank ℝ (LinearMap.ker L) ≤ finrank ℝ V :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hu := Submodule.finrank_le (LinearMap.range L)
  rw [Module.finrank_pi] at hu
  have hdim : finrank ℝ (solutionSpace d b w p) = finrank ℝ V := by
    change finrank ℝ (LinearMap.ker L) = _
    omega
  refine ⟨?_, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj, hdim⟩
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change finrank ℝ (LinearMap.range L) = _
  rw [Module.finrank_pi]
  omega

end Exact

namespace Projection

variable (b w p)

/-- Restrict just the vector coordinates. -/
def black (s : Finset B) :
    solutionSpace d b w p →ₗ[ℝ] (s → Fin d → ℝ) where
  toFun m v := m.val.1 v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dimension of the space denoted by `U(S)` in §4. -/
def dim (s : Finset B) : ℕ := finrank ℝ (LinearMap.range (black b w p s))

variable [Fintype E]

/-- The selected edge equations. -/
abbrev Rows (s : Finset B) := {e : E // b e ∈ s}

/-- The scalar coordinates that occur in the selected rows. -/
def support (s : Finset B) : Finset W :=
  Finset.univ.image (fun e : Rows b s => w e.val)

/-- The black endpoint of a selected edge equation. -/
def rowBlack (s : Finset B) (e : Rows b s) : ↥s := ⟨b e.val, e.property⟩

/-- The white endpoint, viewed in the neighbourhood of the selected black vertices. -/
def rowWhite (s : Finset B) (e : Rows b s) : ↥(support b w s) :=
  ⟨w e.val, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩

/-- Restrict a global solution to the selected rows of the bipartite system. -/
def restrict (s : Finset B) :
    solutionSpace d b w p →ₗ[ℝ]
      solutionSpace d (rowBlack b s) (rowWhite b w s) (fun z => p z.val) where
  toFun m := ⟨(fun a => m.val.1 a.val, fun z => m.val.2 z.val), by
    apply (mem_solutionSpace_iff _ _ _ _ _).mpr
    intro e
    exact (mem_solutionSpace_iff _ _ _ _ _).mp m.property e.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {b w p}

/-- Deleting equations and unused coordinates preserves independence of
the remaining equations. -/
theorem row_surjective (hsurj : Function.Surjective (bipartiteSystem d b w p))
    (s : Finset B) :
    Function.Surjective (bipartiteSystem d (rowBlack b s) (rowWhite b w s)
      (fun z => p z.val)) := by
  intro y
  let Y : E → ℝ := Function.extend (fun e : Rows b s => e.val) y 0
  obtain ⟨m, hm⟩ := hsurj Y
  refine ⟨(fun a => m.1 a.val, fun z => m.2 z.val), ?_⟩
  funext e
  change bipartiteSystem d b w p m e.val = y e
  rw [hm]
  exact Function.Injective.extend_apply Subtype.val_injective y 0 e

/-- The selected scalars are determined by the selected vectors. -/
theorem restrict_ker (s : Finset B) :
    LinearMap.ker (restrict b w p s) = LinearMap.ker (black b w p s) := by
  ext m
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hm
    exact congrArg Prod.fst (congrArg Subtype.val hm)
  · intro hm
    apply Subtype.ext
    apply Prod.ext
    · exact hm
    · funext z
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp z.property
      change w e.val = z.val at he
      have hb : m.val.1 (b e.val) = 0 := congrFun hm ⟨b e.val, e.property⟩
      have h := (mem_solutionSpace_iff _ _ _ _ _).mp m.property e.val
      rw [hb, he] at h
      change m.val.2 z.val = 0
      simpa using h

section Finite

variable [Finite B] [Finite W]

theorem dim_eq_rank_restrict (s : Finset B) :
    dim b w p s = finrank ℝ (LinearMap.range (restrict b w p s)) := by
  have hr := (restrict b w p s).finrank_range_add_finrank_ker
  have hb := (black b w p s).finrank_range_add_finrank_ker
  rw [restrict_ker] at hr
  unfold dim
  omega

/-- Projection inequality before expanding row counts into multiplicities. -/
theorem upper (hsurj : Function.Surjective (bipartiteSystem d b w p)) (s : Finset B) :
    dim b w p s + Fintype.card (Rows b s) ≤ d * s.card + (support b w s).card := by
  rw [dim_eq_rank_restrict]
  have hsub := Submodule.finrank_le (LinearMap.range (restrict b w p s))
  have hr := (bipartiteSystem d (rowBlack b s) (rowWhite b w s)
    (fun z => p z.val)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (row_surjective hsurj s), finrank_top,
    Module.finrank_pi, finrank_motion, Fintype.card_coe, Fintype.card_coe] at hr
  apply (Nat.add_le_add_right hsub _).trans_eq
  rw [Nat.add_comm]
  exact hr

omit [Finite B] [Finite W] in
/-- Inside a facet each vector can be solved independently for arbitrary
scalar data. Hence a motion on a selected subsystem extends to the facet. -/
theorem restrict_surjective
    (hind : ∀ a, LinearIndependent ℝ (fun e : {e : E // b e = a} => p (w e.val)))
    (s : Finset B) : Function.Surjective (restrict b w p s) := by
  intro u
  let V : W → ℝ := Function.extend (fun z : support b w s => z.val) u.val.2 0
  have hV (z : support b w s) : V z.val = u.val.2 z :=
    Function.Injective.extend_apply Subtype.val_injective _ _ z
  have hsol : ∀ a : B, ∃ U : Fin d → ℝ, ∀ e : {e : E // b e = a},
      ∑ i, p (w e.val) i * U i = -V (w e.val) := by
    intro a
    let M : Matrix {e : E // b e = a} (Fin d) ℝ := fun e => p (w e.val)
    have hM : LinearIndependent ℝ M.row := hind a
    obtain ⟨U, hU⟩ := hM.mulVec_surjective (fun e => -V (w e.val))
    exact ⟨U, fun e => congrFun hU e⟩
  choose U hU using hsol
  let U' (a : B) : Fin d → ℝ := if h : a ∈ s then u.val.1 ⟨a, h⟩ else U a
  have hU' (a : s) : U' a.val = u.val.1 a := dite_eq_left a.property
  have hm : (U', V) ∈ solutionSpace d b w p := by
    apply (mem_solutionSpace_iff _ _ _ _ _).mpr
    intro e
    change ∑ i, p (w e) i * U' (b e) i + V (w e) = 0
    by_cases h : b e ∈ s
    · have hrow := (mem_solutionSpace_iff _ _ _ _ _).mp u.property ⟨e, h⟩
      rw [show U' (b e) = u.val.1 (rowBlack b s ⟨e, h⟩) from hU' ⟨b e, h⟩,
        show V (w e) = u.val.2 (rowWhite b w s ⟨e, h⟩) from hV (rowWhite b w s ⟨e, h⟩)]
      exact hrow
    · rw [show U' (b e) = U (b e) from dite_eq_right h, hU (b e) ⟨e, rfl⟩, neg_add_cancel]
  exact ⟨⟨(U', V), hm⟩, Subtype.ext (Prod.ext (funext hU') (funext hV))⟩

/-- For a facet we have equality, even if some scalars are unused. -/
theorem exact_of_independent
    (hind : ∀ a, LinearIndependent ℝ (fun e : {e : E // b e = a} => p (w e.val)))
    (s : Finset B) :
    dim b w p s + Fintype.card (Rows b s) = d * s.card + (support b w s).card := by
  rw [dim_eq_rank_restrict, LinearMap.range_eq_top.mpr (restrict_surjective hind s),
    finrank_top]
  have hs := bipartiteSystem_surjective d b w p hind
  have hr := (bipartiteSystem d (rowBlack b s) (rowWhite b w s)
    (fun z => p z.val)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (row_surjective hs s), finrank_top,
    Module.finrank_pi, finrank_motion, Fintype.card_coe, Fintype.card_coe] at hr
  unfold solutionSpace
  omega

end Finite

end Projection
end Cubical

end
end Papers.arxiv_2612_40165
