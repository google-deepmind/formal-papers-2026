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

public import Papers.arxiv_2612_40165.Rigidity.ColoredGraph
public import Papers.arxiv_2612_40165.Rigidity.FacetCompletion
public import Papers.arxiv_2612_40165.Rigidity.FacetDetermination
public import Papers.arxiv_2612_40165.Rigidity.GenericCertificates
public import Papers.arxiv_2612_40165.Rigidity.GenericNeighbors
public import Papers.arxiv_2612_40165.Rigidity.RigidityGenericity

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Rigidity after adding the facet non-edges

The added edges are indexed by a finite set of black–white pairs. On the
facet a centre sees every white vertex, so the white scalars are fixed by
one vector. At each remaining black vertex, taking scalar products against
its `d` distinct neighbours determines the same vector. The restriction
map then identifies the global motion.
-/

noncomputable section

namespace Cubical.Bipartite

open Matrix
attribute [local instance low] Classical.propDecidable

variable {W : Type*} {d : ℕ}

/-- A prescribed nonzero polynomial condition can be imposed simultaneously
with independence of every `d` distinct white vectors. -/
theorem exists_independent_placement [Finite W]
    {Q : MvPolynomial (W × Fin d) ℝ} (hQ : Q ≠ 0) :
    ∃ x : W × Fin d → ℝ, MvPolynomial.eval x Q ≠ 0 ∧
      ∀ j : Fin d ↪ W, LinearIndependent ℝ (fun a i => x (j a, i)) := by
  let : Fintype W := Fintype.ofFinite W
  let M := fun j : Fin d ↪ W => neighborPolynomialMatrix d j
  have hn (j : Fin d ↪ W) : ((M j)ᵀ * M j).det ≠ 0 :=
    gramPolynomial_ne_zero _ (neighborMatrix_has_injective_specialization d j j.injective
      (by rw [Fintype.card_fin]))
  have hprod : (∏ j, ((M j)ᵀ * M j).det) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)
  obtain ⟨x, hx⟩ := Cubical.exists_eval_ne_zero (mul_ne_zero hQ hprod)
  rw [map_mul, mul_ne_zero_iff, map_prod] at hx
  refine ⟨x, hx.1, fun j => (neighborMatrix_injective_iff d j x).mp ?_⟩
  apply (gram_det_ne_zero_iff _).mp
  rw [← eval_gram_det]
  exact Finset.prod_ne_zero_iff.mp hx.2 j (Finset.mem_univ _)

theorem eq_of_neighbor_pairings {p : W → Fin d → ℝ}
    (hi : ∀ j : Fin d ↪ W, LinearIndependent ℝ (fun a => p (j a)))
    (t : Finset W) (ht : t.card = d) {u v : Fin d → ℝ}
    (he : ∀ w ∈ t, (∑ i, p w i * u i) = ∑ i, p w i * v i) : u = v := by
  let e : Fin d ≃ t := (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans ht)).symm
  let j : Fin d ↪ W :=
    ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
  let M : Matrix (Fin d) (Fin d) ℝ := fun a => p (j a)
  have hli : LinearIndependent ℝ M.row := hi j
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      (Matrix.mulVec_surjective_iff_isUnit.mp hli.mulVec_surjective)
  exact hinj (funext fun a => he (j a) (e a).property)

variable {V F : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)

/-- The original edges and the added pairs, with their origins distinguished. -/
abbrev AugmentedEdge (A : Finset (Black c × White c)) := Edge c ⊕ ↥A

/-- Black endpoint of either kind of edge. -/
def augmentedBlack (A : Finset (Black c × White c)) : AugmentedEdge c A → Black c :=
  Sum.elim (black c) (fun e => e.val.1)

/-- White endpoint of either kind of edge. -/
def augmentedWhite (A : Finset (Black c × White c)) : AugmentedEdge c A → White c :=
  Sum.elim (white c) (fun e => e.val.2)

/-- The normalized `(1,d)`-rigidity of the graph after adding the indicated
black–white pairs. The theorems below require these pairs to be new. -/
def RigidAfter [Fintype V] (d : ℕ) (A : Finset (Black c × White c)) : Prop :=
  OneDRigid d (augmentedBlack c A) (augmentedWhite c A)

theorem mem_augmented_iff (A : Finset (Black c × White c)) (p : White c → Fin d → ℝ)
    (m : Motion (Black c) (White c) d) :
    m ∈ solutionSpace d (augmentedBlack c A) (augmentedWhite c A) p ↔
      ∀ b w, G.Adj b.val w.val ∨ (b, w) ∈ A →
        (∑ i, p w i * m.1 b i) + m.2 w = 0 := by
  rw [mem_solutionSpace_iff]
  constructor
  · intro h b w e
    rcases e with e | e
    · exact h (.inl ⟨(b, w), e⟩)
    · exact h (.inr ⟨(b, w), e⟩)
  · intro h e
    cases e with
    | inl e => exact h e.val.1 e.val.2 (Or.inl e.property)
    | inr e => exact h e.val.1 e.val.2 (Or.inr e.property)

variable [Fintype V]

/-- Every generic rigidity certificate forces the expected lower bound on
the total number of rows. This count even allows redundant equations. -/
theorem RigidAfter.edge_count {c : G.Coloring Bool} {A : Finset (Black c × White c)}
    (h : RigidAfter c d A) (b₀ : Black c) :
    d * Fintype.card (Black c) + Fintype.card (White c) ≤ Fintype.card (Edge c) + A.card + d := by
  have hc := OneDRigid.edge_count h b₀
  simpa only [AugmentedEdge, Fintype.card_sum, Fintype.card_coe] using hc

/-- Abstract facet completion, with all geometric input isolated in the
cardinalities, degrees and generic injectivity of restriction. -/
theorem augment_facet (C : FacetCover (black c) (white c) F) (f : F)
    (hd : 4 ≤ d)
    (hb : Fintype.card {b : Black c // C.blackMem f b} = 2 ^ (d - 2))
    (hw : Fintype.card {w : White c // C.whiteMem f w} = 2 ^ (d - 2))
    (hdeg : ∀ b : Black c, C.blackMem f b →
      Fintype.card {w : White c // C.whiteMem f w ∧ G.Adj b.val w.val} = d - 1)
    (hcert : ∃ Q : MvPolynomial (White c × Fin d) ℝ, Q ≠ 0 ∧
      ∀ x : White c × Fin d → ℝ, MvPolynomial.eval x Q ≠ 0 →
        Function.Injective (C.restriction d (fun w i => x (w, i)) f)) :
    ∃ A : Finset (Black c × White c), A.card = 2 ^ (d - 1) - d ∧
      (∀ e ∈ A, C.blackMem f e.1 ∧ C.whiteMem f e.2 ∧ ¬ G.Adj e.1.val e.2.val) ∧
      RigidAfter c d A := by
  let bF := Finset.univ.filter (C.blackMem f)
  let wF := Finset.univ.filter (C.whiteMem f)
  let R (b : Black c) (w : White c) := G.Adj b.val w.val
  have memB (b : Black c) : b ∈ bF ↔ C.blackMem f b := by simp [bF]
  have memW (w : White c) : w ∈ wF ↔ C.whiteMem f w := by simp [wF]
  have cardB : bF.card = 2 ^ (d - 2) := (Fintype.card_subtype (C.blackMem f)).symm.trans hb
  have cardW : wF.card = 2 ^ (d - 2) := (Fintype.card_subtype (C.whiteMem f)).symm.trans hw
  have degrees (b : Black c) (h : b ∈ bF) : (wF.filter (R b)).card = d - 1 := by
    have hh := hdeg b ((memB b).mp h)
    rw [Fintype.card_subtype] at hh
    simpa only [wF, R, Finset.filter_filter] using hh
  obtain ⟨A, hcard, hnew, b₀, _, hcenter, hother⟩ :=
    exists_facet_completion R bF wF hd cardB cardW degrees
  refine ⟨A, hcard, fun e he => ?_, ?_⟩
  · obtain ⟨hb', hw', hn⟩ := hnew e he
    exact ⟨(memB _).mp hb', (memW _).mp hw', hn⟩
  obtain ⟨Q, hQ, hgen⟩ := hcert
  obtain ⟨x, hx, hind⟩ := exists_independent_placement hQ
  let p := fun w i => x (w, i)
  have hwcard : d ≤ Fintype.card (White c) :=
    (dimension_le_facet_class_card hd).trans
      (hw.symm.le.trans (Fintype.card_subtype_le (C.whiteMem f)))
  apply RigidPlacement.oneDRigid (p := p) _ b₀ hwcard
  intro m hm
  have he := (mem_augmented_iff c A p m).mp hm
  have hm' : m ∈ solutionSpace d (black c) (white c) p :=
    (mem_solutionSpace_iff _ _ _ _ _).mpr fun e => he _ _ (Or.inl e.property)
  let u := m.1 b₀
  have hs (w : White c) (h : w ∈ wF) : m.2 w = -(∑ i, p w i * u i) :=
    eq_neg_of_add_eq_zero_right (he b₀ w (hcenter w h))
  have hu (b : Black c) (h : b ∈ bF) : m.1 b = u := by
    by_cases h0 : b = b₀
    · exact congrArg m.1 h0
    obtain ⟨t, hsub, ht, het⟩ := hother b h h0
    apply eq_of_neighbor_pairings (p := p) hind t ht
    intro w hw'
    have hh := he b w (het _ hw')
    rw [hs w (hsub hw'), ← sub_eq_add_neg] at hh
    exact sub_eq_zero.mp hh
  have ht := trivialMotion_mem (black c) (white c) p u
  have eq : C.restriction d p f ⟨m, hm'⟩ = C.restriction d p f ⟨trivialMotion p u, ht⟩ :=
    Subtype.ext (Prod.ext (funext fun b => hu b.val ((memB _).mpr b.property))
      (funext fun w => hs w.val ((memW _).mpr w.property)))
  exact ⟨u, congrArg Subtype.val (hgen x hx eq)⟩

end Cubical.Bipartite

end

end Papers.arxiv_2612_40165
