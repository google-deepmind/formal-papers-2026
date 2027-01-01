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

public import Papers.arxiv_2612_40165.Equality.Projection
public import Papers.arxiv_2612_40165.Rigidity.ColoredGraph

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Counting the scalar eliminations in §4

The fibres of the white endpoint map record the multiplicity with which
a white vertex constrains the vectors visible in a projection.
-/

open Module
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Projection

variable {B W E : Type*} {d : ℕ}
  {b : E → B} {w : E → W} {p : W → Fin d → ℝ} [Fintype E]

/-- Number of selected rows at a scalar coordinate. -/
def multiplicity (b : E → B) (w : E → W) (s : Finset B) (z : W) : ℕ :=
  Fintype.card {e : Rows b s // w e.val = z}

theorem multiplicity_eq_natCard (s : Finset B) (z : W) :
    multiplicity b w s z = Nat.card {e : Rows b s // w e.val = z} := by
  rw [multiplicity, Nat.card_eq_fintype_card]

theorem mem_support (s : Finset B) (z : W) :
    z ∈ support b w s ↔ 0 < multiplicity b w s z := by
  simp only [support, Finset.mem_image, Finset.mem_univ, true_and, multiplicity,
    Fintype.card_pos_iff, nonempty_subtype]

variable [Fintype W]

theorem sum_multiplicity (s : Finset B) :
    ∑ z, multiplicity b w s z = Fintype.card (Rows b s) := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun e : Rows b s => w e.val)),
    Fintype.card_sigma]
  rfl

theorem sum_excess (s : Finset B) :
    ∑ z, (multiplicity b w s z - 1) + (support b w s).card =
      Fintype.card (Rows b s) := by
  have hs : ∑ z, (if z ∈ support b w s then 1 else 0 : ℕ) = (support b w s).card := by
    rw [Finset.sum_boole]
    simp
  rw [← hs, ← Finset.sum_add_distrib, ← sum_multiplicity (w := w)]
  apply Finset.sum_congr rfl
  intro z _
  simp only [mem_support]
  split <;> omega

/-- The projection inequality in the summation form used twice in §4. -/
theorem projection_inequality [Finite B]
    (hsurj : Function.Surjective (bipartiteSystem d b w p)) (s : Finset B) :
    dim b w p s + ∑ z, (multiplicity b w s z - 1) ≤ d * s.card := by
  have h := upper hsurj s
  rw [← sum_excess (w := w)] at h
  omega

/-- Counting rows by their vector endpoint, with a constant row degree. -/
theorem card_rows_of_degree (s : Finset B) (k : ℕ)
    (hdeg : ∀ a ∈ s, Fintype.card {e : E // b e = a} = k) :
    Fintype.card (Rows b s) = k * s.card := by
  let e (a : s) : {e : Rows b s // rowBlack b s e = a} ≃ {e : E // b e = a.val} :=
    { toFun := fun e => ⟨e.val.val, congrArg Subtype.val e.property⟩
      invFun := fun e => ⟨⟨e.val, e.property.symm ▸ a.property⟩, Subtype.ext e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (rowBlack b s)), Fintype.card_sigma]
  simp_rw [fun a : s => (Fintype.card_congr (e a)).trans (hdeg a.val a.property)]
  simp [Nat.mul_comm]

omit [Fintype E] [Fintype W] in
/-- Transfer a lower bound from a system whose solutions all extend to
the larger system, allowing the selected tuples to have different types. -/
theorem dim_mono_of_extension {B' W' E' : Type*}
    {b' : E' → B'} {w' : E' → W'} {p' : W' → Fin d → ℝ}
    (s : Finset B) (t : Finset B') (i : s → t)
    (hext : ∀ u : solutionSpace d b w p,
      ∃ v : solutionSpace d b' w' p', ∀ a : s, u.val.1 a.val = v.val.1 (i a).val) :
    dim b w p s ≤ dim b' w' p' t := by
  let project : LinearMap.range (black b' w' p' t) →ₗ[ℝ] (s → Fin d → ℝ) :=
    { toFun := fun x a => x.val (i a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : LinearMap.range (black b w p s) ≤ LinearMap.range project := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := hext u
    exact ⟨⟨_, v, rfl⟩, funext (fun a => (hv a).symm)⟩
  exact (Submodule.finrank_mono hle).trans project.finrank_range_le

end Cubical.Projection

end
end Papers.arxiv_2612_40165
