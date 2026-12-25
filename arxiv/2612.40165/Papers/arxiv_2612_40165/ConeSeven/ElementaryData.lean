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

public import Papers.arxiv_2612_40165.ConeSeven.Signs
public import Papers.arxiv_2612_40165.ConeSeven.BoxConfiguration

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Elementary cubical polytopes of Blind and Blind

A set of facets of the sign cube meeting at its positive corner is
specified by a set of indices. Project from the point with coordinate
two on these indices and zero elsewhere. The projected boundary has
one vertex for each sign word incident to both a visible and a hidden
facet. This includes the case where every index is selected.
-/

open Set Cubical.ConeSeven
open PolytopeGeometry

noncomputable section

namespace Cubical.ConeSeven.ElementaryData

/-- Coordinates of the source cube of dimension one higher than the target. -/
abbrev Index (d : ℕ) := Fin (d + 1)
/-- The signs at one vertex of the source cube. -/
abbrev Word (d : ℕ) := Bits (Index d)

/-- The visible facets determining the center of the projection. -/
structure Data (d : ℕ) where
  /-- Coordinates whose positive facet is visible from the chosen center. -/
  visible : Finset (Index d)
  /-- The first coordinate can be eliminated on the affine section. -/
  zero_mem : 0 ∈ visible
  /-- A second visible coordinate is available when prescribing a single sign. -/
  size : 2 ≤ visible.card

variable {d : ℕ}

/-- An exposed box fixes both a visible sign and a hidden sign. -/
def Fixed (V : Finset (Index d)) (s : Word d) (A : Finset (Index d)) : Prop :=
  (∃ i ∈ V, i ∉ A ∧ s i = true) ∧ (∃ j ∉ A, j ∉ V ∨ s j = false)

instance (V : Finset (Index d)) (s : Word d) (A : Finset (Index d)) :
    Decidable (Fixed V s A) := by
  unfold Fixed
  infer_instance

variable (D : Data d)

/-- A source vertex on both a visible and a hidden facet. -/
abbrev Label (D : Data d) := {s : Word d // Fixed D.visible s ∅}

/-- The underlying cube signs of a retained vertex. -/
def code : Label D ↪ Word d := Function.Embedding.subtype _

theorem other (i : Index d) : ∃ j ∈ D.visible, j ≠ i := by
  by_contra! h
  have hc : D.visible.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    (h a ha).trans (h b hb).symm
  have := D.size
  omega

/-- Each coordinate takes both signs among boundary vertices. -/
theorem prescribe (i : Index d) (b : Bool) : ∃ v : Label D, v.val i = b := by
  by_cases hi : i ∈ D.visible
  · obtain ⟨j, hj, hj'⟩ := other D i
    let s : Word d := fun k => if k = i then b else !b
    have hs : Fixed D.visible s ∅ := by
      cases b
      · exact ⟨⟨j, hj, by simp, by simp [s, hj']⟩, i, by simp, Or.inr (by simp [s])⟩
      exact ⟨⟨i, hi, by simp, by simp [s]⟩, j, by simp, Or.inr (by simp [s, hj'])⟩
    exact ⟨⟨s, hs⟩, by simp [s]⟩
  let s : Word d := fun k => if k = i then b else true
  have hn : 0 ≠ i := fun h => hi (h ▸ D.zero_mem)
  exact ⟨⟨s, ⟨0, D.zero_mem, by simp, by simp [s, hn]⟩, i, by simp, Or.inl hi⟩, by simp [s]⟩

instance : Nonempty (Label D) := (prescribe D 0 true).nonempty

/-- Indicator of the selected coordinates. -/
def mask (i : Index d) : ℝ := if i ∈ D.visible then 1 else 0

/-- Coordinates of the projection center, twice the visibility indicator. -/
def base (i : Index d) : ℝ := 2 * mask D i

/-- The positive divisor normalizing the ray through the sign vector. -/
def depth (s : Word d) : ℝ := ∑ i ∈ D.visible, (base D i - signVal (s i))

theorem depth_pos (s : Word d) : 0 < depth D s := by
  apply Finset.sum_pos
  · intro i hi
    cases h : s i <;> norm_num [base, mask, hi]
  · exact ⟨0, D.zero_mem⟩

/-- Omit coordinate zero on the affine section where the selected
translated coordinates sum to minus one. -/
def point (x : Label D) : Fin d → ℝ :=
  fun i => (signVal (x.val i.succ) - base D i.succ) / depth D x.val

/-- Lift a support functional and a proposed maximum to the source coordinates. -/
def pull (u : Fin d → ℝ) (r : ℝ) : Index d → ℝ :=
  Fin.cons (0 : ℝ) u + r • mask D

/-- Eliminate the first coordinate of the lifted functional on the affine section. -/
def projected (a : Index d → ℝ) : Fin d → ℝ := fun i => a i.succ - a 0 * mask D i.succ

/-- Value of a linear functional on a vertex translated by the projection center. -/
def raw (s : Word d) (a : Index d → ℝ) : ℝ :=
  ∑ i, (signVal (s i) - base D i) * a i

/-- Support value of the translated cube, optimized one sign at a time. -/
def maximum (a : Index d → ℝ) : ℝ := ∑ i, (|a i| - base D i * a i)

@[simp] theorem pull_projected (a : Index d → ℝ) : pull D (projected D a) (a 0) = a := by
  ext i
  cases i using Fin.cases
  · simp [pull, mask, D.zero_mem]
  · simp [pull, projected]

@[simp] theorem projected_pull (u : Fin d → ℝ) (r : ℝ) : projected D (pull D u r) = u := by
  ext i
  simp [projected, pull, mask, D.zero_mem]

theorem raw_pull (v : Label D) (u : Fin d → ℝ) (r : ℝ) :
    raw D v.val (pull D u r) = (point D v ⬝ᵥ u - r) * depth D v.val := by
  have hc : (point D v ⬝ᵥ u) * depth D v.val =
      ∑ i, (signVal (v.val i.succ) - base D i.succ) * u i := by
    rw [dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold point
    field_simp [(depth_pos D v.val).ne']
  have hm : (∑ i, (signVal (v.val i) - base D i) * (r * mask D i)) = -r * depth D v.val := by
    simp only [mask, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, depth, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold raw pull
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [hm, Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add, sub_mul, hc]
  simp only [Fin.cons_succ]
  ring

theorem raw_le (s : Word d) (a : Index d → ℝ) : raw D s a ≤ maximum D a := by
  apply Finset.sum_le_sum
  intro i _
  rw [sub_mul]
  exact sub_le_sub (signVal_mul_le_abs _ _) le_rfl

theorem raw_eq_iff (s : Word d) (a : Index d → ℝ) :
    raw D s a = maximum D a ↔ s ∈ box (fun i => signBit (a i)) (zeroCoords a) := by
  simp only [raw, maximum, sub_mul, Finset.sum_sub_distrib, sub_left_inj]
  exact score_eq_iff s a

/-- The nonpositive halfspace over the boundary labels contains the full
cube. If the maximizing sign word has no visible sign, forcing a single
one would still make every selected contribution strictly positive. If
it has no hidden sign, every contribution is nonpositive already. -/
theorem maximum_nonpos (a : Index d → ℝ) (h : ∀ v : Label D, raw D v.val a ≤ 0) :
    maximum D a ≤ 0 := by
  let s : Word d := fun i => signBit (a i)
  by_cases hv : ∃ i ∈ D.visible, s i = true
  · obtain ⟨i, hi, he⟩ := hv
    by_cases hh : ∃ j, j ∉ D.visible ∨ s j = false
    · obtain ⟨j, hj⟩ := hh
      rw [← (raw_eq_iff D s a).mpr (mem_box _ _)]
      exact h ⟨s, ⟨i, hi, by simp, he⟩, j, by simp, hj⟩
    apply Finset.sum_nonpos
    intro k _
    have hk : k ∈ D.visible :=
      Classical.byContradiction fun hn => hh ⟨k, Or.inl hn⟩
    have hn : 0 ≤ a k :=
      Classical.byContradiction fun hn => hh ⟨k, Or.inr (by simp [s, signBit, hn])⟩
    simp [base, mask, hk, abs_of_nonneg hn]
    linarith
  have hneg (i) (hi : i ∈ D.visible) : a i < 0 :=
    lt_of_not_ge (fun he => hv ⟨i, hi, by simp [s, signBit, he]⟩)
  let t : Word d := fun i => if i = 0 then true else s i
  obtain ⟨j, hj, hj'⟩ := other D 0
  have ht : Fixed D.visible t ∅ :=
    ⟨⟨0, D.zero_mem, by simp, by simp [t]⟩, j, by simp,
      Or.inr (by simp [t, hj', s, signBit, (hneg j hj).not_ge])⟩
  have hp (i) (hi : i ∈ D.visible) : 0 < (signVal (t i) - base D i) * a i := by
    apply mul_pos_of_neg_of_neg _ (hneg i hi)
    cases t i <;> norm_num [base, mask, hi]
  exfalso
  apply (h ⟨t, ht⟩).not_gt
  change 0 < raw D t a
  refine Finset.sum_pos' ?_ ⟨0, Finset.mem_univ _, hp 0 D.zero_mem⟩
  intro i _
  by_cases hi : i ∈ D.visible
  · exact (hp i hi).le
  have he := (signVal_mul_eq_iff (s i) (a i)).mpr (fun _ => rfl)
  have hn : i ≠ 0 := fun h0 => hi (h0.symm ▸ D.zero_mem)
  simp [t, hi, hn, mask, base, he]

end Cubical.ConeSeven.ElementaryData

end
end Papers.arxiv_2612_40165
