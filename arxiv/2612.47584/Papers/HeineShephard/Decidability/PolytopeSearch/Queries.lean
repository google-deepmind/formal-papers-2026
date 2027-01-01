/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Decidability.PolytopeSearch.Binders
public import Papers.HeineShephard.Decidability.PolytopeSearch.Certificates

/-!
# Geometric tests in the ordered field

A set is supplied by its membership predicate. Quantifying over a point
therefore suffices to test equality of sets, nonemptiness, or whether the
set contains a ball. No promise about dimension enters these tests.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.PolytopeSearch
open VolumePolynomials Set
open scoped Pointwise

variable {V W : Context} {d : ℕ} {m : Point W → ℕ}
    {x y : Point W → Space d} {S T : Point W → Set (Space d)}

/-- Uniform ordered-field membership tests, also with extra parameters. -/
def Query (S : Point W → Set (Space d)) : Prop :=
  ∀ {V} {f : Point V → Point W}, Restriction f → ∀ x, Coordinates x →
    Test (fun p => x p ∈ S (f p))

theorem Query.comp (hs : Query S) {f : Point V → Point W}
    (hf : Restriction f) : Query (fun p => S (f p)) := by
  intro U g hg
  exact hs (hf.comp hg)

theorem Query.nonempty (hs : Query S) : Test (fun p => (S p).Nonempty) := by
  apply Test.existsCoords
  intro V f hf x hx
  exact hs hf x hx

theorem Query.eq (hs : Query S) (ht : Query T) : Test (fun p => S p = T p) := by
  refine (Test.allCoords (P := fun p x => x ∈ S p ↔ x ∈ T p) ?_).of_iff
    (fun _ => Set.ext_iff.symm)
  intro V f hf x hx
  exact (hs hf x hx).iff (ht hf x hx)

theorem Query.translate (hs : Query S) (hy : Coordinates y) :
    Query (fun p => {y p} + S p) := by
  intro V f hf x hx
  refine (hs hf (fun p => x p - y (f p)) (fun j => (hx j).sub ((hy j).comp hf))).of_iff ?_
  intro p
  constructor
  · intro h
    exact ⟨_, rfl, _, h, add_sub_cancel ..⟩
  · rintro ⟨_, rfl, z, hz, he⟩
    rwa [← he, add_sub_cancel_left]

theorem Coordinates.eq (hx : Coordinates x) (hy : Coordinates y) :
    Test (fun p => x p = y p) :=
  (Test.all (P := fun p i => x p i = y p i) (fun i => (hx i).eq (hy i))).of_iff
    fun _ => funext_iff.symm

theorem Coordinates.normal (hx : Coordinates x) (hy : Coordinates y) :
    Scalar (fun p => normal (x p) (y p)) :=
  (Scalar.sum (x := fun p i => x p i * y p i) (fun i => (hx i).mul (hy i))).of_eq
    fun _ => (normal_apply ..).symm

private theorem interior_iff (S : Set (Space d)) :
    interior S ≠ ∅ ↔ ∃ x : Space d, ∃ r : ℝ, 0 < r ∧
      ∀ y : Space d, (∀ i, -r < y i - x i ∧ y i - x i < r) → y ∈ S := by
  rw [Set.ne_empty_iff_nonempty]
  change (∃ x, x ∈ interior S) ↔ _
  refine exists_congr fun x => ?_
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine exists_congr fun r => and_congr_right fun hr => ?_
  simp only [Set.subset_def, Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr,
    Pi.sub_apply, Real.norm_eq_abs, abs_lt]

theorem Query.flat (hs : Query S) : Test (fun p => interior (S p) = ∅) := by
  suffices h : Test (fun p => interior (S p) ≠ ∅) from h.not.of_iff (fun _ => not_not)
  simp_rw [interior_iff]
  apply Test.existsCoords
  intro V f hf x hx
  apply Test.existsScalar
  intro U g hg r hr
  refine (Scalar.zero.lt hr).and ?_
  apply Test.allCoords
  intro B k hk y hy
  refine Test.imp ?_ (hs (hf.comp (hg.comp hk)) y hy)
  apply Test.all
  intro i
  have hh := (hy i).sub ((hx i).comp (hg.comp hk))
  exact ((hr.comp hk).neg.lt hh).and (hh.lt (hr.comp hk))

variable {a : ∀ p : Point W, Fin (m p + 1) → Space d}

theorem Grid.inj (hm : Index m) (ha : Grid a) :
    Test (fun p => Function.Injective (a p)) := by
  refine (Test.all_fin hm (P := fun p i => ∀ j, a p i = a p j → i = j) ?_).of_iff
    (fun _ => ⟨fun h _ _ => h _ _, fun h _ _ => @h _ _⟩)
  intro V f hf i hi
  apply Test.all_fin (hm.comp hf)
  intro U g hg j hj
  have hv := (hi.comp hg).cast.eq hj.cast
  have hx := (ha.comp (hf.comp hg)).get (fun p => i (g p)) (hi.comp hg)
  have hy := (ha.comp (hf.comp hg)).get j hj
  refine (hx.eq hy).imp (hv.of_iff ?_)
  intro p
  simp [Fin.ext_iff]

theorem query_region (hm : Index m) (ha : Grid a) : Query (fun p => region (a p)) := by
  intro V f hf x hx
  change Test (fun p => ∀ i, normal (a (f p) i) (x p) ≤ 1)
  apply Test.all_fin (hm.comp hf)
  intro U g hg i hi
  exact (((ha.comp (hf.comp hg)).get i hi).normal (hx.comp hg)).le .one

theorem query_panel (hm : Index m) (ha : Grid a) (i : ∀ p : Point W, Fin (m p + 1))
    (hi : Index (fun p => (i p).val)) : Query (fun p => panel (a p) (i p)) := by
  intro V f hf x hx
  exact (query_region hm ha hf x hx).and ((((ha.get i hi).comp hf).normal hx).eq .one)

theorem Query.drop {S : Point W → Set (Space (d + 1))} (hs : Query S) (j : Fin (d + 1)) :
    Query (fun p => dropAxis j '' S p) := by
  intro V f hf x hx
  apply Test.existsCoords
  intro U g hg y hy
  refine (hs (hf.comp hg) y hy).and ?_
  exact Coordinates.eq (x := fun p => dropAxis j (y p)) (fun i => hy (j.succAbove i))
    (hx.comp hg)

end Papers.HeineShephard.PolytopeSearch

end
