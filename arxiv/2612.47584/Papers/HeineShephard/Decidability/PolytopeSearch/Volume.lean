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

public import Papers.HeineShephard.Decidability.PolytopeSearch.Queries

/-!
# Ordered-field tests for the volume certificates

The dimension decreases at each recursive call. In a fixed dimension the
bound remains an input to the formula generator, including in all the
recursive calls.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.PolytopeSearch
open VolumePolynomials Set
open scoped Pointwise

variable {W : Context} {d : ℕ} {m : Point W → ℕ} {S : Point W → Set (Space d)}
    {y : Point W → ℝ}

/-- The volume certificate is a uniform test in all its discrete and real inputs. -/
theorem Test.cert (hm : Index m) (hs : Query S) (hy : Scalar y) :
    Test (fun p => Cert (m p) (S p) (y p)) := by
  induction d generalizing W with
  | zero =>
    simp only [Cert]
    exact hy.eq .one
  | succ d ih =>
    simp only [Cert]
    refine (hs.flat.and (hy.eq .zero)).or ?_
    apply Test.exists_le hm
    intro V f hf t ht
    apply Test.existsCoords
    intro U g hg b hb
    apply Test.existsGrid (ht.comp hg).succ
    intro B k hk a ha
    apply Test.existsBlock ((ht.comp hg).comp hk).succ
    intro C l hl c hc
    have hu := hk.comp hl
    have hv := hg.comp hu
    have hw := hf.comp hv
    have ht' := ht.comp hv
    have ha' := ha.comp hl
    have hsum : Scalar (fun p => ∑ i, c p i) := by
      apply Scalar.sum_fin ht'
      intro _ _ hr
      exact hc hr
    have hs' : Query (fun p => S (f (g (k (l p))))) := hs.comp hw
    have hst : Query (fun p => {b (k (l p))} + S (f (g (k (l p))))) :=
      hs'.translate (hb.comp hu)
    refine (hst.eq (query_region ht' ha')).and
      ((Grid.inj ht' ha').and (((hy.comp hw).eq hsum).and ?_))
    apply Test.all_fin ht'
    intro D r hr i hi
    have hp : Query (fun p => panel (a (l (r p))) (i p)) :=
      query_panel (ht'.comp hr) (ha'.comp hr) i hi
    have hc' := hc hr i hi
    refine hp.nonempty.and (Test.ex ?_)
    intro j
    have hj := ha j (hl.comp hr) i hi
    have hq : Query (fun p => dropAxis j '' panel (a (l (r p))) (i p)) := hp.drop j
    have hm' := hm.comp (hw.comp hr)
    refine (hj.eq .zero).not.and ?_
    have h₁ := ih (S := fun p => dropAxis j '' panel (a (l (r p))) (i p)) hm' hq
      (((Scalar.nat (d + 1)).mul hj).mul hc')
    have h₂ := ih (S := fun p => dropAxis j '' panel (a (l (r p))) (i p)) hm' hq
      (((Scalar.nat (d + 1)).mul hj.neg).mul hc')
    refine (((Scalar.zero.le hj).and h₁).or ((hj.lt .zero).and h₂)).of_iff ?_
    intro p
    rcases le_or_gt 0 (a (l (r p)) (i p) j) with he | he
    · simp [he, he.not_gt, abs_of_nonneg he]
    · simp [he, he.not_ge, abs_of_neg he]

end Papers.HeineShephard.PolytopeSearch

end
