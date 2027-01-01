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

public import Papers.HeineShephard.Reduction.Radix.Rationals

/-!
# The cubic (6.13) and its positive-area reference state

The entries of `Diagram.table` are the third derivatives of the cubic.
The two six-element blocks give independent arguments even for a diagonal
entry of a mixed-area matrix.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix

open VolumePolynomials VolumePolynomials.BodySupport
open MixedVolume MixedVolume.SeriesSupport
open scoped Pointwise

/-- An allowed tail of a match starts with a nonzero digit or is empty. -/
def Match (U V : Tiles) : Prop :=
  ∃ w : Digits, w.head? ≠ some 0 ∧
    U 1 ++ Machines.spell U w = V 1 ++ Machines.spell V w

/-- The two groups of six labels and the five reference labels. -/
abbrev coordinates : Fin 17 ≃ Label (Fin 6) Digit :=
  (Fintype.equivFinOfCardEq (by rw [Label.card]; simp [Digit])).symm

variable (U V : Tiles)

/-- Table parameters for (6.13), with the four reference vectors (-a,-4,1). -/
def target : Diagram (Fin 6) Digit ℝ where
  q := 4
  label a := a.val
  height := height U V
  mix := gram U V
  breadth := breadthAt U V
  cross i a j := cross U V a i j

/-- The ordinary coefficients of (6.13). -/
def T : Coefficients 17 3 := cubic coordinates (target U V).table

theorem symmetric (i j : Fin 6) : (target U V).mix i j = (target U V).mix j i :=
  Virtual.polar_comm _ _

theorem squarefree : SquarefreeAt (coordinates.symm .I) (T U V) :=
  Diagram.squarefree (symmetric U V) coordinates

theorem normal_eq (a : Digit) : detDir (-(a.val : ℝ), 1-4) = normal a := by
  apply ContinuousLinearMap.ext
  intro x
  simp
  ring

private theorem represents (i : Fin 6) {Z : K2}
    (h : ∀ l, signed (weight U V i) l = support Z l) :
    (K U V i).P = Z + (K U V i).N := by
  apply SeriesSupport.ext
  intro l
  rw [SeriesSupport.support_add]
  exact sub_eq_iff_eq_add.mp ((K_support U V i l).trans (h l))

private theorem coincides {X Y : Virtual.V} {A B : K2}
    (h : X.P = A + X.N) (k : Y.P = B + Y.N) :
    Virtual.polar X Y = polar A B := by
  simp only [Virtual.polar, h, k, polar_add_left, polar_add_right]
  ring

theorem positive_area : 0 < (target U V).mix 0 0 := by
  obtain ⟨hp, h⟩ := first_five U V 0 (by decide)
  have he := represents U V 0 h
  change 0 < gram U V 0 0
  rw [gram, coincides he he, polar_self]
  positivity

theorem positive_height : 0 < (target U V).height 0 := by
  have he := represents U V 0 (first_five U V 0 (by decide)).2
  have hs : Summable (weight U V 0) := (weight_sum U V 0).of_abs
  let w : Word := ⟨[], by simp [Normal]⟩
  have hp := hs.tsum_pos (fun u => (weight_pos U V 0 (by decide) u).le)
    w (weight_pos U V 0 (by decide) w)
  change 0 < Virtual.ht (K U V 0)
  rw [Virtual.ht_sub, he, ht_add, add_sub_cancel_right, ht, breadth,
    ← (first_five U V 0 (by decide)).2, ← (first_five U V 0 (by decide)).2]
  simpa [signed, dir] using hp

theorem data_of_no_match (h : ¬ Match U V) : (target U V).Data (body U V) := by
  have hn (i w) : 0 ≤ weight U V i w := by
    by_cases hi : i < 5
    · exact (weight_pos U V i hi w).le
    have he : i = 5 := by omega
    subst i
    apply Rat.cast_nonneg.mpr
    exact not_lt.mp fun hh => h ⟨w.val.reverse, w.property, (mass_last U V _).mp hh⟩
  have he (i) := represents U V i (signed_eq U V i (hn i))
  refine ⟨fun i => ?_, fun i j => coincides (he i) (he j), fun a i => ?_, fun i a j => ?_⟩
  · change Virtual.ht (K U V i) = _
    rw [Virtual.ht_sub, he, ht_add, add_sub_cancel_right]
  · change width a (K U V i) = breadth (body U V i) (detDir (-(a.val : ℝ), 1-4))
    rw [normal_eq, width, Virtual.breadth, he, breadth_add, add_sub_cancel_right]
  · change Virtual.polar (K U V i) (image a (K U V j)) =
      polar (body U V i) (mapBody (R a) (body U V j))
    apply coincides (he i)
    simp only [image, he, mapBody_add]

theorem realizable_of_no_match (h : ¬ Match U V) : T U V ∈ VolumeLocus 17 3 :=
  Diagram.data_locus coordinates (show (1:ℝ) ≤ 4 by norm_num) (data_of_no_match U V h)

end Papers.HeineShephard.Arithmetic.Radix

end
