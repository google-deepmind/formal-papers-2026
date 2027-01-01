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

public import Papers.HeineShephard.Reduction.SeriesEquation
public import Papers.HeineShephard.Reduction.Radix.SlopeRange

/-!
# Signed segment sums in §6.4

The six formal sums in (6.8) are represented by differences of convex bodies.
Both parts satisfy (6.11). A linear identity of the support functions passes
to mixed areas by moving negative terms to the other side.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix
open VolumePolynomials VolumePolynomials.BodySupport
open MixedVolume MixedVolume.IndexedSeries MixedVolume.SeriesSupport
namespace Virtual

/-- Virtual planar body represented as a formal difference of two convex bodies. -/
structure V where
  /-- Positive body in the chosen formal difference. -/
  P : K2
  /-- Body subtracted in the chosen formal difference. -/
  N : K2

/-- Difference of the directional breadths of the two representatives. -/
def breadth (X : V) (l : L2) := Arithmetic.breadth X.P l - Arithmetic.breadth X.N l

/-- Signed vertical breadth of the virtual body. -/
def ht (X : V) := breadth X yAxis

/-- Bilinear extension of twice mixed area to formal differences of bodies. -/
def polar (X Y : V) : ℝ :=
  (Arithmetic.polar X.P Y.P - Arithmetic.polar X.N Y.P) -
    (Arithmetic.polar X.P Y.N - Arithmetic.polar X.N Y.N)

theorem ht_sub (X : V) : ht X = Arithmetic.ht X.P - Arithmetic.ht X.N := rfl

theorem polar_comm (X Y : V) : polar X Y = polar Y X := by
  unfold polar
  rw [Arithmetic.polar_comm X.P Y.P, Arithmetic.polar_comm X.N Y.P,
    Arithmetic.polar_comm X.P Y.N, Arithmetic.polar_comm X.N Y.N]
  ring

end Virtual

open Virtual (V)
open scoped Pointwise

/-- Difference of the two support functions. -/
def linearSupport (X : V) (l : L2) := support X.P l - support X.N l

/-- Each representative lies in the prescribed slope range. -/
def Both (X : V) := InRange X.P ∧ InRange X.N

/-- A digit acts on both parts of the difference. -/
def image (a : Digit) (X : V) : V := ⟨mapBody (R a) X.P, mapBody (R a) X.N⟩

/-- The vertical generating segment with one endpoint at the origin. -/
def seed : V := ⟨translateBody ((1/2:ℝ) • ((0,1) : P2)) (bar (0,1)), 0⟩

theorem seed_support (l : L2) : linearSupport seed l = max (l (0, 1)) 0 := by
  rw [linearSupport, seed]
  simp only [support_translate, map_smul, smul_eq_mul, support_bar,
    SeriesSupport.support_zero, sub_zero]
  rcases le_total (l (0,1)) 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]
    ring
  · rw [max_eq_left h, abs_of_nonneg h]
    ring

private theorem positive {m : Word → ℝ} (hm : Summable fun w => |m w|) (hp : ∀ w, 0 ≤ m w) :
    ∃ K : K2, InRange K ∧ ∀ l, support K l = signed m l := by
  let g (w : Word) := m w • dir w.val
  have hg : Summable fun w => ‖g w‖ := by
    simpa only [g, norm_smul, Real.norm_eq_abs, dir_norm, mul_one] using hm
  let K := translateBody ((1/2:ℝ) • ∑' w, g w) (segmentSeriesBody g hg)
  have he (l) : support K l = signed m l := by
    have hl := summable_abs_image l _ hg
    rw [show K = _ from rfl, support_translate, map_smul, smul_eq_mul, l.map_tsum hg.of_norm,
      support_series, ← mul_add, ← hl.of_abs.tsum_add hl, ← tsum_mul_left, signed]
    apply tsum_congr
    intro w
    unfold g
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (hp w)]
    rcases le_total (l (dir w.val)) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
  refine ⟨K, ?_, he⟩
  have hb (l : L2) (hl : ∀ w, 0 ≤ l (dir w)) :
      HasSum (fun w : Word => m w * l (dir w.val)) (breadth K l) := by
    rw [breadth, he, he]
    apply ((term_sum hm l).hasSum.add (term_sum hm (-l)).hasSum).congr_fun
    intro w
    simp [max_eq_left (hl w.val), max_eq_right (neg_nonpos.mpr (hl w.val))]
  have hh := hb xAxis (fun w => (slope_bounds w).1)
  have hv := hb (yAxis - xAxis) (fun w => sub_nonneg.mpr (slope_bounds w).2.le)
  refine (hh.add hv).unique ?_
  apply (hb yAxis (fun _ => zero_le_one)).congr_fun
  intro w
  simp [dir]
  ring

theorem represented {m : Word → ℝ} (hm : Summable fun w => |m w|) :
    ∃ X : V, Both X ∧ ∀ l, linearSupport X l = signed m l := by
  let p := fun w => max (m w) 0
  let q := fun w => max (-m w) 0
  have hp (w) : 0 ≤ p w := le_max_right _ _
  have hq (w) : 0 ≤ q w := le_max_right _ _
  have hs : Summable (fun w => |p w|) :=
    .of_nonneg_of_le (fun _ => abs_nonneg _) (fun w => by
      rw [abs_of_nonneg (hp w)]
      exact max_le (le_abs_self _) (abs_nonneg _)) hm
  have ht : Summable (fun w => |q w|) :=
    .of_nonneg_of_le (fun _ => abs_nonneg _) (fun w => by
      rw [abs_of_nonneg (hq w)]
      exact max_le (neg_le_abs _) (abs_nonneg _)) hm
  obtain ⟨P, hP, hP'⟩ := positive hs hp
  obtain ⟨N, hN, hN'⟩ := positive ht hq
  refine ⟨⟨P,N⟩, ⟨hP,hN⟩, fun l => ?_⟩
  change support P l - support N l = signed m l
  rw [hP', hN', signed, signed, ← (term_sum hs l).tsum_sub (term_sum ht l), signed]
  apply tsum_congr
  intro w
  rw [← sub_mul]
  congr 1
  unfold p q
  exact max_zero_sub_max_neg_zero_eq_self _

variable (U V' : Tiles)

/-- The six virtual bodies in (6.8), with both parts in the slope range. -/
def K (i : Fin 6) : V := Classical.choose (represented (weight_sum U V' i))

theorem K_range (i : Fin 6) : Both (K U V' i) :=
  (Classical.choose_spec (represented (weight_sum U V' i))).1

theorem K_support (i : Fin 6) (l : L2) : linearSupport (K U V' i) l = signed (weight U V' i) l :=
  (Classical.choose_spec (represented (weight_sum U V' i))).2 l

private def mix (r : ℝ) (X : V) : K2 := max r 0 • X.P + max (-r) 0 • X.N

private theorem exchange (r u v : ℝ) :
    max r 0 * u + max (-r) 0 * v - (max (-r) 0 * u + max (- -r) 0 * v) =
      r * (u - v) := by
  have h := max_zero_sub_max_neg_zero_eq_self r
  rw [neg_neg]
  linear_combination (u - v) * h

private theorem transfer {ι : Type} [Fintype ι] (Z : V) (X : ι → V) (c : ι → ℝ)
    (h : ∀ l, linearSupport Z l = ∑ i, c i * linearSupport (X i) l) (Y : V) :
    Virtual.polar Z Y = ∑ i, c i * Virtual.polar (X i) Y := by
  have he : Z.P + ∑ i, mix (-c i) (X i) = Z.N + ∑ i, mix (c i) (X i) := by
    apply SeriesSupport.ext
    intro l
    rw [SeriesSupport.support_add, SeriesSupport.support_add, add_comm (support Z.N l),
      ← sub_eq_sub_iff_add_eq_add]
    simp only [SeriesSupport.support_sum, ← Finset.sum_sub_distrib, mix, SeriesSupport.support_add,
      SeriesSupport.support_smul _ _ (le_max_right _ _), exchange]
    exact h l
  have hp (A : K2) :
      polar Z.P A - polar Z.N A =
        ∑ i, c i * (polar (X i).P A - polar (X i).N A) := by
    have hh := congrArg (fun B => polar B A) he
    simp only [polar_add_left, add_comm (polar Z.N A)] at hh
    rw [← sub_eq_sub_iff_add_eq_add] at hh
    simpa only [polar_sum_left, ← Finset.sum_sub_distrib, mix, polar_add_left,
      polar_smul_left _ _ (le_max_right _ _), exchange] using hh
  simp only [Virtual.polar, hp, ← Finset.sum_sub_distrib, mul_sub]

/-- Entry of r times the indicated transition matrix. -/
def coeff (a : Digit) (i j : Fin 6) : ℝ :=
  (r U V' : ℝ) * (Binary.transition (U a) (V' a) i j : ℝ)

theorem K_equation (j : Fin 6) (l : L2) :
    linearSupport (K U V' j) l = (q U V' j : ℝ) * linearSupport seed l +
      ∑ a, ∑ i, coeff U V' a j i * linearSupport (image a (K U V' i)) l := by
  have he (a i) : linearSupport (image a (K U V' i)) l =
      signed (weight U V' i) (l.comp (R a)) := by
    rw [← K_support]
    simp [linearSupport, image, support_map]
  simp only [he, K_support, seed_support, coeff, mul_assoc]
  simpa only [Finset.mul_sum] using equation U V' j l

/-- Equation (6.9) paired with an arbitrary virtual body. -/
theorem K_polar (j : Fin 6) (Y : V) :
    Virtual.polar (K U V' j) Y = (q U V' j : ℝ) * Virtual.polar seed Y +
      ∑ a, ∑ i, coeff U V' a j i * Virtual.polar (image a (K U V' i)) Y := by
  let X : Option (Digit × Fin 6) → V
    | none => seed
    | some p => image p.1 (K U V' p.2)
  let c : Option (Digit × Fin 6) → ℝ
    | none => (q U V' j : ℝ)
    | some p => coeff U V' p.1 j p.2
  have h (l : L2) :
      linearSupport (K U V' j) l = ∑ i, c i * linearSupport (X i) l := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    exact K_equation U V' j l
  simpa only [Fintype.sum_option, Fintype.sum_prod_type, X, c] using transfer _ X c h Y

end Papers.HeineShephard.Arithmetic.Radix

end
