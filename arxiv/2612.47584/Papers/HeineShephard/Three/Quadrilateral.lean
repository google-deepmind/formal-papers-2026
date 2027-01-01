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

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.FinCases
public import Papers.HeineShephard.PlanarRealization.Four

/-!
# Inscribed triangles and quadrilaterals

The triangle construction on p. 11 uses successive ray extensions in the disc.
For the auxiliary construction on pp. 12–13, use the Hopf coordinates
of a nonzero complex pair. The involution exchanging the endpoints of
a chord through an interior point is induced by a conjugate-linear map.
Four such maps compose to a complex linear endomorphism, so an eigenline
closes the cycle. At a boundary point we take the constant chord map as
in the paper. No nondegeneracy or affine independence is required.
-/

@[expose] public section

noncomputable section

open Finset Matrix
namespace Papers.HeineShephard.Planar

theorem extend_to_circle (a p : Vec 2) (hp : p ⬝ᵥ p ≤ 1) :
    ∃ q : Vec 2, q ⬝ᵥ q = 1 ∧ p ∈ segment ℝ a q := by
  by_cases he : p = a
  · subst p
    exact ⟨![1, 0], by simp [dotProduct, Fin.sum_univ_two], left_mem_segment _ _ _⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  let u := p - a
  have hu : 0 < |u i| := abs_pos.mpr (sub_ne_zero.mpr hi)
  let r := max 1 ((1 + |a i|) / |u i|)
  let f (t : ℝ) := a + t • u
  have hr : 1 ≤ r := le_max_left _ _
  have hor : 0 ≤ r := zero_le_one.trans hr
  have h₁ : f 1 ⬝ᵥ f 1 ≤ 1 := by simpa [f, u] using hp
  have h₂ : 1 ≤ f r ⬝ᵥ f r := by
    have h : 1 + |a i| ≤ |f r i| + |a i| := calc
      _ ≤ r * |u i| := (div_le_iff₀ hu).mp (le_max_right _ _)
      _ = |f r i - a i| := by simp [f, abs_mul, abs_of_nonneg hor]
      _ ≤ _ := abs_sub _ _
    have hl := le_of_add_le_add_right h
    have hi' : 1 ≤ f r i * f r i := by
      simpa only [← sq, sq_abs] using one_le_mul_of_one_le_of_one_le hl hl
    exact hi'.trans (single_le_sum (f := fun j => f r j * f r j)
      (fun j _ => mul_self_nonneg _) (mem_univ i))
  have hc : Continuous (fun t => f t ⬝ᵥ f t) := by
    unfold dotProduct f
    fun_prop
  obtain ⟨t, ht, hq⟩ := intermediate_value_Icc hr hc.continuousOn ⟨h₁, h₂⟩
  refine ⟨f t, hq, ?_⟩
  rw [segment_eq_image']
  have ht' := zero_lt_one.trans_le ht.1
  refine ⟨t⁻¹, ⟨(inv_pos.mpr ht').le, inv_le_one_of_one_le₀ ht.1⟩, ?_⟩
  simp [f, u, inv_smul_smul₀ ht'.ne']

private theorem circle_infinite : {q : Vec 2 | q ⬝ᵥ q = 1}.Infinite := by
  let u (x : ℝ) : Vec 2 := ![x, Real.sqrt (1 - x ^ 2)]
  have hu : Function.Injective u := fun _ _ he => congrFun he 0
  apply ((Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).image hu.injOn).mono
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  have hl : 0 ≤ 1 - x ^ 2 := by nlinarith
  simp [u, dotProduct, Fin.sum_univ_two, ← sq, Real.sq_sqrt hl]

/-- Every triple in the closed unit disc lies inside a triangle with three
distinct vertices on the circle. Successive ray extensions also cover the
collinear and coincident cases. -/
theorem inscribed_triangle (p : Fin 3 → Vec 2) (hp : ∀ i, p i ⬝ᵥ p i ≤ 1) :
    ∃ q : Fin 3 → Vec 2, (∀ i, q i ⬝ᵥ q i = 1) ∧
      (∀ i j, i ≠ j → 0 < 1 - q i ⬝ᵥ q j) ∧
      ∀ i, p i ∈ convexHull ℝ (Set.range q) := by
  obtain ⟨a, ha, h₀⟩ := extend_to_circle (p 1) (p 0) (hp 0)
  obtain ⟨b, hb, h₁⟩ := extend_to_circle a (p 1) (hp 1)
  obtain ⟨c, hc, h₂⟩ := extend_to_circle a (p 2) (hp 2)
  have hu : {a, b, c} ⊆ {q : Vec 2 | q ⬝ᵥ q = 1} := by
    rintro x (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hc
  have hs : ({a, b, c} : Set (Vec 2)).ncard ≤ 3 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    have h := Set.ncard_insert_le b {c}
    rw [Set.ncard_singleton] at h
    omega
  obtain ⟨S, hS, hsub, hunit, hcard⟩ :=
    circle_infinite.exists_superset_ncard_eq hu (by simp) hs
  let := hS.fintype
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = 3 by
    rwa [Set.fintypeCard_eq_ncard])).symm
  let q (i) := (e i).val
  have he (i) : q i ⬝ᵥ q i = 1 := hunit (e i).property
  refine ⟨q, he, ?_, ?_⟩
  · intro i j hij
    have hne : q i ≠ q j := fun h => hij (e.injective (Subtype.ext h))
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    have ht : 0 < (q i - q j) ⬝ᵥ (q i - q j) :=
      sum_pos' (fun _ _ => mul_self_nonneg _) ⟨k, mem_univ _,
        mul_self_pos.mpr (sub_ne_zero.mpr hk)⟩
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, he, he, dotProduct_comm (q j)] at ht
    linarith
  · have hq : S ⊆ Set.range q := fun x hx =>
      ⟨e.symm ⟨x, hx⟩, by simp [q]⟩
    have hm := hsub.trans (hq.trans (subset_convexHull ℝ _))
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at hm
    have hv := (convex_convexHull ℝ _).segment_subset hm.1 hm.2.1 h₁
    intro i
    fin_cases i
    · exact (convex_convexHull ℝ _).segment_subset hv hm.1 h₀
    · exact hv
    · exact (convex_convexHull ℝ _).segment_subset hm.1 hm.2.2 h₂

open Complex
open scoped ComplexConjugate

namespace Chords

private abbrev Pair := ℂ × ℂ

private def mass (z : Pair) : ℝ := normSq z.1 + normSq z.2

private def num (z : Pair) : Vec 3 :=
  ![2 * (z.1 * conj z.2).re, 2 * (z.1 * conj z.2).im, normSq z.1 - normSq z.2]

private def point (z : Pair) : Vec 3 := fun i => num z i / mass z

private theorem mass_pos {z : Pair} (hz : z ≠ 0) : 0 < mass z := by
  by_cases h : z.1 = 0
  · have h' : z.2 ≠ 0 := fun he => hz (Prod.ext h he)
    exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.mpr h')
  exact add_pos_of_pos_of_nonneg (normSq_pos.mpr h) (normSq_nonneg _)

private theorem unit {z : Pair} (hz : z ≠ 0) : point z ⬝ᵥ point z = 1 := by
  have he : num z ⬝ᵥ num z = mass z ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, num, mass, normSq_apply, mul_re, mul_im]
    ring
  simp only [point, dotProduct, div_mul_div_comm, ← Finset.sum_div]
  exact (div_eq_one_iff_eq (mul_pos (mass_pos hz) (mass_pos hz)).ne').mpr
    (he.trans (sq _))

private theorem scale (a : ℂ) (ha : a ≠ 0) (z : Pair) : point (a • z) = point z := by
  have hm : mass (a • z) = normSq a * mass z := by
    simp only [mass, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, normSq_mul, mul_add]
  have hn (i) : num (a • z) i = normSq a * num z i := by
    fin_cases i <;> simp [num, normSq_apply, mul_re, mul_im] <;> ring
  ext i
  rw [point, point, hn, hm, mul_div_mul_left _ _ (normSq_pos.mpr ha).ne']

private def exchange (p : Vec 3) (z : Pair) : Pair :=
  (((p 0 : ℂ) + (p 1 : ℂ) * I) * conj z.1 - (1 + (p 2 : ℂ)) * conj z.2,
    (1 - (p 2 : ℂ)) * conj z.1 - ((p 0 : ℂ) - (p 1 : ℂ) * I) * conj z.2)

private theorem exchange_add (p : Vec 3) (z w : Pair) :
    exchange p (z + w) = exchange p z + exchange p w := by
  apply Prod.ext <;> simp [exchange] <;> ring

private theorem exchange_smul (p : Vec 3) (a : ℂ) (z : Pair) :
    exchange p (a • z) = conj a • exchange p z := by
  apply Prod.ext <;> simp [exchange] <;> ring

private theorem exchange_twice (p : Vec 3) (z : Pair) :
    exchange p (exchange p z) = ((p ⬝ᵥ p - 1 : ℝ) : ℂ) • z := by
  apply Prod.ext <;> simp [exchange, dotProduct, Fin.sum_univ_three] <;> ring_nf <;>
    simp [I_sq]

/-- The two numerators give the endpoints of a chord through p after normalization. -/
private theorem chord_identity (p : Vec 3) (z : Pair) (i : Fin 3) :
    num (exchange p z) i + (1 - p ⬝ᵥ p) * num z i =
      (mass (exchange p z) + (1 - p ⬝ᵥ p) * mass z) * p i := by
  fin_cases i <;>
    simp [num, exchange, mass, normSq_apply, dotProduct, Fin.sum_univ_three, mul_re, mul_im] <;>
    ring

private def pole (p : Vec 3) : Pair := if p 2 = 1 then (0, 1) else (1, 0)

private theorem exchange_pole (p : Vec 3) : exchange p (pole p) ≠ 0 := by
  intro h
  by_cases he : p 2 = 1
  · have h₁ := congrArg Prod.fst h
    norm_num [exchange, pole, he] at h₁
  · have h₂ := congrArg Prod.snd h
    apply he
    have hh : (1 : ℂ) - (p 2 : ℂ) = 0 := by simpa [exchange, pole, he] using h₂
    exact ofReal_injective (by simpa using (sub_eq_zero.mp hh).symm)

private def chordMap (p : Vec 3) (z : Pair) : Pair :=
  exchange p (if p ⬝ᵥ p = 1 then pole p else z)

private theorem chordMap_ne (p : Vec 3) {z : Pair} (hz : z ≠ 0) : chordMap p z ≠ 0 := by
  unfold chordMap
  split
  · exact exchange_pole p
  next h =>
    intro he
    have ha : ((p ⬝ᵥ p - 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr h)
    apply smul_ne_zero ha hz
    rw [← exchange_twice, he]
    simp [exchange]

private theorem split_point {p : Vec 3} (hp : p ⬝ᵥ p ≤ 1) {z : Pair} (hz : z ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ p = t • point (chordMap p z) + (1 - t) • point z := by
  let w := chordMap p z
  let d := 1 - p ⬝ᵥ p
  let W := mass w + d * mass z
  have hw : 0 < mass w := mass_pos (chordMap_ne p hz)
  have hz' := mass_pos hz
  have hd : 0 ≤ d * mass z := mul_nonneg (sub_nonneg.mpr hp) hz'.le
  have hW : 0 < W := add_pos_of_pos_of_nonneg hw hd
  refine ⟨mass w / W, div_pos hw hW, (div_le_one hW).mpr (le_add_of_nonneg_right hd), ?_⟩
  ext i
  have he : num w i + d * num z i = W * p i := by
    by_cases h : p ⬝ᵥ p = 1
    · simpa only [w, chordMap, d, W, h, ite_true, sub_self, zero_mul] using
        chord_identity p (pole p) i
    · simpa only [w, chordMap, d, W, ite_eq_right h] using chord_identity p z i
  have hs : 1 - mass w / W = d * mass z / W := by
    rw [← div_self hW.ne', ← sub_div, show W - mass w = d * mass z from add_sub_cancel_left _ _]
  rw [hs, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  change p i = mass w / W * (num w i / mass w) + d * mass z / W * (num z i / mass z)
  calc
    _ = (num w i + d * num z i) / W := by rw [he, mul_div_cancel_left₀ _ hW.ne']
    _ = _ := by field_simp

private def cycle (p : Fin 4 → Vec 3) (z : Pair) : Pair :=
  chordMap (p 0) (chordMap (p 1) (chordMap (p 2) (chordMap (p 3) z)))

private theorem cycle_ne (p : Fin 4 → Vec 3) {z : Pair} (hz : z ≠ 0) : cycle p z ≠ 0 :=
  chordMap_ne _ (chordMap_ne _ (chordMap_ne _ (chordMap_ne _ hz)))

private theorem close (p : Fin 4 → Vec 3) : ∃ z : Pair, z ≠ 0 ∧ point (cycle p z) = point z := by
  by_cases h : ∃ i, p i ⬝ᵥ p i = 1
  · have he (z w : Pair) : cycle p z = cycle p w := by
      obtain ⟨i, hi⟩ := h
      fin_cases i
      · change p 0 ⬝ᵥ p 0 = 1 at hi
        simp [cycle, chordMap, hi]
      · change p 1 ⬝ᵥ p 1 = 1 at hi
        simp [cycle, chordMap, hi]
      · change p 2 ⬝ᵥ p 2 = 1 at hi
        simp [cycle, chordMap, hi]
      · change p 3 ⬝ᵥ p 3 = 1 at hi
        simp [cycle, chordMap, hi]
    have hn : ((1, 0) : Pair) ≠ 0 := by simp
    exact ⟨_, cycle_ne p hn, congrArg point (he _ _)⟩
  push Not at h
  let A : Module.End ℂ Pair :=
    { toFun := cycle p
      map_add' := by
        intro z w
        simp only [cycle, chordMap, ite_eq_right (h _), exchange_add]
      map_smul' := by
        intro a z
        simp only [cycle, chordMap, ite_eq_right (h _), exchange_smul, starRingEnd_self_apply,
          RingHom.id_apply] }
  obtain ⟨a, ha⟩ := A.exists_eigenvalue
  obtain ⟨z, hz⟩ := ha.exists_hasEigenvector
  have he : cycle p z = a • z := hz.apply_eq_smul
  have hn : a ≠ 0 := fun h => cycle_ne p hz.2 (by rw [he, h, zero_smul])
  exact ⟨z, hz.2, by rw [he, scale a hn]⟩

end Chords

open Chords

/-- Four points of the closed three-ball lie on successive sides of an
inscribed, possibly skew or degenerate, quadrilateral. -/
theorem inscribed_quadrilateral (p : Fin 4 → Vec 3) (hp : ∀ i, p i ⬝ᵥ p i ≤ 1) :
    ∃ (q : Fin 4 → Vec 3) (t : Vec 4), (∀ i, q i ⬝ᵥ q i = 1) ∧
      ∀ i, 0 < t i ∧ t i ≤ 1 ∧ p i = t i • q i + (1 - t i) • q (i + 1) := by
  obtain ⟨z, hz, he⟩ := close p
  have h₃ := chordMap_ne (p 3) hz
  have h₂ := chordMap_ne (p 2) h₃
  have h₁ := chordMap_ne (p 1) h₂
  let q := ![point z, point (chordMap (p 1) (chordMap (p 2) (chordMap (p 3) z))),
    point (chordMap (p 2) (chordMap (p 3) z)), point (chordMap (p 3) z)]
  have hs (i : Fin 4) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ p i = t • q i + (1 - t) • q (i + 1) := by
    fin_cases i
    · have h := split_point (hp 0) h₁
      unfold cycle at he
      rw [he] at h
      exact h
    · exact split_point (hp 1) h₂
    · exact split_point (hp 2) h₃
    · exact split_point (hp 3) hz
  choose t ht using hs
  refine ⟨q, t, fun i => ?_, ht⟩
  fin_cases i
  · exact unit hz
  · exact unit h₁
  · exact unit h₂
  · exact unit h₃

/-- The factor on page 13 is positive even when some of the points are
already on the sphere. The product equality holds for the four points
exactly when it holds for their successive chord endpoints. -/
theorem chord_expansion {d : ℕ} (p q : Fin 4 → Vec d) (t : Vec 4)
    (hq : ∀ i, q i ⬝ᵥ q i = 1)
    (h : ∀ i, 0 < t i ∧ t i ≤ 1 ∧ p i = t i • q i + (1 - t i) • q (i + 1)) :
    0 < (∏ i, t i) + ∏ i, (1 - t i) ∧
      Reflections.pf (Matrix.of fun i j => 1 - p i ⬝ᵥ p j) =
        ((∏ i, t i) + ∏ i, (1 - t i)) * Reflections.pf (Matrix.of fun i j => 1 - q i ⬝ᵥ q j) := by
  refine ⟨add_pos_of_pos_of_nonneg (prod_pos fun i _ => (h i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (h i).2.1), ?_⟩
  let L (a b : ℝ) (x y : ℝ) := a * x + b * y
  let u := fun i => 1 - t i
  let D (i j) := 1 - q i ⬝ᵥ q j
  have he (i j) : 1 - p i ⬝ᵥ p j =
      L (t i) (u i) (L (t j) (u j) (D i j) (D i (j + 1)))
        (L (t j) (u j) (D (i + 1) j) (D (i + 1) (j + 1))) := by
    simp only [L, D, u, (h _).2.2, add_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    ring
  have hd (i) : D i i = 0 := sub_eq_zero.mpr (hq i).symm
  have hc (i j) : D i j = D j i := congrArg (1 - ·) (dotProduct_comm _ _)
  change Reflections.pf _ = ((∏ i, t i) + ∏ i, u i) * Reflections.pf (Matrix.of D)
  simp only [Reflections.pf, X, Y, Z, Matrix.of_apply, he, Fin.prod_univ_four,
    show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl,
    hd, hc 1 0, hc 2 0, hc 3 0, L, mul_zero, add_zero, zero_add]
  ring

end Papers.HeineShephard.Planar

end

end
