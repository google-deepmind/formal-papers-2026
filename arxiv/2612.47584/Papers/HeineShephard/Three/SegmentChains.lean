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

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.HeineShephard.Three.Closure
public import Papers.HeineShephard.Three.OneChain

/-!
# Common segment directions and one chain

A shear makes the generators nonvertical. Ordering them by slope expresses
the absolute determinant as a product of two horizontal lengths and a slope
difference. The cut formula for a track then gives the one-chain energy.
Conversely each track is realized by segments with those slopes.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory
namespace Papers.HeineShephard.Planar

open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarCorner

variable {n k l : ℕ} {B : Mat n}

namespace SegmentDirections

theorem zero : SegmentDirections (0 : Mat n) k := by
  refine ⟨0, 0, fun _ _ => le_rfl, ?_⟩
  ext i j
  erw [gram_apply, pairing_sum]
  simp

theorem mono (h : SegmentDirections B k) (hle : k ≤ l) : SegmentDirections B l := by
  induction hle with
  | refl => exact h
  | step _ ih =>
    obtain ⟨u, V, hv, rfl⟩ := ih
    refine ⟨Fin.cons 0 u, Matrix.of (fun i => Fin.cons 0 (V i)), ?_, ?_⟩
    · intro i j
      cases j using Fin.cases
      · exact le_rfl
      · exact hv _ _
    · ext i j
      erw [gram_apply, gram_apply, pairing_sum, pairing_sum]
      simp [Fin.sum_univ_succ, mixedMatrix_apply]

private theorem shear_slopes (u : Fin (k + 1) → Point) :
    ∃ (x r : Vec (k + 1)), (∀ a, 0 ≤ x a) ∧
      ∀ a b, |determinant (u a) (u b)| = x a * x b * |r a - r b| := by
  obtain ⟨s, hs⟩ := generic_shear (n := 1) (r := fun _ => k + 1) (fun _ => u)
  let v (a : Fin (k + 1)) := frame (1, 0) (s, 1) (u a)
  let r (a : Fin (k + 1)) := (v a).2 / (v a).1
  have hy (a) : (v a).1 * r a = (v a).2 := by
    by_cases h : (v a).1 = 0
    · have he : v a = 0 := hs 0 a h
      rw [he, Prod.fst_zero, Prod.snd_zero, zero_mul]
    exact mul_div_cancel₀ _ h
  refine ⟨fun a => |(v a).1|, r, fun _ => abs_nonneg _, fun a b => ?_⟩
  have hd : determinant (u a) (u b) = determinant (v a) (v b) := by
    simp only [v, determinant, frame_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have hdet : determinant (v a) (v b) = (v a).1 * (v b).1 * (r b - r a) := by
    rw [determinant, ← hy a, ← hy b]
    ring
  rw [hd, hdet, abs_mul, abs_mul, abs_sub_comm (r b)]

private theorem track (h : SegmentDirections B k) :
    ∃ (m : Vec n) (T : Track m k), ∀ i j, 2 * B i j = T.distanceSum i j := by
  obtain ⟨u, V, hv, rfl⟩ := h
  obtain ⟨x, r, hx, hr⟩ := shear_slopes u
  let e := _root_.Tuple.sort r
  let a (s : Fin (k + 1)) (i : Fin n) := V i (e s) * x (e s)
  let m (i : Fin n) := ∑ s, a s i
  let T : Track m k := ⟨a, r ∘ e, fun s i => mul_nonneg (hv i _) (hx _), fun _ => rfl,
    _root_.Tuple.monotone_sort r⟩
  refine ⟨m, T, fun i j => ?_⟩
  erw [gram_apply, pairing_sum]
  rw [mul_sum, ← Equiv.sum_comp e]
  unfold Track.distanceSum
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum, ← Equiv.sum_comp e]
  refine sum_congr rfl fun t _ => ?_
  rw [generator_entry, hr]
  simp only [T, a, Function.comp_apply]
  ring

/-- Sorting the generator slopes and deleting zero gaps gives one ordered chain. -/
theorem chain (h : SegmentDirections B k) : ∃ l ≤ k, Nonempty (OneChain B l) := by
  obtain ⟨m, T, he⟩ := h.track
  let w (a : Fin k) := 2 * T.weight a
  refine ⟨(univ.filter (fun u => 0 < w u)).card, (card_filter_le _ _).trans (by simp),
    oneChain_of_nonnegative m T.cum w ?_ (fun u => mul_nonneg (by norm_num)
      (T.weight_nonneg u)) T.cum_box (fun _ _ h => T.cum_inc h) ?_⟩
  · intro i
    rw [← T.total]
    exact sum_nonneg fun u _ => T.nonneg u i
  · intro i j
    rw [he, Track.distanceSum_eq, mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end SegmentDirections

/-- A chain with `k` gaps gives sums of segments in at most `k + 1` directions. -/
theorem OneChain.directions (D : OneChain B k) : SegmentDirections B k := by
  obtain ⟨T, hw, hz, _⟩ := Track.ofStates D.nonneg D.z (fun u => D.w u / 2) 0
    (fun u => (half_pos (D.pos u)).le) D.box D.inc
  refine ⟨fun a => (1, T.r a), Matrix.of fun i a => T.a a i, fun i a => T.nonneg a i, ?_⟩
  ext i j
  have he : 2 * B i j = T.distanceSum i j := by
    rw [D.energy, Track.distanceSum_eq, hw, hz, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  erw [he, gram_apply, pairing_sum]
  rw [Track.distanceSum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [SegmentDirections.generator_entry, determinant]
  simp only [Matrix.of_apply, one_mul, mul_one]
  rw [abs_sub_comm (T.r a)]
  ring

theorem OneBlockGram.directions (hg : OneBlockGram B k) : SegmentDirections B k :=
  hg.chain.some.directions

theorem SegmentDirections.compress (h : SegmentDirections B k) :
    SegmentDirections B ((B.rank + 1).choose 2) := by
  by_cases hz : B = 0
  · subst B
    exact zero
  obtain ⟨_, _, ⟨D⟩⟩ := h.chain
  obtain ⟨_, hl, ⟨D'⟩⟩ := D.compress hz
  exact D'.directions.mono hl

theorem SegmentDirections.uniform (h : SegmentDirections B k) :
    SegmentDirections B ((n + 1).choose 2) := by
  have hr : B.rank ≤ n := by simpa using B.rank_le_card_width
  exact h.compress.mono (Nat.choose_le_choose 2 (Nat.add_le_add_right hr 1))

end Papers.HeineShephard.Planar

end

end
