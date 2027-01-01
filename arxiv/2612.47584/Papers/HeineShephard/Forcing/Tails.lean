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

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Papers.HeineShephard.Forcing.RoundMass

/-!
# The two discrete sums in (6.2) for arbitrary integer slope laws

The distance between two sites counts the cuts separating them. Summing
over ordered pairs first or over cuts first gives the two expressions for
the area. The diagonal pairs give the sum of squared drops. Both formulas
allow unbounded support in either direction.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open Shear

/-- The probability of a rounded slope at least j. -/
def tail (p : ℤ → ℝ) (j : ℤ) := ∑' i : ℤ, if j ≤ i then p i else 0

/-- Area statistic of a lattice law. -/
def areaSum (p : ℤ → ℝ) := ∑' j, tail p j * (1 - tail p j)

/-- Collision statistic of a lattice law, using the drop starting at j. -/
def dropSum (p : ℤ → ℝ) := ∑' j, (tail p j - tail p (j + 1))^2 / 2

variable {p : ℤ → ℝ} {a b : ℝ}

private theorem tail_sum (hm : HasSum p 1) (j : ℤ) :
    HasSum (fun i => if j ≤ i then p i else 0) (tail p j) := by
  have he : {i | j ≤ i}.indicator p = fun i => if j ≤ i then p i else 0 := by
    funext i
    simp [_root_.Set.indicator]
  rw [← he, tail, ← he]
  exact (hm.summable.indicator _).hasSum

theorem tail_drop (hm : HasSum p 1) (j : ℤ) : tail p j - tail p (j + 1) = p j := by
  refine ((tail_sum hm j).sub (tail_sum hm (j+1))).unique ?_
  apply (hasSum_ite_eq j (p j)).congr_fun
  intro i
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.ne, h.not_ge, show ¬ j+1 ≤ i by omega]
  · simp
  · simp [h.ne', h.le, show j+1 ≤ i by omega]

theorem drop_sum (h : IntegerValue 0 p b) :
    HasSum (fun j => (tail p j - tail p (j+1))^2 / 2) b := by
  apply h.value.prod_fiberwise
  intro i
  rw [tail_drop h.mass]
  apply (hasSum_ite_eq i (p i ^ 2 / 2)).congr_fun
  intro j
  by_cases he : i = j <;> simp [integerTerm, he, eq_comm, sq]

private def cutPair (p : ℤ → ℝ) (x : ℤ × ℤ) (j : ℤ) :=
  (if x.1 < j then p x.1 else 0) * (if j ≤ x.2 then p x.2 else 0)

private def separatedPair (p : ℤ → ℝ) (y : (ℤ × ℤ) × ℤ) :=
  (cutPair p y.1 y.2 + cutPair p y.1.swap y.2) / 2

private theorem cutPair_sum (p : ℤ → ℝ) (i j : ℤ) :
    HasSum (cutPair p (i,j)) (p i * p j * (j-i).toNat) := by
  have he : (∑ k ∈ Finset.Ioc i j, cutPair p (i,j) k) = p i * p j * (j-i).toNat := by
    rw [Finset.sum_congr rfl (g := fun _ => p i * p j)
      (fun k hk => by simp [cutPair, (Finset.mem_Ioc.mp hk).1, (Finset.mem_Ioc.mp hk).2])]
    simp [Int.card_Ioc, mul_comm]
  rw [← he]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  simp only [Finset.mem_Ioc, not_and] at hk
  by_cases h : i < k
  · simp [cutPair, hk h]
  · simp [cutPair, h]

private theorem across_sites (p : ℤ → ℝ) (x : ℤ × ℤ) :
    HasSum (fun j => separatedPair p (x,j)) (integerTerm 1 p x - integerTerm 0 p x) := by
  rcases x with ⟨i,j⟩
  have he : ((j-i).toNat : ℝ) + (i-j).toNat = |(i:ℝ) - j| := by
    rcases le_total i j with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      have h₀ : (i-j).toNat = 0 := by omega
      rw [h₀, Nat.cast_zero, add_zero, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
        Int.cast_sub]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      have h₀ : (j-i).toNat = 0 := by omega
      rw [h₀, Nat.cast_zero, zero_add, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
        Int.cast_sub]
  have hs := ((cutPair_sum p i j).add (cutPair_sum p j i)).div_const 2
  convert hs using 1
  · rfl
  simp only [integerTerm, ← he]
  ring

private theorem across_cuts (h : IntegerValue 0 p b) (j : ℤ) :
    HasSum (fun x => separatedPair p (x,j)) (tail p j * (1 - tail p j)) := by
  have hl : HasSum (fun i => if i < j then p i else 0) (1 - tail p j) := by
    apply (h.mass.sub (tail_sum h.mass j)).congr_fun
    intro i
    by_cases he : i < j <;> simp [he, show (j ≤ i) = (¬ i < j) by simp]
  have hr := tail_sum h.mass j
  have hs : HasSum (fun x => cutPair p x j) ((1 - tail p j) * tail p j) :=
    hl.mul hr (hl.summable.mul_of_nonneg hr.summable
      (fun i => by dsimp only; split <;> simp [h.nonneg])
      (fun i => by dsimp only; split <;> simp [h.nonneg]))
  have ht := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr hs
  convert (hs.add ht).div_const 2 using 1
  · rfl
  ring

theorem area_sum (h₀ : IntegerValue 0 p b) (h₁ : IntegerValue 1 p a) :
    HasSum (fun j => tail p j * (1 - tail p j)) (a - b) := by
  have hn (x : ℤ × ℤ) (j : ℤ) : 0 ≤ cutPair p x j := by
    unfold cutPair
    apply mul_nonneg <;> split <;> simp [h₀.nonneg]
  have hs : Summable (separatedPair p) := by
    refine (summable_prod_of_nonneg (f := separatedPair p) (fun y =>
      div_nonneg (add_nonneg (hn y.1 y.2) (hn y.1.swap y.2)) (by norm_num))).mpr
      ⟨fun x => (across_sites p x).summable, ?_⟩
    simp_rw [fun x => (across_sites p x).tsum_eq]
    exact (h₁.value.sub h₀.value).summable
  have he := (hs.hasSum.prod_fiberwise (across_sites p)).unique (h₁.value.sub h₀.value)
  rw [← he]
  exact ((Equiv.prodComm ℤ (ℤ × ℤ)).hasSum_iff.mpr hs.hasSum).prod_fiberwise (across_cuts h₀)

end Papers.HeineShephard.Arithmetic.Forcing

end
