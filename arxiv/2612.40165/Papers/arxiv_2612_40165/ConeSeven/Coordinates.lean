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

public import Papers.arxiv_2612_40165.ConeSeven.ClosedCone

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Adin's long cubical coordinates

For a `d`-polytope the boundary has dimension `d - 1`. Its short
`h`-numbers are coefficients of the cubical transform of the face numbers.
The constant entry of the long vector is `2^(d-1)`. The first three
differences of the long vector are retained, omitting the constant term.

The indexing in `simplexH` makes the empty face of a link contribute 1.
-/

noncomputable section

namespace Cubical.ConeSeven

/-- Coefficients of `∑ fₖ (2t)ᵏ (1-t)^(d-1-k)` in degrees below `d`. -/
def shortH (d : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (i + 1), 2 ^ k * f k * (-1) ^ (i - k) *
    ((d - 1 - k).choose (i - k) : ℝ)

/-- The long cubical numbers, from the relation `hⱼ + hⱼ₊₁ = shortH j`. -/
def longH (d : ℕ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2 ^ (d - 1)
  | j + 1 => shortH d f j - longH d f j

/-- Consecutive differences of the long cubical numbers, indexed from one. -/
def longG (d : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ := longH d f j - longH d f (j - 1)

/-- The `h`-numbers of a simplicial `D`-polytope. -/
def simplexH (D : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (i + 1), (if k = 0 then 1 else f (k - 1)) * (-1) ^ (i - k) *
    ((D - k).choose (i - k) : ℝ)

/-- The second long difference in arbitrary positive dimension. -/
theorem longG_two {d : ℕ} (f : ℕ → ℝ) (hd : 1 ≤ d) :
    longG d f 2 = 2 * f 1 + 2 ^ d - ((d : ℝ) + 1) * f 0 := by
  have hp : (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  simp [longG, longH, shortH, Finset.sum_range_succ, Nat.cast_sub hd, hp]
  ring

/-- The geometric cone uses precisely these three entries. -/
def triple (f : ℕ → ℝ) : Triple := fun i => longG 7 f (i.val + 1)

@[simp] theorem triple_first (f : ℕ → ℝ) : triple f 0 = f 0 - 128 := by
  change longG 7 f 1 = _
  norm_num [longG, longH, shortH, Finset.sum_range_succ]
  ring

@[simp] theorem triple_second (f : ℕ → ℝ) :
    triple f 1 = 2 * f 1 - 8 * f 0 + 128 := by
  change longG 7 f 2 = _
  norm_num [longG, longH, shortH, Finset.sum_range_succ]
  ring

@[simp] theorem triple_third (f : ℕ → ℝ) :
    triple f 2 = 4 * f 2 - 14 * f 1 + 29 * f 0 - 128 := by
  change longG 7 f 3 = _
  norm_num [longG, longH, shortH, Finset.sum_range_succ, Nat.choose]
  ring

/-- This particular simplicial difference is the middle one in dimension six. -/
theorem simplex_middle (f : ℕ → ℝ) :
    simplexH 6 f 3 - simplexH 6 f 2 = f 2 - 5 * f 1 + 15 * f 0 - 35 := by
  norm_num [simplexH, Finset.sum_range_succ, Nat.choose]
  ring

/-- Hetyei's identity follows by summing incidences before applying the
binomial transform. The `k = 0` term counts vertices (empty faces of links). -/
theorem sum_simplexH {V : Type*} [Fintype V] {d : ℕ} (f : ℕ → ℝ) (a : V → ℕ → ℝ)
    (hzero : f 0 = Fintype.card V) (i : ℕ)
    (hinc : ∀ k, 1 ≤ k → k ≤ i → ∑ v, a v (k - 1) = 2 ^ k * f k) :
    ∑ v, simplexH (d - 1) (a v) i = shortH d f i := by
  unfold simplexH shortH
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  by_cases h : k = 0
  · subst k
    simp [hzero]
  simp only [ite_eq_right h, hinc k (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Subtracting successive short equations gives the link identity on
page 16, equation (5.3), written without a predecessor at zero. -/
theorem consecutive_short (d : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    shortH d f (j + 1) - shortH d f j =
      longG d f (j + 1) + longG d f (j + 2) := by
  simp only [longG, show j + 2 - 1 = j + 1 by omega, Nat.add_sub_cancel, longH]
  ring

/-- Cubical Dehn–Sommerville at the middle in dimension seven. The Euler
equation is needed in addition to the three symmetries of the short vector. -/
theorem middle_seven (f : ℕ → ℝ)
    (he : f 0 - f 1 + f 2 - f 3 + f 4 - f 5 + f 6 = 2)
    (h06 : shortH 7 f 6 = shortH 7 f 0) (h15 : shortH 7 f 5 = shortH 7 f 1)
    (h24 : shortH 7 f 4 = shortH 7 f 2) :
    longH 7 f 4 = longH 7 f 3 := by
  norm_num [longH, shortH, Finset.sum_range_succ, Nat.choose] at h06 h15 h24 ⊢
  linarith

/-- In dimension six the same computation only gives a tautology. -/
theorem middle_six (f : ℕ → ℝ) (h : shortH 6 f 3 = shortH 6 f 2) :
    longH 6 f 4 = longH 6 f 2 ∧ longG 6 f 3 + longG 6 f 4 = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [longH, h]
    ring
  · rw [← consecutive_short 6 f 2, h, sub_self]

/-- Klee's reduction in dimension seven. -/
theorem third_eq_short_difference (f : ℕ → ℝ) (h : longH 7 f 4 = longH 7 f 3) :
    triple f 2 = shortH 7 f 3 - shortH 7 f 2 := by
  rw [consecutive_short 7 f 2]
  change longG 7 f 3 = longG 7 f 3 + (longH 7 f 4 - longH 7 f 3)
  rw [h, sub_self, add_zero]

end Cubical.ConeSeven

end
end Papers.arxiv_2612_40165
