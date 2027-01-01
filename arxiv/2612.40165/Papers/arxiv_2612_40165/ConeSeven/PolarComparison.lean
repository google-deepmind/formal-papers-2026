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

public import Papers.arxiv_2612_40165.ConeSeven.PolarFaces
public import Papers.arxiv_2612_40165.ConeSeven.Coordinates

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Comparing the two indexing conventions

The polar counts its faces by dimension. A face of codimension `k` in the
polar corresponds to a simplex with `k` vertices in the original polytope.
This reverses the order of the coefficient transform as well.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n d : ℕ} {P : ConvexPolytope n}

/-- Real-valued counts of actual geometric faces. -/
def realFaces (P : ConvexPolytope n) (i : ℕ) : ℝ := faceNumber P i

namespace Polar.Chart

variable (D : Chart P d)

/-- Coefficient transform of the polar face numbers. The use of integer
coefficients makes the comparison with the simple-polytope theorem direct. -/
theorem simplexH_eq_sum (hd : P.dim = d) (hp : IsSimplicial P)
    (f : ℕ → ℤ)
    (hf : ∀ j ≤ d, f j = (D.nerve.filter (fun s => s.card = d - j)).card)
    {i : ℕ} (hi : i ≤ d) :
    simplexH d (realFaces P) i =
      ((∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - i + j) *
        (j.choose (d - i) : ℤ) * f j : ℤ) : ℝ) := by
  rw [Int.cast_sum, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  let g (k : ℕ) : ℝ := (((-1 : ℤ) ^ (d - i + (d - k)) *
    ((d - k).choose (d - i) : ℤ) * f (d - k) : ℤ) : ℝ)
  have hz : ∀ k ∈ Finset.range (d + 1), k ∉ Finset.range (i + 1) → g k = 0 := by
    intro k hk h
    rw [Finset.mem_range] at hk h
    have hc : d - k < d - i := by omega
    simp [g, Nat.choose_eq_zero_of_lt hc]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi)) hz]
  unfold simplexH
  refine Finset.sum_congr rfl fun k hk => ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkd := hki.trans hi
  have he : (f (d - k) : ℝ) = if k = 0 then 1 else realFaces P (k - 1) := by
    rw [hf _ (Nat.sub_le _ _), Nat.sub_sub_self hkd]
    cases k with
    | zero => rw [D.nerve_zero]; simp
    | succ k =>
      rw [D.nerve_succ hp (show k < P.dim by omega)]
      simp [realFaces]
  have hsign : (-1 : ℝ) ^ (d - i + (d - k)) = (-1 : ℝ) ^ (i - k) := by
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (i - k),
      show (d - i + (d - k)) % 2 = (i - k) % 2 by omega]
  have hc : (d - k).choose (d - i) = (d - k).choose (i - k) :=
    Nat.choose_symm_of_eq_add (by omega)
  simp only [g, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    he, hc, hsign]
  ring

end Polar.Chart

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
