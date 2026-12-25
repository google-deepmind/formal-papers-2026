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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Sharpness in the first neighbourhood

The opposite-corner map gives one contribution to the projection sum
per square, in addition to the contribution at the centre. Equality
forces this accounting to be exhaustive.
-/

attribute [local instance low] Classical.propDecidable

namespace Cubical.Counting

/-- Count the projection sum at one vertex. Here `m` is the degree,
`D` the dimension of the restricted motion space, `r z` the number of
common neighbours and `I` the type of incident squares. -/
theorem square_count {V I : Type*} [Fintype V] [Fintype I] {d m D : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (w : V) (r : V → ℕ) (hw : r w = m)
    (opp : I → V) (hinj : Function.Injective opp) (hne : ∀ i, opp i ≠ w)
    (hopp : ∀ i, 2 ≤ r (opp i))
    (hlink : (d - 1) * m ≤ Fintype.card I + d.choose 2)
    (hlo : 1 + d.choose 2 ≤ D)
    (hproj : D + ∑ z, (r z - 1) ≤ d * m) :
    (d - 1) * m = Fintype.card I + d.choose 2 ∧ D = 1 + d.choose 2 ∧
      D + ∑ z, (r z - 1) = d * m ∧
      ∀ z ≠ w, r z ≤ 2 ∧ (2 ≤ r z ↔ ∃ i, opp i = z) := by
  let A := Finset.univ.image opp
  have hA (z : V) : z ∈ A ↔ ∃ i, opp i = z := by simp [A]
  have hwA : w ∉ A := by
    intro h
    obtain ⟨i, hi⟩ := (hA w).mp h
    exact hne i hi
  let g (z : V) : ℕ := (if z = w then m - 1 else 0) + (if z ∈ A then 1 else 0)
  have hg (z : V) (_ : z ∈ Finset.univ) : g z ≤ r z - 1 := by
    by_cases hz : z = w
    · subst z
      simp [g, hw, hwA]
    by_cases h : z ∈ A
    · obtain ⟨i, hi⟩ := (hA z).mp h
      have hr := hopp i
      rw [hi] at hr
      simp only [g, ite_eq_right hz, ite_eq_left h]
      omega
    · simp [g, hz, h]
  have hsum : ∑ z, g z = m - 1 + Fintype.card I := by
    simp [g, Finset.sum_add_distrib, Finset.sum_boole, A, Finset.card_image_of_injective _ hinj]
  have hle := Finset.sum_le_sum hg
  have hdm : d * m = (d - 1) * m + m := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  have heq : ∑ z, g z = ∑ z, (r z - 1) := by omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro z hz
  have hr := (Finset.sum_eq_sum_iff_of_le hg).mp heq z (Finset.mem_univ _)
  rw [← hA]
  by_cases h : z ∈ A
  · simp [g, hz, h] at hr
    exact ⟨by omega, ⟨fun _ => h, fun _ => by omega⟩⟩
  · simp [g, hz, h] at hr
    exact ⟨by omega, ⟨fun htwo => by omega, fun hmem => (h hmem).elim⟩⟩

/-- At the centre of a facet the `k` selected vertices have `k` rows
each, and every scalar except the centre occurs at most twice. -/
theorem facet_support {W : Type*} [Fintype W] {k n : ℕ} (hk : 1 ≤ k)
    (w : W) (r : W → ℕ) (hw : r w = k) (hle : ∀ z ≠ w, r z ≤ 2)
    (hs : ∑ z, r z = k * k)
    (hn : ∑ z, (r z - 1) + n = k * k) :
    1 + k.choose 2 ≤ n := by
  have h (z : W) (_ : z ∈ Finset.univ) :
      2 * (r z - 1) + (if z = w then 2 else 0) ≤ r z + (if z = w then k else 0) := by
    by_cases hz : z = w
    · subst z
      simp only [hw, ↓reduceIte]
      omega
    · simp only [ite_eq_right hz]
      have := hle z hz
      omega
  have hsum := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hs] at hsum
  have hsquare : k * k = k.choose 2 * 2 + k := by
    have hc := Nat.add_one_mul_choose_eq (k - 1) 1
    rw [Nat.sub_add_cancel hk, Nat.choose_one_right] at hc
    rw [← hc]
    nlinarith [Nat.sub_add_cancel hk]
  omega

end Cubical.Counting

end Papers.arxiv_2612_40165
