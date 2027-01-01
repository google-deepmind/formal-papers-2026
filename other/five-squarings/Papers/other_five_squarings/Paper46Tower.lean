/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Five
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Compressing two-buffer circuits whose squared input survives

Each step keeps p and replaces q by a p² + b p + c q + d.
The tower containing both buffers may shrink during the computation.
Only the final degree is bounded in the four-write corollary.
-/

namespace Paper46Tower

open Polynomial Paper46Composition Paper46Five

noncomputable section

/-- The survivor p supplies the square. The addend can use either buffer. -/
def Step (p q w : ℝ[X]) : Prop :=
  ∃ a b c d : ℝ, w = C a * p ^ 2 + (C b * p + (C c * q + C d))

/-- The newly written buffer comes first. Either old value may survive. -/
def Restricted : ℕ → ℝ[X] → ℝ[X] → Prop
  | 0, u, v => u = X ∧ v.natDegree ≤ 1
  | n + 1, w, p => ∃ q, (Restricted n p q ∨ Restricted n q p) ∧ Step p q w

private theorem extended {n : ℕ} {u v : ℝ[X]} (h : Restricted n u v) : Runs n u v := by
  induction n generalizing u v with
  | zero => exact h
  | succ n ih =>
    obtain ⟨q, hold, a, b, c, d, he⟩ := h
    rcases hold with h₁ | h₂
    · exact ⟨v, q, ih h₁, ⟨a, v, _, ⟨1, 0, 0, by simp⟩, ⟨b, c, d, rfl⟩, he⟩, Or.inl rfl⟩
    · refine ⟨q, v, ih h₂, ⟨a, v, C b * v + (C c * q + C d),
        ⟨0, 1, 0, by simp⟩, ⟨c, b, d, ?_⟩, he⟩, Or.inr rfl⟩
      ring

private inductive Tower : ℕ → ℝ[X] → ℝ[X] → Prop
  | init : Tower 0 X 0
  | next {n : ℕ} {u v w : ℝ[X]} (prev : Tower n u v) (a b c d : ℝ) (ha : a ≠ 0)
      (hw : w = C a * u ^ 2 + (C b * u + (C c * v + C d))) : Tower (n + 1) w u

private theorem realizable {n : ℕ} {u v : ℝ[X]} (h : Tower n u v) :
    Restricted n u v := by
  induction h with
  | init => exact ⟨rfl, by simp⟩
  | next _ a b c d _ hw ih => exact ⟨_, Or.inl ih, a, b, c, d, hw⟩

private theorem degrees {n : ℕ} {u v : ℝ[X]} (h : Tower n u v) :
    u.natDegree = 2 ^ n ∧ v.natDegree < u.natDegree := by
  induction h with
  | init => simp
  | @next n u v w _ a b c d ha hw ih =>
    have hb : (C b * u + (C c * v + C d)).natDegree ≤ u.natDegree :=
      natDegree_add_le_of_degree_le (natDegree_C_mul_le _ _)
        (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans ih.2.le)
          (by simp))
    have hsq : (C a * u ^ 2).natDegree = 2 * u.natDegree := by
      rw [natDegree_C_mul ha, natDegree_pow]
    have hdeg : w.natDegree = 2 * u.natDegree := by
      rw [hw, natDegree_add_eq_left_of_natDegree_lt (hb.trans_lt (by rw [hsq]; omega)), hsq]
    rw [hdeg, ih.1, pow_succ]
    have hp : 0 < 2 ^ n := by positivity
    omega

private def Encloses (p q : ℝ[X]) : Prop :=
  ∃ n u v, Tower n u v ∧ Affine u v p ∧ Affine u v q

private theorem left_aff (p q : ℝ[X]) : Affine p q p := ⟨1, 0, 0, by simp⟩
private theorem right_aff (p q : ℝ[X]) : Affine p q q := ⟨0, 1, 0, by simp⟩

/-- A zero square coefficient leaves both polynomials in the previous span. -/
private theorem append_or_drop {n : ℕ} {u v w p : ℝ[X]} (h : Tower n u v)
    (hw : Step u v w) (hp : ∃ f g : ℝ, p = C f * u + C g) : Encloses w p := by
  obtain ⟨a, b, c, d, he⟩ := hw
  obtain ⟨f, g, hp⟩ := hp
  by_cases ha : a = 0
  · exact ⟨n, u, v, h, ⟨b, c, d, by simpa [ha] using he⟩, ⟨f, 0, g, by simpa using hp⟩⟩
  · exact ⟨n + 1, w, u, .next h a b c d ha he, left_aff _ _, ⟨0, f, g, by simpa using hp⟩⟩

/-- A low survivor is affine in the top of a shorter tower. -/
private theorem low {n : ℕ} {u v p q w : ℝ[X]} (h : Tower n u v)
    (hp : ∃ f g : ℝ, p = C f * u + C g) (hq : Step u v q) (hw : Step p q w) :
    Encloses w p := by
  apply append_or_drop h _ hp
  obtain ⟨f, g, hp⟩ := hp
  obtain ⟨a, b, c, d, hq⟩ := hq
  obtain ⟨α, β, γ, δ, hw⟩ := hw
  refine ⟨α * f ^ 2 + γ * a, 2 * α * f * g + β * f + γ * b, γ * c,
    α * g ^ 2 + β * g + γ * d + δ, ?_⟩
  rw [hw, hp, hq]
  simp only [map_add, map_mul, map_pow, C_ofNat]
  ring

private theorem absorb {n : ℕ} {u v p : ℝ[X]} (h : Tower (n + 1) u v)
    (x y z : ℝ) (hx : x ≠ 0) (hp : p = C x * u + (C y * v + C z)) :
    Tower (n + 1) p v := by
  cases h with
  | next prev a b c d ha hu =>
    refine .next prev (x * a) (x * b + y) (x * c) (x * d + z) (mul_ne_zero hx ha) ?_
    rw [hp, hu]
    simp only [map_add, map_mul]
    ring

private theorem update {p q w : ℝ[X]} (h : Encloses p q) (hw : Step p q w) :
    Encloses w p := by
  obtain ⟨n, u, v, h, ⟨x, y, z, hp⟩, ⟨l, m, o, hq⟩⟩ := h
  cases n with
  | zero =>
    cases h
    exact low .init ⟨x, z, by simpa using hp⟩ ⟨0, l, m, o, by simpa using hq⟩ hw
  | succ n =>
    by_cases hx : x = 0
    · cases h with
      | next prev a b c d _ hu =>
        refine low prev ⟨y, z, by simpa [hx] using hp⟩ ?_ hw
        refine ⟨l * a, l * b + m, l * c, l * d + o, ?_⟩
        rw [hq, hu]
        simp only [map_add, map_mul]
        ring
    · have h' := absorb h x y z hx hp
      refine append_or_drop h' ?_ ⟨1, 0, by simp⟩
      obtain ⟨a, b, c, d, he⟩ := hw
      obtain ⟨r, hr⟩ : ∃ r : ℝ, l = r * x := ⟨l / x, (div_mul_cancel₀ _ hx).symm⟩
      refine ⟨a, b + c * r, c * (m - r * y), c * (o - r * z) + d, ?_⟩
      rw [he, hq, hp, hr]
      simp only [map_add, map_mul, map_sub]
      ring

private theorem invariant {n : ℕ} {u v : ℝ[X]} (h : Restricted n u v) : Encloses u v := by
  induction n generalizing u v with
  | zero =>
    change u = X ∧ v.natDegree ≤ 1 at h
    obtain ⟨rfl, hd⟩ := h
    exact ⟨0, X, 0, .init, left_aff _ _, ⟨v.coeff 1, 0, v.coeff 0,
      by simpa using eq_X_add_C_of_natDegree_le_one hd⟩⟩
  | succ n ih =>
    obtain ⟨q, hold, hw⟩ := h
    apply update _ hw
    rcases hold with h₁ | h₂
    · exact ih h₁
    · obtain ⟨r, x, y, ht, hq, hv⟩ := ih h₂
      exact ⟨r, x, y, ht, hv, hq⟩

private theorem extract {n : ℕ} {u v g : ℝ[X]} (ht : Tower n u v)
    (hg : Affine u v g) : g.natDegree ≤ 1 ∨ ∃ k w, 0 < k ∧ Tower k g w := by
  induction n generalizing u v with
  | zero =>
    cases ht
    obtain ⟨a, b, c, he⟩ := hg
    simp only [mul_zero, zero_add] at he
    rw [he]
    exact .inl (natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans (show (X : ℝ[X]).natDegree ≤ 1 by simp)) (by simp))
  | succ n ih =>
    obtain ⟨a, b, c, he⟩ := hg
    by_cases ha : a = 0
    · cases ht with
      | next prev _ _ _ _ _ _ =>
        exact ih prev ⟨b, 0, c, by simpa [ha] using he⟩
    · exact .inr ⟨n + 1, v, by omega, absorb ht a b c ha he⟩

/-- An arbitrary-depth restricted computation yields either an affine
polynomial or a degree 2^k polynomial attainable in k restricted writes. -/
theorem compress {n : ℕ} {g v : ℝ[X]} (h : Restricted n g v) :
    g.natDegree ≤ 1 ∨ ∃ k w, 0 < k ∧ g.natDegree = 2 ^ k ∧ Restricted k g w := by
  obtain ⟨_, _, _, ht, hg, _⟩ := invariant h
  rcases extract ht hg with hlow | ⟨k, w, hk, ht⟩
  · exact .inl hlow
  · exact .inr ⟨k, w, hk, (degrees ht).1, realizable ht⟩

/-- Only the output degree is bounded. -/
theorem four_of_restricted {n : ℕ} {g v : ℝ[X]} (h : Restricted n g v)
    (hd : g.natDegree ≤ 16) : FourWrites ExtendedWrite g := by
  apply (runs_four_iff g).mp
  rcases compress h with hlow | ⟨k, w, _, hdeg, hr⟩
  · have hw : Restricted 1 g X :=
      ⟨0, Or.inl ⟨rfl, by simp⟩, 0, g.coeff 1, 0, g.coeff 0,
        by simpa using eq_X_add_C_of_natDegree_le_one hlow⟩
    exact ⟨X, runs_mono (extended hw) (by decide)⟩
  · have hk : k ≤ 4 := by
      by_contra! hgt
      have hh : (2 : ℕ) ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hh
      omega
    exact ⟨w, runs_mono (extended hr) hk⟩

open Paper46Closure

/-- All depths are allowed before taking the coefficient closure. -/
def restrictedCoeffs : Set (Fin 17 → ℝ) :=
  {z | ∃ (n : ℕ) (g v : ℝ[X]), Restricted n g v ∧ g.natDegree ≤ 16 ∧ coeffVec g = z}

theorem closure_subset_four :
    closure restrictedCoeffs ⊆ closure (FourWriteCoeffs ExtendedWrite) := by
  apply closure_mono
  rintro z ⟨n, g, v, h, hd, he⟩
  exact ⟨g, four_of_restricted h hd, he⟩

end
end Paper46Tower

end

end Papers.other_five_squarings
