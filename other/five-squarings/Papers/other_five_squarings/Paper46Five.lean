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

public import Papers.other_five_squarings.Paper46CertifiedConclusion
public import Papers.other_five_squarings.Paper46Octic
public import Papers.other_five_squarings.Paper46Cubic

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Five writes attain the degree-33 optimizer

The state is ordered as in `Paper46Composition`: the newly written
buffer is first and the surviving old buffer is second. We first
implement each monic octic using four writes. A fifth write suffices
for any real multiple of its square.
-/

namespace Paper46Five

open Polynomial Paper46Composition Paper46Factor Paper46Closure Paper46Rows

noncomputable section

/-- Reachability of the ordered pair of buffers after exactly `n` writes. -/
def Runs : ℕ → ℝ[X] → ℝ[X] → Prop
  | 0, u, v => u = X ∧ v.natDegree ≤ 1
  | n + 1, p, w => ∃ u v, Runs n u v ∧ ExtendedWrite u v p w

private theorem copy_first (u v : ℝ[X]) : ExtendedWrite u v u v := by
  refine ⟨⟨0, u, u, ?_, ?_, by simp⟩, Or.inr rfl⟩
  · exact ⟨1, 0, 0, by simp⟩
  · exact ⟨1, 0, 0, by simp⟩

/-- Extra writes may copy the output and preserve the other buffer. -/
theorem runs_mono {n m : ℕ} {u v : ℝ[X]} (h : Runs n u v) (hn : n ≤ m) :
    Runs m u v := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ⟨u, v, ih, copy_first u v⟩

/-- The state formulation gives precisely the previously defined four-write model. -/
theorem runs_four_iff (p : ℝ[X]) :
    (∃ w, Runs 4 p w) ↔ FourWrites ExtendedWrite p := by
  simp only [Runs]
  constructor
  · rintro ⟨w₄, p₃, w₃, ⟨p₂, w₂, ⟨p₁, w₁, ⟨u, v, ⟨rfl, hv⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩
    exact ⟨v, p₁, w₁, p₂, w₂, p₃, w₃, w₄, hv, h₁, h₂, h₃, h₄⟩
  · rintro ⟨v, p₁, w₁, p₂, w₂, p₃, w₃, w₄, hv, h₁, h₂, h₃, h₄⟩
    exact ⟨w₄, p₃, w₃, ⟨p₂, w₂, ⟨p₁, w₁, ⟨X, v, ⟨rfl, hv⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩

private theorem first_quad (z r : ℝ) :
    Runs 1 (X ^ 2 + C z * X + C r) X := by
  refine ⟨X, 0, ⟨rfl, by simp⟩, ⟨1, X, C z * X + C r, ?_, ?_, ?_⟩, Or.inl rfl⟩
  · exact ⟨1, 0, 0, by simp⟩
  · exact ⟨z, 0, r, by simp⟩
  · simp [add_assoc]

private theorem affine_quad (z r b c d : ℝ) :
    Affine (X ^ 2 + C z * X + C r) X (C b * X ^ 2 + C c * X + C d) := by
  refine ⟨b, c - b * z, d - b * r, ?_⟩
  simp only [map_sub, map_mul]
  ring

/-- Any monic quartic can be the second write if the first produced a monic quadratic. -/
private theorem second_quartic (z r a b c d : ℝ) :
    SquareStep (X ^ 2 + C z * X + C r) X
      (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, a = m + m := ⟨a / 2, by ring⟩
  refine ⟨1, X ^ 2 + C m * X, C (b - m ^ 2) * X ^ 2 + C c * X + C d,
    ?_, affine_quad z r _ _ _, ?_⟩
  · simpa using affine_quad z r 1 m 0
  · rw [hm, map_add, map_sub, map_pow, map_one]
    ring

private theorem finish {n : ℕ} {u v B R : ℝ[X]} (hr : Runs n u v)
    (hB : Affine u v B) (hR : Affine u v R) :
    Runs (n + 1) (B ^ 2 + R) u :=
  ⟨u, v, hr, ⟨1, B, R, hB, hR, by simp⟩, Or.inl rfl⟩

/-- When the remainder is quadratic or affine, the second write can
retain a buffer from which the remainder is available directly. -/
private theorem small_remainder (a b c d f g h : ℝ) :
    FourWrites ExtendedWrite
      ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) ^ 2 +
        (C f * X ^ 2 + C g * X + C h)) := by
  let B : ℝ[X] := X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  let R : ℝ[X] := C f * X ^ 2 + C g * X + C h
  have build (z : ℝ) (w : ℝ[X]) (hw : w = X ^ 2 + C z * X + C 0 ∨ w = X)
      (hR : Affine B w R) : FourWrites ExtendedWrite (B ^ 2 + R) := by
    have hr : Runs 2 B w :=
      ⟨_, X, first_quad z 0, second_quartic z 0 a b c d, hw⟩
    have hB : Affine B w B := ⟨1, 0, 0, by simp⟩
    exact (runs_four_iff _).mp ⟨B, runs_mono (finish hr hB hR) (by decide)⟩
  by_cases hf : f = 0
  · exact build 0 X (Or.inr rfl) ⟨0, g, h, by simp [R, hf]⟩
  · let z := g / f
    have hz : f * z = g := mul_div_cancel₀ g hf
    apply build z _ (Or.inl rfl)
    refine ⟨0, f, h, ?_⟩
    have hg : C g = C f * C z := by rw [← map_mul, hz]
    unfold R
    rw [hg, map_zero]
    ring

/-- Mix the quartic and the remainder twice. The second buffer stores the
first mixture while the third write builds an even quartic in the shifted variable. -/
private theorem cubic_remainder (a b c d e f g h : ℝ) (he : e ≠ 0) :
    FourWrites ExtendedWrite
      ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) ^ 2 +
        (C e * X ^ 3 + C f * X ^ 2 + C g * X + C h)) := by
  obtain ⟨t, β, j, k, hk⟩ := Paper46Cubic.center_poly a b c d e f g h he
  let B : ℝ[X] := X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  let R : ℝ[X] := C e * X ^ 3 + C f * X ^ 2 + C g * X + C h
  let u : ℝ[X] := (X - C t) ^ 2
  let P := B + C (β + 1) * R
  let D := B + C β * R
  have hu : u = X ^ 2 + C (-(t + t)) * X + C (t ^ 2) := by
    unfold u
    rw [map_neg, map_add, map_pow]
    ring
  have step₁ : Runs 1 u X := by rw [hu]; exact first_quad _ _
  have step₂ : Runs 2 P u := by
    refine ⟨u, X, step₁, ?_, Or.inl rfl⟩
    have hP : P = X ^ 4 + C (a + (β + 1) * e) * X ^ 3 + C (b + (β + 1) * f) * X ^ 2 +
        C (c + (β + 1) * g) * X + C (d + (β + 1) * h) := by
      unfold P B R
      simp only [map_add, map_mul]
      ring
    rw [hu, hP]
    exact second_quartic _ _ _ _ _ _
  have step₃ : Runs 3 D P := by
    refine ⟨P, u, step₂, ⟨1, u, C j * u + C k, ?_, ?_, ?_⟩, Or.inl rfl⟩
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨0, j, k, by simp⟩
    · change D = u ^ 2 + C j * u + C k at hk
      rw [hk, map_one, one_mul, add_assoc]
  have hB : Affine D P B := by
    refine ⟨β + 1, -β, 0, ?_⟩
    unfold D P
    rw [map_neg, map_zero]
    simp only [map_add, map_one]
    ring
  have hR : Affine D P R := by
    refine ⟨-1, 1, 0, ?_⟩
    unfold D P
    simp only [map_neg, map_add, map_one, map_zero]
    ring
  exact (runs_four_iff _).mp ⟨D, finish step₃ hB hR⟩

/-- All monic octics can be computed with four writes in two buffers. -/
theorem four_of_monic_octic (W : ℝ[X]) (hW : W.Monic) (hd : W.natDegree = 8) :
    FourWrites ExtendedWrite W := by
  obtain ⟨a, b, c, d, e, f, g, h, hdecomp⟩ :=
    Paper46Octic.monic_octic_decomposition W hW hd
  rw [hdecomp]
  by_cases he : e = 0
  · rw [he, map_zero, zero_mul, zero_add]
    exact small_remainder a b c d f g h
  · exact cubic_remainder a b c d e f g h he

/-- A final write squares the octic and rescales it. -/
theorem five_of_monic_octic (W : ℝ[X]) (hW : W.Monic) (hd : W.natDegree = 8) (c : ℝ) :
    Runs 5 (C c * W ^ 2) W := by
  obtain ⟨v, hv⟩ := (runs_four_iff W).mpr (four_of_monic_octic W hW hd)
  refine ⟨W, v, hv, ⟨c, W, 0, ?_, ?_, by simp⟩, Or.inl rfl⟩
  · exact ⟨1, 0, 0, by simp⟩
  · exact ⟨0, 0, 0, by simp⟩

/-- The unique admissible slope maximizer requires exactly five writes.
Even limits of four-write outputs cannot attain it. -/
theorem exact_cost :
    ∃ h : ℝ[X], admissible h ∧
      (∀ p : ℝ[X], admissible p → p.eval 0 ≤ h.eval 0 ∧ (p.eval 0 = h.eval 0 → p = h)) ∧
      coeffVec h ∉ closure (FourWriteCoeffs ExtendedWrite) ∧
      ∀ n : ℕ, (∃ w, Runs n h w) ↔ 5 ≤ n := by
  obtain ⟨z, h, hz, hF, he, ha, ho, gap, _⟩ := Paper46CertifiedConclusion.quantitative_gaps
  obtain ⟨_, c, _, heq, _⟩ := factorization z hz hF h ha.1 he
  have hfive : Runs 5 h (octic z) := by
    rw [heq]
    exact five_of_monic_octic _ (octic_monic z) (octic_degree z) c
  have hnot : coeffVec h ∉ closure (FourWriteCoeffs ExtendedWrite) := by
    intro hm
    linarith only [gap h ha hm]
  refine ⟨h, ha, ho, hnot, ?_⟩
  intro n
  constructor
  · rintro ⟨w, hw⟩
    by_contra hn
    have hw₄ := (runs_four_iff h).mp ⟨w, runs_mono hw (by omega)⟩
    exact hnot (subset_closure ⟨h, hw₄, rfl⟩)
  · exact fun hn => ⟨octic z, runs_mono hfive hn⟩

end
end Paper46Five

end

end Papers.other_five_squarings
