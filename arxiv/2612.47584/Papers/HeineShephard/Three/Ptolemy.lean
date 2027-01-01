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

public import Papers.HeineShephard.Three.Quadrilateral

/-!
# The cyclic quadrilateral calculation on p. 12

The matrix entries on the sphere are half the squared chord lengths.
At the intersection of two diagonals, comparing their two barycentric
expressions gives Ptolemy's equality. Its square determines the sign of
the separately affine expression D used in Proposition 3.5.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace Papers.HeineShephard.Planar.Chords

variable {d : ℕ} {p : Fin 4 → Vec d}

/-- The four-point matrix in the normalization of (3.7). -/
def entries (p : Fin 4 → Vec d) : Mat 4 := Matrix.of fun i j => 1 - p i ⬝ᵥ p j

/-- The expression D in the proof of Proposition 3.5. -/
def defect (p : Fin 4 → Vec d) : ℝ := Reflections.pf (entries p)

theorem defect_cyclic (p : Fin 4 → Vec d) :
    defect (fun i => p (i + 1)) = defect p := by
  simp only [defect, Reflections.pf, X, Y, Z, entries, of_apply,
    show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl,
    dotProduct_comm (p 1) (p 0), dotProduct_comm (p 2) (p 0),
    dotProduct_comm (p 3) (p 0)]
  ring

theorem defect_affine (p : Fin 4 → Vec d) (i : Fin 4) (x y : Vec d) (t : ℝ) :
    defect (Function.update p i ((1 - t) • x + t • y)) =
      (1 - t) * defect (Function.update p i x) + t * defect (Function.update p i y) := by
  fin_cases i <;>
    norm_num [defect, Reflections.pf, X, Y, Z, entries, Function.update,
      add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul] <;> ring

private theorem adjacent (p : Fin 4 → Vec d) (h : p 0 = p 1) (hu : p 0 ⬝ᵥ p 0 = 1) :
    defect p = 0 := by
  simp only [defect, Reflections.pf, X, Y, Z, entries, of_apply, ← h, hu]
  ring

theorem defect_adjacent (i : Fin 4) (h : p i = p (i + 1)) (hu : p i ⬝ᵥ p i = 1) :
    defect p = 0 := by
  fin_cases i
  · exact adjacent p h hu
  · rw [← defect_cyclic]
    exact adjacent _ h hu
  · rw [← defect_cyclic, ← defect_cyclic]
    exact adjacent _ h hu
  · rw [← defect_cyclic, ← defect_cyclic, ← defect_cyclic]
    exact adjacent _ h hu

theorem chord_square (hp : ∀ i, p i ⬝ᵥ p i = 1) (i j : Fin 4) :
    2 * entries p i j = (p i - p j) ⬝ᵥ (p i - p j) := by
  rw [entries, of_apply, sub_dotProduct, dotProduct_sub, dotProduct_sub, hp, hp,
    dotProduct_comm (p j)]
  ring

private theorem entry_nonneg (hp : ∀ i, p i ⬝ᵥ p i = 1) (i j : Fin 4) :
    0 ≤ entries p i j := by
  rw [← mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num), chord_square hp]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

private theorem entry_pos (hp : ∀ i, p i ⬝ᵥ p i = 1) {i j : Fin 4} (h : p i ≠ p j) :
    0 < entries p i j := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  have ht : 0 < (p i - p j) ⬝ᵥ (p i - p j) :=
    sum_pos' (fun _ _ => mul_self_nonneg _) ⟨k, mem_univ _,
      mul_self_pos.mpr (sub_ne_zero.mpr hk)⟩
  linarith only [ht, chord_square hp i j]

private theorem root_pair {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (h : a * x = b * y) :
    Real.sqrt (a * b) * Real.sqrt (x * y) = a * x := by
  rw [← Real.sqrt_mul (mul_pos ha hb).le,
    show a * b * (x * y) = a * x * (b * y) by ring, ← h,
    Real.sqrt_mul_self (mul_nonneg ha.le hx)]

/-- Ptolemy's equality in the coordinates X, Y, Z. The cyclic order is
specified by the intersection of the open diagonals. -/
theorem ptolemy (hp : ∀ i, p i ⬝ᵥ p i = 1) {z : Vec d}
    (h₁ : z ∈ openSegment ℝ (p 0) (p 2)) (h₂ : z ∈ openSegment ℝ (p 1) (p 3)) :
    Real.sqrt (Y (entries p)) = Real.sqrt (X (entries p)) + Real.sqrt (Z (entries p)) := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := h₁
  obtain ⟨c, e, hc, he, hce, h'⟩ := h₂
  let M := entries p
  have hsym (i j) : M i j = M j i :=
    congrArg (1 - ·) (dotProduct_comm (p i) (p j))
  have hz (i) : M i i = 0 := sub_eq_zero.mpr (hp i).symm
  have hn (i j) : 0 ≤ M i j := entry_nonneg hp i j
  have hf (i) : a * M i 0 + b * M i 2 = c * M i 1 + e * M i 3 := by
    have hu := congrArg (fun x => p i ⬝ᵥ x) (h.trans h'.symm)
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hu
    simp only [M, entries, of_apply]
    linarith
  have h₀ := hf 0
  have h₁ := hf 1
  have h₂ := hf 2
  have h₃ := hf 3
  simp only [hz, hsym 1 0, hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2,
    mul_zero, add_zero, zero_add] at h₀ h₁ h₂ h₃
  have hx : a * c * M 0 1 = b * e * M 2 3 := by
    linear_combination (-a * h₀ + b * h₂ + c * h₁ - e * h₃) / 2
  have hy : a * b * M 0 2 = c * e * M 1 3 := by
    linear_combination (a * h₀ + b * h₂ + c * h₁ + e * h₃) / 2
  have ht : a * e * M 0 3 = b * c * M 1 2 := by
    linear_combination (-a * h₀ + b * h₂ - c * h₁ + e * h₃) / 2
  have hx' := root_pair (mul_pos ha hc) (mul_pos hb he) (hn _ _) hx
  have hy' := root_pair (mul_pos ha hb) (mul_pos hc he) (hn _ _) hy
  have ht' := root_pair (mul_pos ha he) (mul_pos hb hc) (hn _ _) ht
  rw [show a * c * (b * e) = a * b * (c * e) by ring] at hx'
  rw [show a * e * (b * c) = a * b * (c * e) by ring] at ht'
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (show 0 < a * b * (c * e) by positivity)).ne'
  change _ * Real.sqrt (Y M) = _ * (Real.sqrt (X M) + Real.sqrt (Z M))
  rw [mul_add, X, Y, Z, hx', hy', ht']
  linear_combination a * h₀

/-- The sign is strict for four distinct endpoints. -/
theorem defect_sign (hp : ∀ i, p i ⬝ᵥ p i = 1) {z : Vec d}
    (h₁ : z ∈ openSegment ℝ (p 0) (p 2)) (h₂ : z ∈ openSegment ℝ (p 1) (p 3)) :
    defect p ≤ 0 ∧ (Function.Injective p → defect p < 0) := by
  have hn := entry_nonneg hp
  have hx : 0 ≤ X (entries p) := mul_nonneg (hn _ _) (hn _ _)
  have hy : 0 ≤ Y (entries p) := mul_nonneg (hn _ _) (hn _ _)
  have hz : 0 ≤ Z (entries p) := mul_nonneg (hn _ _) (hn _ _)
  have hd := congrArg (· ^ 2) (ptolemy hp h₁ h₂)
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hz] at hd
  rw [defect, Reflections.pf]
  constructor
  · linarith only [hd, mul_nonneg (Real.sqrt_nonneg (X (entries p)))
      (Real.sqrt_nonneg (Z (entries p)))]
  intro hi
  have h (i j : Fin 4) (hij : i ≠ j) := entry_pos hp (hi.ne hij)
  have hx' : 0 < X (entries p) := mul_pos (h _ _ (by decide)) (h _ _ (by decide))
  have hz' : 0 < Z (entries p) := mul_pos (h _ _ (by decide)) (h _ _ (by decide))
  linarith only [hd, mul_pos (Real.sqrt_pos.mpr hx') (Real.sqrt_pos.mpr hz')]

/-- All three opposite-pair products acquire the same factor under scaling. -/
theorem common_factor (B : Mat 4) (t : Vec 4) :
    let A : Mat 4 := Matrix.of fun i j => t i * t j * B i j
    X A = (∏ i, t i) * X B ∧ Y A = (∏ i, t i) * Y B ∧ Z A = (∏ i, t i) * Z B := by
  simp only [X, Y, Z, of_apply, Fin.prod_univ_four]
  exact ⟨by ring, by ring, by ring⟩

open VolumePolynomials.PlanarExtrusion

/-- The oriented determinants on p. 13. The first two vectors fix all
coordinates of the next two. The last determinant follows from D = 0. -/
theorem oriented_generators (hp : ∀ i, p i ⬝ᵥ p i = 1) (hne : p 0 ≠ p 1)
    (hz : defect p = 0) :
    ∃ v : Fin 4 → Point, ∀ i j, i < j →
      determinant (v i) (v j) = 2 * (1 - p i ⬝ᵥ p j) := by
  let A := entries p
  have ha : A 0 1 ≠ 0 := (entry_pos hp hne).ne'
  have he : A 0 2 * A 1 3 = A 0 1 * A 2 3 + A 0 3 * A 1 2 :=
    Reflections.pf_zero.mp hz
  let v : Fin 4 → Point := ![(1, 0), (0, 2 * A 0 1),
    (-(A 1 2) / A 0 1, 2 * A 0 2), (-(A 1 3) / A 0 1, 2 * A 0 3)]
  refine ⟨v, fun i j hij => ?_⟩
  change determinant (v i) (v j) = 2 * A i j
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [v, determinant] <;> field_simp
  linarith only [he]

end Papers.HeineShephard.Planar.Chords

end

end
