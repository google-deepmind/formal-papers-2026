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

public import Papers.HeineShephard.Three.Contacts
public import Papers.HeineShephard.Three.Hexagon
public import Papers.HeineShephard.Three.Symmetric

/-!
# Consequences of the Gram descriptions in §§3.1–3.3

Central symmetry identifies the two cumulative lengths. At zero diagonal
the row bounds force a weighted sum of cuts. Nonnegative congruence
preserves the *given* column count and split, so the first three rows of
(3.6) give four columns in Heine's theorem.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory
open scoped Pointwise
namespace Papers.HeineShephard.Planar

open VolumePolynomials Arithmetic

variable {m n k : ℕ} {B : Mat n}

/-- For a centrally symmetric body the two cumulative lengths coincide,
including at atoms of the slope measures and when the width is zero. -/
theorem CentrallySymmetric.cumulative_eq {K : PlanarBody} (h : CentrallySymmetric K) (s : ℝ) :
    Sections.cumulative K (Sections.lower K) s =
      Sections.cumulative K (Sections.upper K) s := by
  obtain ⟨c, hc⟩ := h
  let v := (-2 : ℝ) • c
  have hturn : Sections.turn K = pointBody v + K := by
    refine Eq.trans ?_ hc
    apply ConvexBody.ext
    rw [Sections.turn, coe_mapBody, ConvexBody.coe_smul]
    exact Set.image_congr fun x _ => by simp
  have hw : ht (pointBody v) = 0 := by
    rw [← ht_volume, coe_pointBody, Set.image_singleton]
    simp [measureReal_def]
  have hz : Sections.cumulative (pointBody v) (Sections.lower (pointBody v)) s = 0 := by
    have hu := (Sections.lower_contact (pointBody v) s).1.1
    rw [hw] at hu
    exact le_antisymm hu.2 hu.1
  have he : Sections.cumulative K (Sections.upper K) s =
      Sections.cumulative (Sections.turn K) (Sections.lower (Sections.turn K)) s := by
    rw [Sections.cumulative_eq, Sections.cumulative_eq]
    exact congrArg (fun μ : Measure ℝ => μ.real (Set.Iic s)) (Sections.right_eq_left_turn K)
  rw [he, hturn, (Sections.cumulative_add _ _ _).1, hz, zero_add]

/-- The cut decomposition on page 11, with the denominator cleared
so that it remains valid at zero rows. -/
theorem BoundedGram.cuts {w : Vec n} {h : Vec k} {v : Fin k → Vec n}
    (hg : BoundedGram B w h v) (hz : ∀ i, B i i = 0) :
    ∃ ε : Fin n → Fin k → ℝ, (∀ i t, ε i t = 1 ∨ ε i t = -1) ∧
      (∀ i t, v t i = ε i t * h t * w i) ∧
      ∀ i j, 2 * B i j = w i * w j * ∑ t ∈ univ.filter (fun t => ε i t ≠ ε j t), h t ^ 2 := by
  have hex (i t) : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ v t i = a * h t * w i := by
    rcases hg.extreme (hz i) t with he | he
    · exact ⟨1, Or.inl rfl, by rw [he, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [he, neg_mul, one_mul, neg_mul]⟩
  choose ε he hv using hex
  refine ⟨ε, he, hv, fun i j => ?_⟩
  obtain ⟨_, _, hs, _, hb⟩ := hg
  have hsum : ∑ t, (h t ^ 2 * (w i * w j) - v t i * v t j) =
      2 * (w i * w j * ∑ t ∈ univ.filter (fun t => ε i t ≠ ε j t), h t ^ 2) := by
    rw [sum_filter, mul_sum, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [hv, hv]
    rcases he i t with hi | hi <;> rcases he j t with hj | hj <;> norm_num [hi, hj] <;> ring
  rw [sum_sub_distrib, ← sum_mul, hs] at hsum
  linarith only [hsum, hb i j]

/-- Multiplication of the vectors in (3.1) by an entrywise nonnegative matrix.
This proof keeps all weights, their order, and the scalar mean parameter. -/
theorem PositiveGram.pullback (hg : PositiveGram B k) (X : Fin m → Vec n)
    (hx : ∀ i j, 0 ≤ X i j) : PositiveGram (gram B X) k := by
  obtain ⟨split, u, h, v, δ, hu, hh, hlo, hhi, hs, hbox, hord, hb, hmean⟩ := hg
  let L (w : Vec n) (i : Fin m) := X i ⬝ᵥ w
  have hmul (a : ℝ) (w : Vec n) (i : Fin m) :
      a * L w i = ∑ j, X i j * (a * w j) := by
    rw [show L w i = ∑ j, X i j * w j from rfl, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  refine ⟨split, L u, h, fun t => L (v t), δ, fun i => ?_, hh, hlo, hhi, hs, ?_, ?_, ?_, ?_⟩
  · exact sum_nonneg fun j _ => mul_nonneg (hx i j) (hu j)
  · intro t i
    rw [hmul, hmul]
    exact ⟨sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbox t j).1 (hx i j),
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbox t j).2 (hx i j)⟩
  · intro a b hab hsplit i
    simp only [L, dotProduct, sum_div]
    refine sum_le_sum fun j _ => ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hord a b hab hsplit j) (hx i j)
  · intro i j
    have he : (4 : ℝ) • B = vecMulVec u u - ∑ t, vecMulVec (v t) (v t) := by
      ext a b
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply] using hb a b
    rw [gram_apply, pairing_dot, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, he,
      sub_mulVec, dotProduct_sub, sum_mulVec, dotProduct_sum]
    simp only [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, L,
      dotProduct_comm _ (X j), mul_comm]
  · intro i
    simp_rw [hmul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← mul_sum, hmean]

/-- Apply the first three rows of (3.6) to the three nonnegative forms.
This works for any number of rows in the coefficient matrix. -/
theorem ThreeForms.four_columns (h : ThreeForms B) : PositiveGram B 4 := by
  obtain ⟨V, hv, rfl⟩ := h
  let X (i : Fin n) : Vec 4 := Fin.snoc (V i) 0
  have hx (i j) : 0 ≤ X i j := by
    cases j using Fin.lastCases with
    | last => exact le_rfl
    | cast j => simpa [X] using hv i j
  have he : gram generatorMatrix V = gram (mixedMatrix Hexagon.bodies) X := by
    have hr (a b : Fin 3) : Hexagon.matrix a.castSucc b.castSucc = generatorMatrix a b := by
      fin_cases a <;> fin_cases b <;> norm_num [Hexagon.matrix, generatorMatrix]
    ext i j
    erw [Hexagon.mixed_matrix, gram_apply, gram_apply, pairing_sum, pairing_sum]
    simp only [Fin.sum_univ_castSucc (n := 3), X, Fin.snoc_castSucc, Fin.snoc_last, hr,
      zero_mul, mul_zero, sum_const_zero, add_zero]
  rw [he]
  exact Hexagon.ordered.pullback X hx

theorem heine_four_columns (hs : n ≤ 3) (hb : B.IsSymm) (hn : Nonnegative B)
    (h : IsMixedArea B) : PositiveGram B 4 :=
  ((heine_forms hs hb hn).mp h).four_columns

end Papers.HeineShephard.Planar

end

end
