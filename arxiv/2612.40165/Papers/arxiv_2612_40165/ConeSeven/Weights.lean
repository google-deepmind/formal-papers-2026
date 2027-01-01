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

public import Papers.arxiv_2612_40165.ConeSeven.Chambers
public import Papers.arxiv_2612_40165.ConeSeven.Configuration

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Positive slack weights for a projected cube

The value of a functional at a vertex is bounded by a common support
value. Its deficit is the sum of positive multiples of the nonnegative
normal coordinates on which the signs disagree. The chain recurrence
makes all interior contributions telescope.
-/

open Set Cubical.ConeSeven PolytopeGeometry

noncomputable section

namespace Cubical.ConeSeven.AKN

variable {r : ℕ}

/-- Positive scale chosen inductively to dominate the preceding chain term. -/
def length (P : Params r) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 1 + 2 * length P k / P.1

/-- Chain weight derived from the signs at earlier positions. -/
def gamma (P : Params r) (t : Word r) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if h : k < r then length P (k + 1) -
      gamma P t k * signVal (t (.inl ⟨k, by omega⟩)) / P.1
    else 0

/-- Signed part of the preceding weight transferred to the next position. -/
def flow (P : Params r) (t : Word r) (i : Fin r) : ℝ :=
  gamma P t i.val * signVal (t (.inl i.castSucc)) / P.1

theorem gamma_succ (P : Params r) (t : Word r) (i : Fin r) :
    gamma P t i.succ.val = length P i.succ.val - flow P t i := by
  simp only [Fin.val_succ, gamma, dite_eq_left i.isLt, flow]
  rfl

theorem gamma_bounds {P : Params r} (hP : 0 < P.1) (t : Word r) (i : Chain r) :
    0 < gamma P t i.val ∧ gamma P t i.val < 2 * length P i.val := by
  induction i using Fin.induction with
  | zero => norm_num [gamma, length]
  | succ i ih =>
    rw [Fin.val_castSucc] at ih
    have hb : |flow P t i| < 2 * length P i.val / P.1 := by
      rw [flow, abs_div, abs_of_pos hP, abs_mul, signVal_abs, mul_one, abs_of_pos ih.1]
      exact div_lt_div_of_pos_right ih.2 hP
    rw [gamma_succ, Fin.val_succ, length]
    obtain ⟨ha, hb⟩ := abs_lt.mp hb
    constructor <;> linarith

/-- Contribution of the chain terms to an anchor coordinate. -/
def shift (P : Params r) (t : Word r) (j : Fin 6) : ℝ :=
  ∑ i, flow P t i * P.2 i j

/-- A common positive offset larger than every absolute anchor shift. -/
def allowance (P : Params r) (j : Fin 6) : ℝ :=
  1 + ∑ t : Word r, |shift P t j|

/-- Chain and anchor weights at a prescribed sign word. -/
def weight (P : Params r) (t : Word r) : Index r → ℝ
  | .inl i => gamma P t i.val
  | .inr j => allowance P j + shift P t j

theorem weight_pos {P : Params r} (hP : 0 < P.1) (t : Word r) (i : Index r) :
    0 < weight P t i := by
  cases i with
  | inl i => exact (gamma_bounds hP t i).1
  | inr j =>
    have h : |shift P t j| ≤ ∑ u : Word r, |shift P u j| :=
      Finset.single_le_sum (f := fun u => |shift P u j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    rw [weight, allowance]
    linarith [neg_le_abs (shift P t j)]

/-- The actual seven-dimensional vertex coordinates. -/
def point (P : Params r) (t : Word r) : Y :=
  vector (gamma P t r * signVal (t (.inl (Fin.last r))))
    (fun j => weight P t (.inr j) * signVal (t (.inr j)))

/-- The supporting value obtained by summing the weighted normal coordinates. -/
def cap (P : Params r) (s : Word r) (y : Y) : ℝ :=
  (∑ i : Chain r, length P i.val * value P s y (.inl i)) +
    ∑ j : Fin 6, allowance P j * tail y j

private theorem unsigned (P : Params r) (s t : Word r) (y : Y) :
    (∑ i, weight P t i * value P s y i) =
      cap P s y + ∑ i : Fin r, flow P t i * (P.2 i ⬝ᵥ tail y - value P s y (.inl i.succ)) := by
  have ha :
      (∑ i : Chain r, weight P t (.inl i) * value P s y (.inl i)) =
        (∑ i : Chain r, length P i.val * value P s y (.inl i)) -
          ∑ i : Fin r, flow P t i * value P s y (.inl i.succ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i : Chain r =>
      length P i.val * value P s y (.inl i))]
    simp only [weight, gamma_succ, sub_mul, Finset.sum_sub_distrib]
    have h0 : gamma P t 0 = length P 0 := rfl
    simp only [Fin.val_zero, h0]
    ring
  have hb : (∑ j, weight P t (.inr j) * value P s y (.inr j)) =
      (∑ j, allowance P j * tail y j) + ∑ i, flow P t i * (P.2 i ⬝ᵥ tail y) := by
    simp only [weight, value_right, shift, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun j i => flow P t i * P.2 i j * tail y j)]
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  rw [Fintype.sum_sum_type, ha, hb, cap]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private theorem signed {P : Params r} (hP : P.1 ≠ 0) (s t : Word r) (y : Y) :
    (∑ i, weight P t i * value P s y i * (signVal (t i) * signVal (s i))) =
      point P t ⬝ᵥ normal P s y +
        ∑ i : Fin r, flow P t i * (P.2 i ⬝ᵥ tail y - value P s y (.inl i.succ)) := by
  have ha (i : Fin r) :
      weight P t (.inl i.castSucc) * value P s y (.inl i.castSucc) *
        (signVal (t (.inl i.castSucc)) * signVal (s (.inl i.castSucc))) =
        flow P t i * (P.2 i ⬝ᵥ tail y - value P s y (.inl i.succ)) := by
    rw [value_step, sub_sub_cancel, flow, weight, Fin.val_castSucc]
    field_simp
  rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, dotProduct,
    Fin.sum_univ_succ (fun i : Fin 7 => point P t i * normal P s y i)]
  simp only [ha, normal_zero, normal_succ]
  have hb : (∑ j, weight P t (.inr j) * value P s y (.inr j) *
      (signVal (t (.inr j)) * signVal (s (.inr j)))) =
      ∑ j : Fin 6, point P t j.succ * (signVal (s (.inr j)) * tail y j) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [point, vector, Fin.cons_succ, value_right]
    ring
  rw [hb]
  simp only [point, vector_zero, weight, value_left, Fin.val_last]
  ring

/-- The deficit calculation before restricting to feasible chambers. -/
theorem deficit {P : Params r} (hP : P.1 ≠ 0) (s t : Word r) (y : Y) :
    cap P s y - point P t ⬝ᵥ normal P s y =
      ∑ i, weight P t i * value P s y i * (1 - signVal (t i) * signVal (s i)) := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, unsigned, signed hP]
  ring

private theorem deficit_terms {P : Params r} (hP : 0 < P.1) {s : Word r} {y : Y}
    (hy : Feasible P s y) (t : Word r) (i : Index r) :
    0 ≤ weight P t i * value P s y i * (1 - signVal (t i) * signVal (s i)) := by
  refine mul_nonneg (mul_nonneg (weight_pos hP t i).le (hy.2 i)) (sub_nonneg.mpr ?_)
  simpa using signVal_mul_le_abs (t i) (signVal (s i))

theorem point_le {P : Params r} (hP : 0 < P.1) {s : Word r} {y : Y}
    (hy : Feasible P s y) (t : Word r) :
    point P t ⬝ᵥ normal P s y ≤ cap P s y := by
  rw [← sub_nonneg, deficit hP.ne']
  exact Finset.sum_nonneg fun i _ => deficit_terms hP hy t i

theorem point_eq_iff {P : Params r} (hP : 0 < P.1) {s : Word r} {y : Y}
    (hy : Feasible P s y) (t : Word r) :
    point P t ⬝ᵥ normal P s y = cap P s y ↔
      t ∈ box s (zeroCoords (value P s y)) := by
  rw [eq_comm, ← sub_eq_zero, deficit hP.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => deficit_terms hP hy t i)]
  constructor
  · intro h i hi
    have hz : value P s y i ≠ 0 := fun e => hi ((mem_zeroCoords _ _).mpr e)
    have h' := (mul_eq_zero.mp (h i (Finset.mem_univ _))).resolve_left
      (mul_ne_zero (weight_pos hP t i).ne' hz)
    exact (signVal_product_eq_one_iff _ _).mp (sub_eq_zero.mp h').symm
  · intro h i _
    by_cases hi : i ∈ zeroCoords (value P s y)
    · simp [(mem_zeroCoords _ _).mp hi]
    simp [h i hi]

/-- Every feasible chamber cuts out exactly the corresponding sign box. -/
theorem winners_normal {P : Params r} (hP : 0 < P.1) {s : Word r} {y : Y}
    (hy : Feasible P s y) :
    winners (point P) (normal P s y) = box s (zeroCoords (value P s y)) := by
  ext t
  rw [mem_winners_iff (point_le hP hy)
    ⟨s, (point_eq_iff hP hy _).mpr (mem_box _ _)⟩, point_eq_iff hP hy]

end Cubical.ConeSeven.AKN

end
end Papers.arxiv_2612_40165
