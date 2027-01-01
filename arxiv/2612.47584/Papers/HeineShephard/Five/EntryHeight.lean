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

public import Papers.HeineShephard.Five.BoundedTests
public import Papers.HeineShephard.Five.ComparisonRows
public import Papers.HeineShephard.Approximation.Heights

/-!
# Bit lengths of the emitted coefficients

A substituted monomial is bounded by 2 to the power d squared.
The other factors are the projected volume, one substitution
coordinate or one coordinate of an integral supporting point.
Bounds apply to every stored term, before cancellation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open Approximation.Program Finset

/-- Uniform bit budget for the equations, the cone rows and the width constraints. -/
def rowBits (d s : ℕ) :=
  let b := d + gridBits d s
  d * d + volumeBits d b + b + 2 * gridRadius d s + 4 * d ^ 2 + 1

namespace GridAlgorithm

variable {b c k : ℕ} {V : Type} {D : Data n m d k}

private theorem raise {q : ℚ} (h : Small (2 ^ b) q) (hb : b ≤ c) : Small (2 ^ c) q := by
  obtain ⟨p, r, hp, hr, hu, he⟩ := h
  have hh : 2 ^ b ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hb
  exact ⟨p, r, hp.trans hh, hr, hu.trans hh, he⟩

private theorem product {q q' : ℚ} (hq : Small (2 ^ b) q) (hq' : Small (2 ^ c) q') :
    Small (2 ^ (b + c)) (q * q') := by
  obtain ⟨p, r, hp, hr, hu, rfl⟩ := hq
  obtain ⟨t, s, ht, hs, hv, rfl⟩ := hq'
  rw [pow_add]
  refine ⟨p * t, r * s, ?_, Nat.mul_pos hr hs, Nat.mul_le_mul hu hv, ?_⟩
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hp ht
  · simp [div_mul_div_comm]

private theorem small_point {H : ℕ} {x : Fin d → ℤ}
    (hx : ∃ v : LatticeBox d H, latticePoint v = latticeCast d x)
    (hu : H ≤ 2 ^ b) (i : Fin d) : Small (2 ^ b) (x i : ℚ) := by
  obtain ⟨v, hv⟩ := hx
  have hi : (v i).val = x i := Int.cast_injective (α := ℝ) (congrFun hv i)
  have hz : |(v i).val| ≤ (H : ℤ) := abs_le.mpr (v i).property
  rw [hi, ← Int.natCast_natAbs] at hz
  exact ⟨x i, 1, (Int.ofNat_le.mp hz).trans hu, Nat.one_pos, one_le_pow₀ (by decide), by simp⟩

private theorem small_factor {r : ℕ} {z : Fin n → ℕ} (h : ∀ i, z i ≤ d)
    (α : MultiIndex n r) (hr : r ≤ d) : Small (2 ^ (d * d)) (factor z α) := by
  let k := ∏ i, z i ^ (α.val i : ℕ)
  have he : factor z α = (k : ℚ) := by simp [k, factor, List.prod_ofFn]
  rw [he]
  apply small_nat (one_le_pow₀ (by decide))
  calc
    k ≤ ∏ i, (2 ^ d) ^ (α.val i : ℕ) :=
      prod_le_prod fun i _ => Nat.pow_le_pow_left ((h i).trans Nat.lt_two_pow_self.le) _
    _ = (2 ^ d) ^ r := by rw [prod_pow_eq_pow_sum, α.property]
    _ ≤ _ := by
      rw [pow_mul]
      exact Nat.pow_le_pow_right (by positivity) hr

private theorem scale_sub (q : ℚ) (a b : Expr V) :
    Expr.scale q (Expr.sub a b) = Expr.sub (Expr.scale q a) (Expr.scale q b) := by
  simp [Expr.sub, Expr.scale, Expr.add, Function.comp_def]

private theorem scale_scale (q t : ℚ) (a : Expr V) :
    Expr.scale q (Expr.scale t a) = Expr.scale (q * t) a := by
  simp [Expr.scale, Function.comp_def, mul_assoc]

private theorem small_scalar (q : ℚ) :
    SmallExpr b (Expr.scalar (V := V) q) ↔ Small b q := by
  simp [SmallExpr, Expr.scalar]

private theorem small_atom (q : ℚ) (v : V) :
    SmallExpr b (Expr.scale q (Expr.atom v)) ↔ Small b q := by
  simp [SmallExpr, Expr.scale, Expr.atom]

/-- Unexpanded data sufficient for the bit bound on the actual emitted rows. -/
structure SizeData (D : Data n m d k) (s : ℕ) : Prop where
  /-- All cone dimensions are at most d. -/
  dim : ∀ i, D.dim i ≤ d
  /-- Bound on the integer coordinates in the cone inequalities. -/
  rows : ∀ i, ∀ x ∈ D.rows i, ∃ v : LatticeBox d (2 * gridRadius d s),
    latticePoint v = latticeCast d x
  /-- Numerator and denominator of each ambient volume. -/
  volume : ∀ z, Small (2 ^ volumeBits d (d + gridBits d s)) (D.volume z)
  /-- Numerators and denominators of the projected volumes. -/
  mass : ∀ z i, Small (2 ^ volumeBits d (d + gridBits d s)) (D.mass z i)
  /-- Bounds on coordinates of the selected points. -/
  piece : ∀ z i, ∃ v : LatticeBox d (2 ^ (d + gridBits d s)),
    latticePoint v = latticeCast d (D.piece z i)

theorem SizeData.comparison (h : SizeData D s) (z : Sample (n + m) d) :
    SmallRows (2 ^ rowBits d s) (comparisonRow D z) := by
  let b := d + gridBits d s
  have he : d * d + volumeBits d b + b ≤ rowBits d s := by dsimp only [rowBits, b]; omega
  let y (i : Fin n) := z.val (Fin.castAdd m i)
  have hy (i) : y i ≤ d :=
    (single_le_sum (f := z.val) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans z.property
  have hh (p : Slots n D.dim) : Small (2 ^ (d * d + volumeBits d b))
      (factor y p.2.1 * D.mass z p.1) :=
    product (small_factor hy p.2.1 ((Nat.sub_le _ _).trans (h.dim _))) (h.mass _ _)
  simp only [comparisonRow, small_equal, small_sub, small_scalar, small_total, small_atom,
    linear, scale_sub, small_scale_total, scale_scale]
  refine ⟨⟨fun α => raise (small_factor hy α le_rfl) (by omega),
    raise (b := volumeBits d b) (h.volume z) (by omega)⟩, fun p => ⟨fun i => ?_, fun l => ?_⟩⟩
  · have hu : y i ≤ 2 ^ b := (hy i).trans ((Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le)
    exact raise (product (hh p) (small_nat (one_le_pow₀ (by decide)) hu)) he
  · exact raise (product (hh p) (small_point (h.piece z p.1) le_rfl l)) he

theorem SizeData.height (h : SizeData D s) : SmallRows (2 ^ rowBits d s) (compile D) := by
  let B := 2 ^ rowBits d s
  have hb : 1 ≤ B := one_le_pow₀ (by decide)
  have hu : rowBits d s ≤ 2 ^ rowBits d s := Nat.lt_two_pow_self.le
  have h0 : Small B 0 := by simpa using small_nat hb (Nat.zero_le B)
  have h1 : Small B 1 := by simpa using small_nat hb hb
  have hc : Small B (4 * (d : ℚ) ^ 2) := by
    rw [show 4 * (d : ℚ) ^ 2 = ((4 * d ^ 2 : ℕ) : ℚ) by push_cast; rfl]
    exact small_nat hb (u := 4 * d ^ 2) (le_trans (by dsimp only [rowBits]; omega) hu)
  have hs (a : Bool) : Small B (if a then 1 else -1) := by
    cases a
    · exact h1.neg
    · exact h1
  simp only [compile, simplexRows, widthRows, cornerRows, supportRows, coneRows, dot,
    small_both, small_all, small_equal, small_le, small_total, small_sub, small_scale_total]
  refine ⟨?_, ?_, ?_, ?_, ?_, h.comparison⟩
  · simp [SmallExpr, Expr.scalar, Expr.atom, h0, h1, B]
  · simp [SmallExpr, Expr.scalar, Expr.atom, h0, h1, B]
  · exact fun a l => ⟨fun _ => (small_atom _ _).mpr hc,
      fun _ _ => (small_atom _ _).mpr (hs (a l))⟩
  · simp [SmallExpr, Expr.pair, Expr.atom, h1, B]
  · intro p r hr
    obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
    have hh := h.rows p.1 v hv
    have ht : SmallRows B (Rows.le (.scalar 0) (linear p v)) := by
      rw [small_le, small_scalar, linear, small_total]
      exact ⟨h0, fun l => (small_atom _ _).mpr
        (small_point hh (le_trans (by dsimp only [rowBits]; omega) hu) l)⟩
    exact ht _ hr

end GridAlgorithm

end Papers.HeineShephard.Comparison

end

end
