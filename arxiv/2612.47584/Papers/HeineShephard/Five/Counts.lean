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

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Papers.HeineShephard.Five.ConeCount
public import Papers.HeineShephard.Five.RowCoordinates
public import Papers.HeineShephard.Approximation.Size
public import Papers.HeineShephard.Approximation.BodyCoefficients

/-!
# Counting the variables and scalar constraints of §5.3

The ordered pairs of retained points account for all width constraints.
The height inequalities for each body use every slot and every retained
point. Each cone row contributes once for each slot on that cone.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open Approximation Finset

variable {Q : Fan d}

/-- Number of coordinates in the coefficient simplex of §5.4. -/
theorem coefficient_count (n d : ℕ) :
    Fintype.card (MultiIndex n d) = (n + d - 1).choose d := by
  let e : MultiIndex n d ≃ {x : Fin n → ℕ // ∑ i, x i = d} :=
    { toFun := fun a => ⟨fun i => (a.val i : ℕ), a.property⟩
      invFun := fun x => ⟨fun i => ⟨x.val i, Nat.lt_succ_of_le ((single_le_sum
        (f := x.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq x.property)⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr (e.trans (Sym.equivNatSumOfFintype (Fin n) d).symm),
    Sym.card_sym_eq_choose, Fintype.card_fin]

private def padSample (z : Sample n d) : MultiIndex (n + 1) d :=
  ⟨Fin.cons ⟨d - ∑ i, z.val i, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
      (fun i => ⟨z.val i, Nat.lt_succ_of_le ((single_le_sum (f := z.val)
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans z.property)⟩),
    by simpa [Fin.sum_univ_succ] using Nat.sub_add_cancel z.property⟩

/-- Padding a substitution with its unused degree gives an injection
into the degree-d monomials in one additional variable. -/
theorem sample_count (n d : ℕ) : Fintype.card (Sample n d) ≤ (n + 1) ^ d := by
  refine (Fintype.card_le_of_injective padSample ?_).trans (number_of_coefficients _ _)
  intro x y he
  apply Subtype.ext
  funext i
  simpa [padSample] using congrArg (fun z : MultiIndex (n + 1) d => (z.val (Fin.succ i)).val) he

theorem slot_count (Q : Fan d) (n : ℕ) :
    Fintype.card (Slot Q n) ≤ Fintype.card Q.Face * ((n + 1) ^ d * (n + d)) := by
  unfold Slot
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _F : Q.Face, (n + 1) ^ d * (n + d) := by
      refine sum_le_sum fun F _ => ?_
      rw [Fintype.card_prod, Fintype.card_fin]
      refine Nat.mul_le_mul ((number_of_coefficients _ _).trans ?_)
        (Nat.add_le_add_left F.j_le _)
      exact (Nat.pow_le_pow_left (Nat.le_succ n) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) ((Nat.sub_le _ _).trans F.j_le))
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

theorem label_count (Q : Fan d) (n : ℕ) :
    Fintype.card (Label Q n) = Fintype.card (Slot Q n) + 2 ^ d + 1 := by
  unfold Label
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Exact cost of the sparse comparison rows. The letters M, V, L,
K, U and X count monomials, slots, point labels, cube corners,
cone inequalities over all slots, and substitutions respectively. -/
def systemCount {R : Type} [CommSemiring R] (N D M V L K U X : R) : R :=
  let simplex := M * 3 + (1 + M + 1)
  let widths := N * (D * (3 + L * (L * 4)))
  let corners := K * (D * (1 + N + N * D))
  let supports := N * (V * ((1 + D + 1) + L * (1 + D + 1)))
  let cones := U * (1 + 1 + D)
  let tests := X * (1 + (M + 1) + V * (N + D))
  simplex + (widths + (corners + (supports + (cones + tests))))

/-- The arithmetic expression bounding the total number of rows and terms. -/
def countEstimate {R : Type} [CommSemiring R] (N S : R) (d : ℕ) : R :=
  let D : R := d
  let H := (2 * (2 * S) + 1) ^ d * (2 * S)
  let J := (2 * H + 1) ^ d
  let m := J * D + J * D + (1 + J * (J * J))
  let V := J ^ (d + 1) * ((N + 1) ^ d * (N + D))
  systemCount N D (N ^ d) V (V + 2 ^ d + 1) (2 ^ d) (V * (2 * (2 * H) + 1) ^ d)
    ((N + m + 1) ^ d)

/-- Number of scalar variables in a system with M input coefficients,
V slots and L retained point labels. -/
def columnCount {R : Type} [CommSemiring R] (N D M V L : R) : R :=
  M + (N * (L * D) + (V * D + (N * D + N * V)))

/-- Polynomial bound on the number of columns. -/
def columnEstimate {R : Type} [CommSemiring R] (N S : R) (d : ℕ) : R :=
  let D : R := d
  let H := (2 * (2 * S) + 1) ^ d * (2 * S)
  let J := (2 * H + 1) ^ d
  let V := J ^ (d + 1) * ((N + 1) ^ d * (N + D))
  columnCount N D (N ^ d) V (V + 2 ^ d + 1)

private theorem systemCount_mono {M V L U X M' V' L' U' X' : ℕ}
    (hM : M ≤ M') (hV : V ≤ V') (hL : L ≤ L') (hU : U ≤ U') (hX : X ≤ X') :
    systemCount n d M V L (2 ^ d) U X ≤ systemCount n d M' V' L' (2 ^ d) U' X' := by
  dsimp only [systemCount]
  gcongr

namespace GridAlgorithm

open Approximation.Program

variable {k : ℕ}

/-- The disjoint union of the five classes of scalar variables. -/
def columnEquiv (n d : ℕ) (j : Fin k → ℕ) :
    Column n d j ≃ MultiIndex n d ⊕ Fin n × Labels n d j × Fin d ⊕
      Slots n j × Fin d ⊕ Fin n × Fin d ⊕ Fin n × Slots n j where
  toFun
    | .input a => .inl a
    | .point i p l => .inr (.inl (i, p, l))
    | .normal p l => .inr (.inr (.inl (p, l)))
    | .width i l => .inr (.inr (.inr (.inl (i, l))))
    | .support i p => .inr (.inr (.inr (.inr (i, p))))
  invFun
    | .inl a => .input a
    | .inr (.inl (i, p, l)) => .point i p l
    | .inr (.inr (.inl (p, l))) => .normal p l
    | .inr (.inr (.inr (.inl (i, l)))) => .width i l
    | .inr (.inr (.inr (.inr (i, p)))) => .support i p
  left_inv x := by cases x <;> rfl
  right_inv := by rintro (_|_|_|_|_) <;> rfl

instance (n d : ℕ) (j : Fin k → ℕ) : Fintype (Column n d j) :=
  Fintype.ofEquiv _ (columnEquiv n d j).symm

theorem column_count (n d : ℕ) (j : Fin k → ℕ) :
    Fintype.card (Column n d j) =
      columnCount n d (Fintype.card (MultiIndex n d)) (Fintype.card (Slots n j))
        (Fintype.card (Labels n d j)) := by
  rw [Fintype.card_congr (columnEquiv n d j)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, columnCount]

private theorem coneCost {j : Fin k → ℕ} (p : Slots n j) (R : List (Fin d → ℤ)) :
    cost (R.flatMap fun u => Rows.le (.scalar 0) (linear p u)) = R.length * (1 + 1 + d) := by
  induction R with
  | nil => simp [cost]
  | cons u R ih =>
    rw [List.flatMap_cons]
    change cost (Rows.both _ _) = _
    rw [cost_both, ih, cost_le, List.length_cons, Nat.succ_mul, add_comm]
    simp [linear, Expr.scalar, length_sum, Expr.scale, Expr.atom]

/-- Every equation, every inequality and every monomial record on either
side is counted, with multiplicities. -/
theorem compile_cost (D : Data n m d k) :
    cost (compile D) =
      systemCount n d (Fintype.card (MultiIndex n d)) (Fintype.card (Slots n D.dim))
        (Fintype.card (Labels n d D.dim)) (2 ^ d)
        (∑ p : Slots n D.dim, (D.rows p.1).length) (Fintype.card (Sample (n + m) d)) := by
  have hc : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  simp only [compile, coneRows, cost_both, cost_all, coneCost, ← Finset.sum_mul]
  simp only [simplexRows, widthRows, cornerRows, supportRows, comparisonRow,
    cost_both, cost_all, cost_equal, cost_le, dot, linear, length_sum,
    Expr.scalar, Expr.atom, Expr.pair, Expr.scale, Expr.add, Expr.sub,
    List.length_map, List.length_append, List.length_cons, List.length_nil, sum_const,
    card_univ, smul_eq_mul, Fintype.card_fin, hc, systemCount]
  ring

theorem cost_bound {hs : 0 < s} {B : Fin m → Body d} {D : Data n m d k}
    (h : ValidData (gridFan d hs) D B) (hm : m ≤ testCount d s)
    (hr : ∀ i, (D.rows i).length ≤ (2 * (2 * gridRadius d s) + 1) ^ d) :
    cost (compile D) ≤ countEstimate n s d ∧
      Fintype.card (Column n d D.dim) ≤ columnEstimate n s d := by
  let V := ((2 * gridRadius d s + 1) ^ d) ^ (d + 1) * ((n + 1) ^ d * (n + d))
  have hv : Fintype.card (Slots n D.dim) ≤ V := by
    rw [← Fintype.card_congr h.slot]
    exact (slot_count _ n).trans (Nat.mul_le_mul_right _ (face_count (grid_bound hs)))
  have hu : ∑ p : Slots n D.dim, (D.rows p.1).length ≤ V * (2 * (2 * gridRadius d s) + 1) ^ d := by
    refine (sum_le_sum (fun p _ => hr p.1)).trans ?_
    rw [sum_const, card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hv
  have hx : Fintype.card (Sample (n + m) d) ≤ (n + testCount d s + 1) ^ d :=
    (sample_count _ _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.add_le_add_left hm n) 1) d)
  have hl : Fintype.card (Labels n d D.dim) ≤ V + 2 ^ d + 1 := by
    rw [← Fintype.card_congr h.label, label_count, Fintype.card_congr h.slot]
    gcongr
  rw [compile_cost, column_count]
  refine ⟨systemCount_mono (number_of_coefficients _ _) hv hl hu hx, ?_⟩
  exact Nat.add_le_add (number_of_coefficients _ _)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl))
      (Nat.add_le_add (Nat.mul_le_mul_right _ hv) (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ hv) _)))

end GridAlgorithm

end Papers.HeineShephard.Comparison

end

end
