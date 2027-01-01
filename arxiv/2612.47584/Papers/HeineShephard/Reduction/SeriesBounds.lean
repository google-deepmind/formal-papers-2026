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

public import Papers.HeineShephard.Reduction.BinaryMoments
public import Papers.HeineShephard.Reduction.Directions

/-!
# Absolute convergence of the signed sums (6.8)

The factor 4 from the planar map is included in each weight. With the
maximum absolute column sum as matrix norm, the mass on a whole level
contracts by 1/2. This bound already holds before removing words ending
with the redundant zero.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix

open Binary Finset MixedVolume Matrix

/-- A list of four binary tile labels indexed by the digits. -/
abbrev Tiles := Digit → List Bool

/-- The ℓ¹ norm of a rational column. -/
def size (x : Column) := ∑ i, |x i|
/-- The maximum absolute column sum. -/
def columnNorm (P : Transition) := univ.sup' univ_nonempty (fun j => ∑ i, |P i j|)

private theorem size_smul (x : Column) {t : ℚ} (ht : 0 ≤ t) :
    size (t • x) = t * size x := by
  simp [size, abs_mul, abs_of_nonneg ht, mul_sum]

theorem size_mul (P : Transition) (x : Column) :
    size (P *ᵥ x) ≤ columnNorm P * size x := by
  unfold size
  refine (sum_le_sum (fun i _ => abs_sum_le_sum_abs (fun j => P i j * x j) univ)).trans ?_
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  simp_rw [abs_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (le_sup' (fun k => ∑ i, |P i k|) (mem_univ j)) (abs_nonneg _)

/-- Sum of the norms of the four transition matrices. -/
def L (U V : Tiles) := ∑ a, columnNorm (transition (U a) (V a))
/-- Common contraction factor for the signed series. -/
def r (U V : Tiles) := 1 / (8 * L U V)

variable (U V : Tiles)

theorem L_pos : 0 < L U V := by
  apply sum_pos (s := univ) _ univ_nonempty
  intro a _
  let P := transition (U a) (V a)
  have he : |P 0 0| = 1 := by simp [P, transition, update]
  have h := single_le_sum (f := fun i => |P i 0|) (fun _ _ => abs_nonneg _) (mem_univ 0)
  rw [he] at h
  exact (one_pos.trans_le h).trans_le
    (le_sup' (fun k => ∑ i, |P i k|) (mem_univ 0))

theorem r_pos : 0 < r U V := one_div_pos.mpr (mul_pos (by decide) (L_pos U V))

theorem contraction : 4 * r U V * L U V = 1 / 2 := by
  have h := (L_pos U V).ne'
  unfold r
  field_simp
  ring

open MixedVolume.RationalPrimrec in
private theorem norm_primrec {α : Type*} [Primcodable α] {P : α → Transition}
    (h : ∀ i j, RationalPrimrec fun x => P x i j) :
    RationalPrimrec fun x => columnNorm (P x) := by
  let f (j : Fin 6) (x : α) := ∑ i, |P x i j|
  have hf (j : Fin 6) : RationalPrimrec (f j) := finite_sum (fun i => (h i j).abs)
  suffices ∀ (s : Finset (Fin 6)) (hs : s.Nonempty),
      RationalPrimrec fun x => s.sup' hs (fun j => f j x) from this univ univ_nonempty
  intro s
  induction s using Finset.induction_on with
  | empty => intro hs; exact (not_nonempty_empty hs).elim
  | @insert j s hj ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simpa only [insert_empty_eq, sup'_singleton] using hf j
    have hu := ih hn
    apply ((((hf j).add hu).add ((hf j).sub hu).abs).div (const 2)).of_eq
    intro x
    rw [sup'_insert hn]
    change _ = max (f j x) _
    rcases le_total (f j x) (s.sup' hn fun i => f i x) with h' | h'
    · rw [max_eq_right h', abs_of_nonpos (sub_nonpos.mpr h')]
      ring
    · rw [max_eq_left h', abs_of_nonneg (sub_nonneg.mpr h')]
      ring

/-- The rational scale is primitive recursive in the four input pairs. -/
theorem r_primrec {α : Type*} [Primcodable α] {u v : α → Tiles}
    (hu : ∀ a, Primrec fun x => u x a) (hv : ∀ a, Primrec fun x => v x a) :
    RationalPrimrec fun x => r (u x) (v x) :=
  (RationalPrimrec.const 1).div ((RationalPrimrec.const 8).mul
    (RationalPrimrec.finite_sum fun a =>
      norm_primrec (P := fun x => transition (u x a) (v x a))
        (transition_primrec (hu a) (hv a))))

/-- The coefficient of the segment with normalized direction `dir w`. -/
def mass (w : Digits) : Column := (4 * r U V)^w.length • state U V w.reverse

theorem mass_cons (a : Digit) (w : Digits) :
    mass U V (a :: w) =
      (4 * r U V) • (transition (U a) (V a) *ᵥ mass U V w) := by
  simp only [mass, List.length_cons, List.reverse_cons, state, List.foldl_append,
    List.foldl_cons, List.foldl_nil, mulVec_smul, pow_succ', mul_smul]

theorem mass_first (w : Digits) (i : Fin 6) (hi : i < 5) : 0 < mass U V w i := by
  have hp (x : List Bool) : 0 < number x := by
    change 0 < value ([true] ++ x)
    rw [value_append, show value [true] = 1 from rfl]
    positivity
  have hr := r_pos U V
  rw [mass, Pi.smul_apply, smul_eq_mul, state_formula]
  apply mul_pos (by positivity)
  have hx := hp (U 1 ++ Machines.spell U w.reverse)
  have hy := hp (V 1 ++ Machines.spell V w.reverse)
  fin_cases i
  · exact one_pos
  · exact Nat.cast_pos.mpr hx
  · exact Nat.cast_pos.mpr hy
  · exact pow_pos (Nat.cast_pos.mpr hx) _
  · exact pow_pos (Nat.cast_pos.mpr hy) _
  · contradiction

theorem mass_last (w : Digits) : mass U V w 5 < 0 ↔
    U 1 ++ Machines.spell U w.reverse = V 1 ++ Machines.spell V w.reverse := by
  have hr := r_pos U V
  rw [mass, Pi.smul_apply, smul_eq_mul, ← match_iff]
  have hp : 0 < (4 * r U V)^w.length := by positivity
  simpa only [mul_zero] using mul_lt_mul_iff_right₀ hp (b := state U V w.reverse 5) (c := 0)

private def layer (k : ℕ) : Digit × List.Vector Digit k ≃ List.Vector Digit (k+1) where
  toFun p := List.Vector.cons p.1 p.2
  invFun v := (v.head, v.tail)
  left_inv := by intro p; simp
  right_inv := List.Vector.cons_head_tail

private theorem next (w : Digits) : (∑ a : Digit, size (mass U V (a :: w))) ≤
    1 / 2 * size (mass U V w) := by
  rw [← contraction U V, L, mul_sum, sum_mul]
  apply sum_le_sum
  intro a _
  have hr := r_pos U V
  rw [mass_cons, size_smul _ (by positivity), mul_assoc (4 * r U V)]
  exact mul_le_mul_of_nonneg_left (size_mul _ _) (by positivity)

/-- The absolute length bound at level k in the maximum norm, before filtering. -/
theorem level_estimate (k : ℕ) :
    (∑ w : List.Vector Digit k, size (mass U V w.val)) ≤
      (1 / 2)^k * size (mass U V []) := by
  induction k with
  | zero =>
    rw [sum_eq_single List.Vector.nil (fun w _ hw => (hw w.eq_nil).elim) (by simp)]
    simp [List.Vector.nil]
  | succ k ih =>
    rw [← Equiv.sum_comp (layer k), Fintype.sum_prod_type, sum_comm, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by norm_num))
    rw [mul_sum]
    exact sum_le_sum fun w _ => next U V w.val

theorem summable_size : Summable fun w : Digits => (size (mass U V w) : ℝ) := by
  let e : (Σ k : ℕ, List.Vector Digit k) ≃ Digits :=
    { toFun := fun p => p.2.val
      invFun := fun w => ⟨w.length, ⟨w, rfl⟩⟩
      left_inv := by rintro ⟨k, w, hw⟩; cases hw; rfl
      right_inv := by intro w; rfl }
  have hp (w : Digits) : 0 ≤ (size (mass U V w) : ℝ) := by
    unfold size
    positivity
  apply e.summable_iff.mp
  apply (summable_sigma_of_nonneg (fun p => hp (e p))).mpr
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  have hs := (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)).mul_right (size (mass U V []) : ℝ)
  apply Summable.of_nonneg_of_le (fun k => tsum_nonneg fun w => hp _) _ hs
  intro k
  rw [tsum_fintype]
  change (∑ w : List.Vector Digit k, (size (mass U V w.val) : ℝ)) ≤ _
  simpa using (Rat.cast_le (K := ℝ)).mpr (level_estimate U V k)

theorem summable_mass (i : Fin 6) : Summable fun w : Digits => |(mass U V w i : ℝ)| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun w => ?_) (summable_size U V)
  exact_mod_cast single_le_sum (f := fun j => |mass U V w j|) (fun _ _ => abs_nonneg _) (mem_univ i)

end Papers.HeineShephard.Arithmetic.Radix
end
