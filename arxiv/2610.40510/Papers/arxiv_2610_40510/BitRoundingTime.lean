module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BitRounding
public import Papers.arxiv_2610_40510.BitData
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Bit cost of rounded squaring

After `i ≤ m` squarings, the numerator has at most `2m + 9` magnitude bits and the
exponent has at most `3i`. This bound applies even to malformed input data.
-/

public section
namespace Papers.arxiv_2610_40510.BitCounting.Dyadic

open Turing.MultiTapeTM ComputableInPolyTime

private lemma num_size {m : ℕ} {u : State} (h : Valid m u) :
    u.1.natAbs.size ≤ 2 * m + 9 := by
  have hp := grid_pos m
  obtain ⟨hl, hu⟩ := h
  rw [frac, le_div_iff₀ (by positivity)] at hl
  rw [frac, div_le_iff₀ (by positivity)] at hu
  have ha : (0 : ℤ) ≤ u.1 := by exact_mod_cast (show (0 : ℚ) ≤ u.1 by linarith)
  have hq : u.1 ≤ 4 * (4 * (grid m : ℤ)) := by exact_mod_cast hu
  have hb : u.1.natAbs ≤ 16 * grid m := by omega
  rw [Nat.size_le]
  refine lt_of_le_of_lt hb ?_
  rw [grid, show 2 * m + 9 = 5 + (2 * m + 4) by omega, pow_add 2 5]
  exact Nat.mul_lt_mul_of_pos_right (by decide : 16 < 2 ^ 5) (by positivity)

private lemma exponent_size (m : ℕ) (x : ℚ) (i : ℕ) :
    (run m x i).2.natAbs.size ≤ 3 * i := by
  induction i with
  | zero => simp [run, start, pack]
  | succ i ih =>
    let u := run m x i
    let e := (normalize (frac m u.1 ^ 2)).2
    have he : e.natAbs.size ≤ 2 := by
      unfold e normalize
      split_ifs <;> dsimp only <;> decide
    have hh := (Int.size_natAbs_mul_le 2 u.2).trans
      (Nat.add_le_add (show (2 : ℤ).natAbs.size ≤ 2 by decide) ih)
    rw [show run m x (i + 1) = step m u from Function.iterate_succ_apply' _ _ _]
    exact (Int.size_natAbs_add_le (2 * u.2) e).trans (by omega)

lemma state_length (m : ℕ) (x : ℚ) {i : ℕ} (hi : i ≤ m) :
    (encPair encIntBin encIntBin (run m x i)).length ≤ 7 * m + 22 := by
  rw [length_encPair, length_encIntBin, length_encIntBin]
  have := num_size (run_valid m x i)
  have := exponent_size m x i
  omega

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem pt_grid {m : γ → ℕ} (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => grid (m x)) enc encNat := by
  exact binary_pow' (.const 2) (unary_add' (unary_mul' (.const 2) hm) (.const 4))

@[fun_prop]
theorem pt_frac {m : γ → ℕ} {a : γ → ℤ} (hm : ComputableInPolyTime m enc encUnary)
    (ha : ComputableInPolyTime a enc encIntBin) :
    ComputableInPolyTime (fun x => frac (m x) (a x)) enc encRat :=
  rat_div' (rat_intCast.comp ha) (rat_mul' (.const 4) (rat_natCast.comp (pt_grid hm)))

@[fun_prop]
theorem pt_pack {m : γ → ℕ} {x : γ → ℚ} {e : γ → ℤ}
    (hm : ComputableInPolyTime m enc encUnary) (hx : ComputableInPolyTime x enc encRat)
    (he : ComputableInPolyTime e enc encIntBin) :
    ComputableInPolyTime (fun t => pack (m t) (x t) (e t)) enc (encPair encIntBin encIntBin) :=
  (rat_floor' (rat_mul' hx (rat_mul' (.const 4) (rat_natCast.comp (pt_grid hm))))).prod he

@[fun_prop]
theorem pt_normalize {y : γ → ℚ} (hy : ComputableInPolyTime y enc encRat) :
    ComputableInPolyTime (fun t => normalize (y t)) enc (encPair encRat encIntBin) := by
  unfold normalize
  fun_prop

theorem pt_step :
    ComputableInPolyTime (fun p : ℕ × State => step p.1 p.2)
      (encPair encUnary (encPair encIntBin encIntBin)) (encPair encIntBin encIntBin) := by
  unfold step
  dsimp only
  fun_prop

theorem pt_run {m : γ → ℕ} {x : γ → ℚ} (hm : ComputableInPolyTime m enc encUnary)
    (hx : ComputableInPolyTime x enc encRat) :
    ComputableInPolyTime (fun t => run (m t) (x t) (m t)) enc (encPair encIntBin encIntBin) := by
  refine iterateWith (step := step) hm hm ?_ pt_step
    (((PolyBounded.const 7).mul hm.polyBounded).add (.const 22)) ?_
  · unfold start
    fun_prop
  · exact fun t _ hi => state_length (m t) (x t) hi

end Papers.arxiv_2610_40510.BitCounting.Dyadic
