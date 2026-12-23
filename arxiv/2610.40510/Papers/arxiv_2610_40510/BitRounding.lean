module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repeated squaring with a binary exponent

The standalone interpolation lemma allows the polynomial degree to be exponential
in the number of Taylor coefficients. The value can therefore have exponentially
many integer digits. To return the value in scientific notation, we round down to
a dyadic grid after every squaring. Normalizing by a factor of four in either
direction keeps the significand between `1/4` and `4`. This converts the absolute
rounding error into a uniform relative error.
-/

public section
namespace Papers.arxiv_2610_40510.BitCounting.Dyadic

/-- A pair of signed binary integers stores the numerator and the exponent. -/
abbrev State := ℤ × ℤ

/-- Inverse of the per-step relative error. -/
@[expose] def grid (m : ℕ) : ℕ := 2 ^ (2 * m + 4)

/-- Decode the significand, leaving the binary exponent separate. -/
@[expose] def frac (m : ℕ) (a : ℤ) : ℚ := (a : ℚ) / (4 * (grid m : ℚ))

/-- Round the significand down on a grid with spacing `1/(4 grid)`. -/
@[expose] def pack (m : ℕ) (x : ℚ) (e : ℤ) : State :=
  ((x * (4 * (grid m : ℚ))).floor, e)

/-- The value used for the error analysis. The machine keeps the exponent in binary. -/
@[expose] def value (m : ℕ) (u : State) : ℚ := frac m u.1 * 2 ^ u.2

/-- Replace out-of-range initial data by a bounded value. -/
@[expose] def start (m : ℕ) (x : ℚ) : State :=
  pack m (if x < 1 / 4 then 1 else if 4 < x then 1 else x) 0

/-- Renormalize the square of a significand. -/
@[expose] def normalize (y : ℚ) : ℚ × ℤ :=
  if y < 1 / 4 then (4 * y, -2) else if 4 < y then (y / 4, 2) else (y, 0)

/-- One squaring and rounding step. -/
@[expose] def step (m : ℕ) (u : State) : State :=
  let t := normalize (frac m u.1 ^ 2)
  pack m t.1 (2 * u.2 + t.2)

/-- The result after `i` squarings with the grid for `m` steps. -/
@[expose] def run (m : ℕ) (x : ℚ) (i : ℕ) : State := (step m)^[i] (start m x)

/-- The significand stays in this interval at every step. -/
@[expose] def Valid (m : ℕ) (u : State) : Prop := 1 / 4 ≤ frac m u.1 ∧ frac m u.1 ≤ 4

lemma grid_pos (m : ℕ) : 0 < (grid m : ℚ) := by unfold grid; positivity

private lemma pack_spec (m : ℕ) (x : ℚ) (e : ℤ) (hl : 1 / 4 ≤ x) (hu : x ≤ 4) :
    Valid m (pack m x e) ∧
    (1 - 1 / (grid m : ℚ)) * (x * 2 ^ e) ≤ value m (pack m x e) ∧
    value m (pack m x e) ≤ x * 2 ^ e := by
  let D := (grid m : ℚ)
  have hD : 0 < D := grid_pos m
  let z := x * (4 * D)
  have hm : (grid m : ℤ) ≤ z.floor := by
    change (grid m : ℤ) ≤ ⌊z⌋
    rw [Int.le_floor, Int.cast_natCast]
    change D ≤ x * (4 * D)
    nlinarith
  have h1 : D ≤ (z.floor : ℚ) := by unfold D; exact_mod_cast hm
  have h2 : (z.floor : ℚ) ≤ z := Int.floor_le z
  have h3 : z < (z.floor : ℚ) + 1 := Int.lt_floor_add_one z
  have ha : frac m (pack m x e).1 = (z.floor : ℚ) / (4 * D) := rfl
  have hb : frac m (pack m x e).1 ≤ x :=
    ha.le.trans ((div_le_iff₀ (by positivity)).mpr h2)
  have hc : (1 - 1 / (grid m : ℚ)) * x ≤ frac m (pack m x e).1 := by
    rw [ha, le_div_iff₀ (by positivity)]
    change (1 - 1 / D) * x * (4 * D) ≤ _
    rw [show (1 - 1 / D) * x * (4 * D) = z - 4 * x by unfold z; field_simp]
    linarith
  refine ⟨⟨?_, hb.trans hu⟩, ?_, ?_⟩
  · rw [ha, le_div_iff₀ (by positivity)]
    linarith
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · exact mul_le_mul_of_nonneg_right hb (by positivity)

private lemma normalize_spec {x : ℚ} (hl : 1 / 4 ≤ x) (hu : x ≤ 4) :
    1 / 4 ≤ (normalize (x ^ 2)).1 ∧ (normalize (x ^ 2)).1 ≤ 4 ∧
    (normalize (x ^ 2)).1 * (2 : ℚ) ^ (normalize (x ^ 2)).2 = x ^ 2 := by
  unfold normalize
  split_ifs <;> norm_num [abs_of_nonneg (show 0 ≤ x by linarith)] <;> constructor
    <;> first | nlinarith | constructor <;> nlinarith

lemma start_valid (m : ℕ) (x : ℚ) : Valid m (start m x) := by
  unfold start
  refine (pack_spec m _ _ ?_ ?_).1 <;> split_ifs <;> linarith

lemma step_spec (m : ℕ) {u : State} (h : Valid m u) :
    Valid m (step m u) ∧
    (1 - 1 / (grid m : ℚ)) * value m u ^ 2 ≤ value m (step m u) ∧
    value m (step m u) ≤ value m u ^ 2 := by
  let t := normalize (frac m u.1 ^ 2)
  obtain ⟨hl, hu, he⟩ := normalize_spec h.1 h.2
  have hv : t.1 * (2 : ℚ) ^ (2 * u.2 + t.2) = value m u ^ 2 := by
    rw [zpow_add₀ (by norm_num), mul_comm ((2 : ℚ) ^ (2 * u.2)), ← mul_assoc, value,
      mul_pow, mul_comm (2 : ℤ), zpow_mul, zpow_ofNat]
    exact congrArg (· * _) he
  have hp := pack_spec m t.1 (2 * u.2 + t.2) hl hu
  rw [hv] at hp
  exact hp

lemma run_valid (m : ℕ) (x : ℚ) (i : ℕ) : Valid m (run m x i) := by
  induction i with
  | zero => exact start_valid m x
  | succ i ih =>
    rw [run, Function.iterate_succ_apply']
    exact (step_spec m ih).1

private lemma grid_inv_le (m : ℕ) : 1 / (grid m : ℚ) ≤ 1 := by
  rw [div_le_iff₀ (grid_pos m), one_mul]
  exact_mod_cast (show 0 < grid m by unfold grid; positivity)

private lemma error_power (m : ℕ) (x : ℚ) (hl : 1 / 4 ≤ x) (hu : x ≤ 4) (i : ℕ) :
    (1 - 1 / (grid m : ℚ)) ^ (2 ^ (i + 1) - 1 : ℕ) * x ^ (2 ^ i : ℕ) ≤
      value m (run m x i) ∧ value m (run m x i) ≤ x ^ (2 ^ i : ℕ) := by
  have hx : 0 ≤ x := by linarith
  have hg := sub_nonneg.mpr (grid_inv_le m)
  induction i with
  | zero =>
    have h := (pack_spec m x 0 hl hu).2
    have he : start m x = pack m x 0 := by
      rw [start, ite_eq_right (not_lt.mpr hl), ite_eq_right (not_lt.mpr hu)]
    simpa [run, he] using h
  | succ i ih =>
    let r := 1 - 1 / (grid m : ℚ)
    let k := 2 ^ (i + 1) - 1
    have hp : (0 : ℚ) ≤ r ^ k * x ^ (2 ^ i : ℕ) := mul_nonneg (pow_nonneg hg _) (by positivity)
    have hn : 2 ^ (i + 1 + 1) - 1 = k * 2 + 1 := by
      have : 0 < 2 ^ (i + 1) := by positivity
      unfold k
      rw [pow_succ 2 (i + 1)]
      omega
    rw [show run m x (i + 1) = step m (run m x i) from Function.iterate_succ_apply' _ _ _]
    obtain ⟨_, h1, h2⟩ := step_spec m (run_valid m x i)
    rw [hn, pow_succ r, pow_mul, pow_succ 2 i, pow_mul]
    constructor
    · refine le_trans ?_ ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hp ih.1 2) hg).trans h1)
      change (r ^ k) ^ 2 * r * _ ≤ r * _
      rw [mul_pow]
      exact le_of_eq (by ring)
    · exact h2.trans (pow_le_pow_left₀ (hp.trans ih.1) ih.2 2)

/-- Accumulated relative loss after all `m` squarings is at most `1/(8 * 2^m)`. -/
theorem run_bounds (m : ℕ) (x : ℚ) (hl : 1 / 4 ≤ x) (hu : x ≤ 4) :
    (1 - 1 / (8 * (2 : ℚ) ^ m)) * x ^ (2 ^ m : ℕ) ≤ value m (run m x m) ∧
      value m (run m x m) ≤ x ^ (2 ^ m : ℕ) := by
  obtain ⟨h1, h2⟩ := error_power m x hl hu m
  have hx : 0 ≤ x := by linarith
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1, h2⟩
  let k := 2 ^ (m + 1) - 1
  have hb : 1 - (k : ℚ) * (1 / (grid m : ℚ)) ≤ (1 - 1 / (grid m : ℚ)) ^ k := by
    simpa [sub_eq_add_neg, mul_comm] using
      one_add_mul_le_pow (show (-2 : ℚ) ≤ -(1 / (grid m : ℚ)) by linarith [grid_inv_le m]) k
  refine le_trans (sub_le_sub_left ?_ 1) hb
  have hk : (k : ℚ) ≤ 2 ^ (m + 1) := by exact_mod_cast (Nat.sub_le (2 ^ (m + 1)) 1)
  refine (mul_le_mul_of_nonneg_right hk (div_nonneg zero_le_one (grid_pos m).le)).trans_eq ?_
  rw [grid, Nat.cast_pow, Nat.cast_ofNat, pow_add, two_mul, pow_add, pow_succ]
  field_simp
  ring

end Papers.arxiv_2610_40510.BitCounting.Dyadic
