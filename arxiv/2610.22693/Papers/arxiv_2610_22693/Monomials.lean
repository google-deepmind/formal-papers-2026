/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Gadgets

/-!
# Squares, multiplication, and monomials (arXiv:2610.22693v1, Proposition 4.6, Lemma B.3)

The sawtooth construction of the square function and its polarization into products and
monomials, with tracked parameter magnitudes.

## Differences from the paper's proofs

* Lemma B.3: the bound `0 ≤ S_r(x) - x² ≤ 4^{-(r+1)}` is proved from the identity
  `S_r(x) - x² = 4^{-r} (τ_r(x) - τ_r(x)²)` on `[0, 1]` (by induction from
  `x - x² = τ(x)/4 + (τ(x) - τ(x)²)/4`), not from the interpolation property of `S_r`. The
  CPwL realization of `(S_q, τ_q)` is proved inline rather than through Lemma A.3.
* Proposition 4.6: the three square networks of a multiplication run as copies inside one block
  network, and the clipping is folded into the readout.
-/


public section

noncomputable section

open ReluNetwork
open scoped Matrix

namespace Papers.arxiv_2610_22693

/-! ### One ReLU layer -/

/-- One ReLU layer `z ↦ (σ(∑ₖ A u k zₖ - s u))_u`. -/
private def reluLayer {ι κ : Type*} [Fintype ι] (A : κ → ι → ℝ) (s : κ → ℝ) (z : ι → ℝ) :
    κ → ℝ :=
  fun u ↦ Real.relu (∑ k, A u k * z k - s u)

/-! ### The tent map, sawtooth, and the interpolant of `x²` -/

/-- The tent map `τ(x) = 2σ(x) - 4σ(x - 1/2) + 2σ(x - 1)`. -/
private def tent (x : ℝ) : ℝ :=
  2 * Real.relu x - 4 * Real.relu (x - 1 / 2) + 2 * Real.relu (x - 1)

private lemma tent_of_le_half {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : tent x = 2 * x := by
  rw [tent, Real.relu_of_nonneg h0, Real.relu_of_nonpos (by linarith),
    Real.relu_of_nonpos (by linarith)]; ring

private lemma tent_of_half_le {x : ℝ} (h : 1 / 2 ≤ x) (h1 : x ≤ 1) : tent x = 2 - 2 * x := by
  rw [tent, Real.relu_of_nonneg (by linarith), Real.relu_of_nonneg (by linarith),
    Real.relu_of_nonpos (by linarith)]; ring

private lemma tent_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : tent x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  rcases le_total x (1 / 2) with h | h
  · rw [tent_of_le_half h0 h]; constructor <;> linarith
  · rw [tent_of_half_le h h1]; constructor <;> linarith

private lemma tent_zero : tent 0 = 0 := by
  rw [tent_of_le_half le_rfl (by norm_num)]; ring

private lemma abs_tent_sub_le {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : |tent a - tent b| ≤ 2 * |a - b| := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  rw [abs_sub_le_iff]
  rcases le_total a (1 / 2) with h | h <;> rcases le_total b (1 / 2) with h' | h'
  · rw [tent_of_le_half ha0 h, tent_of_le_half hb0 h']; constructor <;> linarith
  · rw [tent_of_le_half ha0 h, tent_of_half_le h' hb1]; constructor <;> linarith
  · rw [tent_of_half_le h ha1, tent_of_le_half hb0 h']; constructor <;> linarith
  · rw [tent_of_half_le h ha1, tent_of_half_le h' hb1]; constructor <;> linarith

/-- The `k`-fold sawtooth `τ_k = τ ∘ ⋯ ∘ τ`. -/
private def saw (k : ℕ) : ℝ → ℝ := tent^[k]

private lemma saw_mem (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    saw k x ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [saw, Function.iterate_succ_apply']; exact tent_mem ih

private lemma saw_zero_right (k : ℕ) : saw k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [saw, Function.iterate_succ_apply', ← saw, ih, tent_zero]

private lemma abs_saw_sub_le (k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : |saw k a - saw k b| ≤ 2 ^ k * |a - b| := by
  induction k with
  | zero => simp [saw]
  | succ k ih =>
    rw [saw, Function.iterate_succ_apply', Function.iterate_succ_apply', ← saw, pow_succ]
    calc |tent (saw k a) - tent (saw k b)| ≤ 2 * |saw k a - saw k b| :=
          abs_tent_sub_le (saw_mem k ha) (saw_mem k hb)
      _ ≤ 2 * (2 ^ k * |a - b|) := by gcongr
      _ = 2 ^ k * 2 * |a - b| := by ring

/-- The correction `∑_{i=1}^r 4^{-i} τ_i(x)`, so that `S_r(x) = x - sawSum r x`. -/
private def sawSum (r : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range r, (1 / 4 : ℝ) ^ (k + 1) * saw (k + 1) x

private lemma tent_identity {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x - x ^ 2 = tent x / 4 + (tent x - tent x ^ 2) / 4 := by
  obtain ⟨h0, h1⟩ := hx
  rcases le_total x (1 / 2) with h | h
  · rw [tent_of_le_half h0 h]; ring
  · rw [tent_of_half_le h h1]; ring

private lemma sawSum_identity (r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x - sawSum r x - x ^ 2 = (1 / 4 : ℝ) ^ r * (saw r x - saw r x ^ 2) := by
  induction r with
  | zero => simp [sawSum, saw]
  | succ r ih =>
    have h1 := tent_identity (saw_mem r hx)
    rw [sawSum, Finset.sum_range_succ, ← sawSum, saw, Function.iterate_succ_apply', ← saw]
    rw [show x - (sawSum r x + (1 / 4 : ℝ) ^ (r + 1) * tent (saw r x)) - x ^ 2 =
      (x - sawSum r x - x ^ 2) - (1 / 4 : ℝ) ^ (r + 1) * tent (saw r x) by ring, ih, pow_succ]
    linear_combination (1 / 4 : ℝ) ^ r * h1

private lemma sawSum_bounds (r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ x - sawSum r x - x ^ 2 ∧ x - sawSum r x - x ^ 2 ≤ (1 / 4 : ℝ) ^ r / 4 := by
  rw [sawSum_identity r hx]
  obtain ⟨h0, h1⟩ := saw_mem r hx
  have hp : (0 : ℝ) < (1 / 4) ^ r := by positivity
  constructor
  · exact mul_nonneg hp.le (by nlinarith)
  · have h4 : saw r x - saw r x ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (saw r x - 1 / 2)]
    have := mul_le_mul_of_nonneg_left h4 hp.le
    linarith

private lemma sawSum_nonneg (r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ sawSum r x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (saw_mem _ hx).1

private lemma sawSum_block (a q : ℕ) (x : ℝ) :
    sawSum (a * q + q) x = sawSum (a * q) x + (1 / 4 : ℝ) ^ (a * q) * sawSum q (saw (a * q) x) := by
  unfold sawSum
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [saw]
  rw [show a * q + k + 1 = (k + 1) + a * q by ring, Function.iterate_add_apply,
    pow_add, pow_add]
  ring

/-! ### Continuous piecewise-linear functions on a uniform grid as hinge sums -/

/-- `f` is affine on each cell `[j/n, (j+1)/n]`, `j < n`. -/
private def PwAff (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ j < n, ∃ a b : ℝ, ∀ y ∈ Set.Icc ((j : ℝ) / n) ((j + 1) / n), f y = a * y + b

private lemma saw_pwAff : ∀ i p : ℕ, PwAff (2 ^ (i + p)) (saw i)
  | 0, p => fun j _ ↦ ⟨1, 0, fun y _ ↦ by simp [saw]⟩
  | i + 1, p => by
    intro j hj
    set M : ℕ := 2 ^ (i + p) with hM
    have hM2 : 2 ^ (i + 1 + p) = 2 * M := by
      rw [hM, show i + 1 + p = (i + p) + 1 by ring, pow_succ]; ring
    have hMpos : (0 : ℝ) < M := by positivity
    rw [hM2] at hj
    have cell : ∀ y ∈ Set.Icc ((j : ℝ) / ((2 * M : ℕ) : ℝ)) ((j + 1) / ((2 * M : ℕ) : ℝ)),
        (j : ℝ) ≤ 2 * M * y ∧ 2 * M * y ≤ (j : ℝ) + 1 := by
      intro y hy
      push_cast at hy
      constructor
      · have := hy.1; rw [div_le_iff₀ (by positivity)] at this; linarith
      · have := hy.2; rw [le_div_iff₀ (by positivity)] at this; linarith
    have hsaw : ∀ y, saw (i + 1) y = saw i (tent y) := fun y ↦ by
      rw [saw, Function.iterate_succ_apply]; rfl
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [hM2]
    by_cases hjM : j < M
    · obtain ⟨a, b, hab⟩ := saw_pwAff i p j hjM
      have hjM' : (j : ℝ) + 1 ≤ M := by exact_mod_cast hjM
      refine ⟨2 * a, b, fun y hy ↦ ?_⟩
      obtain ⟨h1, h2⟩ := cell y hy
      have hy0 : 0 ≤ y := by nlinarith
      have hy1 : y ≤ 1 / 2 := by nlinarith
      rw [hsaw, tent_of_le_half hy0 hy1, hab]
      · ring
      · constructor
        · rw [div_le_iff₀ hMpos]; linarith
        · rw [le_div_iff₀ hMpos]; linarith
    · obtain ⟨j', hj'⟩ : ∃ j', j' + j + 1 = 2 * M := ⟨2 * M - j - 1, by omega⟩
      have hj'M : j' < M := by omega
      have hj'R : (j' : ℝ) + j + 1 = 2 * M := by exact_mod_cast hj'
      have hMj : (M : ℝ) ≤ j := by exact_mod_cast (not_lt.1 hjM)
      obtain ⟨a, b, hab⟩ := saw_pwAff i p j' hj'M
      refine ⟨-2 * a, 2 * a + b, fun y hy ↦ ?_⟩
      obtain ⟨h1, h2⟩ := cell y hy
      have hy0 : 1 / 2 ≤ y := by nlinarith
      have hy1 : y ≤ 1 := by nlinarith
      rw [hsaw, tent_of_half_le hy0 hy1, hab]
      · ring
      · constructor
        · rw [div_le_iff₀ hMpos]; linarith
        · rw [le_div_iff₀ hMpos]; linarith

private lemma pwAff_sum {n : ℕ} {g : ℕ → ℝ → ℝ} (s : Finset ℕ)
    (h : ∀ k ∈ s, PwAff n (g k)) : PwAff n (fun y ↦ ∑ k ∈ s, g k y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun j _ ↦ ⟨0, 0, fun y _ ↦ by simp⟩
  | insert k s hks ih =>
    intro j hj
    obtain ⟨a, b, hab⟩ := h k (Finset.mem_insert_self k s) j hj
    obtain ⟨a', b', hab'⟩ := ih (fun k' hk' ↦ h k' (Finset.mem_insert_of_mem hk')) j hj
    refine ⟨a + a', b + b', fun y hy ↦ ?_⟩
    have h2 : ∑ k ∈ s, g k y = a' * y + b' := hab' y hy
    simp only [Finset.sum_insert hks]
    rw [hab y hy, h2]; ring

private lemma sawSum_pwAff (q : ℕ) : PwAff (2 ^ q) (sawSum q) := by
  refine pwAff_sum _ fun k hk j hj ↦ ?_
  have hkq : k + 1 ≤ q := Finset.mem_range.1 hk
  have := saw_pwAff (k + 1) (q - (k + 1))
  rw [Nat.add_sub_cancel' hkq] at this
  obtain ⟨a, b, hab⟩ := this j hj
  exact ⟨(1 / 4) ^ (k + 1) * a, (1 / 4) ^ (k + 1) * b, fun y hy ↦ by rw [hab y hy]; ring⟩

private lemma abs_sawSum_sub_le (q : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : |sawSum q a - sawSum q b| ≤ q * |a - b| := by
  rw [sawSum, sawSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range q, |(1 / 4 : ℝ) ^ (k + 1) * saw (k + 1) a -
        (1 / 4) ^ (k + 1) * saw (k + 1) b|
      ≤ ∑ k ∈ Finset.range q, |a - b| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
        calc (1 / 4 : ℝ) ^ (k + 1) * |saw (k + 1) a - saw (k + 1) b|
            ≤ (1 / 4) ^ (k + 1) * (2 ^ (k + 1) * |a - b|) := by
              gcongr; exact abs_saw_sub_le _ ha hb
          _ = (1 / 2) ^ (k + 1) * |a - b| := by
              rw [← mul_assoc, ← mul_pow]; norm_num
          _ ≤ 1 * |a - b| := by
              gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
          _ = |a - b| := one_mul _
    _ = q * |a - b| := by simp

/-- Slope of `f` on the cell `[j/n, (j+1)/n]`. -/
private def slope (n : ℕ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  n * (f ((j + 1) / n) - f (j / n))

/-- Hinge coefficients: slope increments of `f` at the knots `j/n`. -/
private def hcoef (n : ℕ) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => slope n f 0
  | j + 1 => slope n f (j + 1) - slope n f j

private lemma hcoef_sum {n : ℕ} (hn : n ≠ 0) (f : ℝ → ℝ) (y : ℝ) : ∀ k : ℕ,
    ∑ j ∈ Finset.range (k + 1), hcoef n f j * (y - j / n) =
      slope n f k * (y - k / n) + f (k / n) - f 0
  | 0 => by simp [hcoef]
  | k + 1 => by
    rw [Finset.sum_range_succ, hcoef_sum hn f y k]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [hcoef, slope]
    push_cast
    field_simp
    ring

private lemma exists_cell {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < n, (k : ℝ) / n ≤ y ∧ y ≤ (k + 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_eq_of_le hy.2 with h | h
  · refine ⟨⌊y * n⌋₊, ?_, ?_, ?_⟩
    · exact (Nat.floor_lt (by nlinarith [hy.1])).2 (by nlinarith)
    · rw [div_le_iff₀ hn']; exact Nat.floor_le (by nlinarith [hy.1])
    · rw [le_div_iff₀ hn']; exact (Nat.lt_floor_add_one _).le
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · rw [h, div_le_one hn']; exact_mod_cast Nat.sub_le n 1
    · rw [h, le_div_iff₀ hn', Nat.cast_sub (by omega)]; push_cast; linarith

/-- A function that is affine on each cell of the uniform grid of mesh `1/n` is, on `[0, 1]`,
the hinge sum `f(0) + ∑ⱼ cⱼ σ(y - j/n)`. -/
private lemma hinge_expand {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : PwAff n f) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f y = f 0 + ∑ j : Fin n, hcoef n f j * Real.relu (y - j / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨k, hk, hk1, hk2⟩ := exists_cell hn hy
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ hcoef n f j * Real.relu (y - j / n)) n,
    ← Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ n by omega)]
  have hzero : ∑ j ∈ Finset.Ico (k + 1) n, hcoef n f j * Real.relu (y - j / n) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj : ((k : ℝ) + 1) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [Real.relu_of_nonpos, mul_zero]
    have : (k + 1 : ℝ) / n ≤ j / n := div_le_div_of_nonneg_right hj hn'.le
    linarith
  have hpos : ∑ j ∈ Finset.range (k + 1), hcoef n f j * Real.relu (y - j / n) =
      ∑ j ∈ Finset.range (k + 1), hcoef n f j * (y - j / n) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Real.relu_of_nonneg]
    have : (j : ℝ) / n ≤ k / n := div_le_div_of_nonneg_right hj hn'.le
    linarith
  rw [hzero, add_zero, hpos, hcoef_sum hn.ne' f y k]
  obtain ⟨a, b, hab⟩ := hf k hk
  have hkk : (k : ℝ) / n ≤ (k + 1) / n := div_le_div_of_nonneg_right (by linarith) hn'.le
  rw [slope, hab y ⟨hk1, hk2⟩, hab (k / n) ⟨le_rfl, hkk⟩, hab ((k + 1) / n) ⟨hkk, le_rfl⟩]
  field_simp
  ring

private lemma abs_hcoef_le {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} {A : ℝ}
    (hlip : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, |f a - f b| ≤ A * |a - b|)
    {j : ℕ} (hj : j < n) : |hcoef n f j| ≤ 2 * A := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : ∀ i < n, |slope n f i| ≤ A := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hmem1 : ((i : ℝ) + 1) / n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn').2 hi'⟩
    have hmem2 : (i : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn').2 (by linarith)⟩
    have := hlip _ hmem1 _ hmem2
    rw [show ((i : ℝ) + 1) / n - i / n = 1 / n by ring,
      abs_of_pos (show (0 : ℝ) < 1 / n by positivity)] at this
    rw [slope, abs_mul, abs_of_pos hn']
    calc (n : ℝ) * |f ((i + 1) / n) - f (i / n)| ≤ n * (A * (1 / n)) := by gcongr
      _ = A := by field_simp
  have hA : 0 ≤ A := (abs_nonneg _).trans (hs 0 hn)
  cases j with
  | zero => simp only [hcoef]; linarith [hs 0 hn]
  | succ j =>
    simp only [hcoef]
    calc |slope n f (j + 1) - slope n f j| ≤ |slope n f (j + 1)| + |slope n f j| :=
          abs_sub _ _
      _ ≤ A + A := add_le_add (hs _ hj) (hs _ (by omega))
      _ = 2 * A := by ring

/-! ### The block network of Lemma B.3

Each block uses one hidden layer for the hinges `σ(yᵢ - j/2^q)` (and carries `σ(aᵢ)`, `σ(xₖ)`),
and one hidden layer for the updated state `(aᵢ - 4^{-ℓq}(yᵢ - S_q(yᵢ)), τ_q(yᵢ))`. The
network runs `c` copies in parallel and carries `D` further coordinates. -/

/-- First hidden layer of a block. -/
private abbrev Hid1 (c n D : ℕ) := (Fin c × (Fin n ⊕ Unit)) ⊕ Fin D

/-- Block state: `(aᵢ)`, `(yᵢ)`, and the carried coordinates. -/
private abbrev Hid2 (c D : ℕ) := (Fin c ⊕ Fin c) ⊕ Fin D

/-- The state coordinate read by a unit of the first hidden layer. -/
private def sel {c n D : ℕ} : Hid1 c n D → Hid2 c D
  | .inl (i, .inl _) => .inl (.inr i)
  | .inl (i, .inr _) => .inl (.inl i)
  | .inr k => .inr k

private def sel1 {c n D : ℕ} (h : Hid1 c n D) (u : Hid2 c D) : ℝ :=
  if u = sel h then 1 else 0

private def shift1 {c n D : ℕ} : Hid1 c n D → ℝ
  | .inl (_, .inl j) => (j : ℝ) / n
  | _ => 0

private def cT (q : ℕ) (j : Fin (2 ^ q)) : ℝ := hcoef (2 ^ q) (saw q) j

private def cF (q : ℕ) (j : Fin (2 ^ q)) : ℝ := hcoef (2 ^ q) (sawSum q) j

private def A2 {c D : ℕ} (q ℓ : ℕ) : Hid2 c D → Hid1 c (2 ^ q) D → ℝ
  | .inl (.inl i), .inl (i', .inl j) => if i = i' then -((1 / 4 : ℝ) ^ (ℓ * q) * cF q j) else 0
  | .inl (.inl i), .inl (i', .inr _) => if i = i' then 1 else 0
  | .inl (.inr i), .inl (i', .inl j) => if i = i' then cT q j else 0
  | .inr k, .inr k' => if k = k' then 1 else 0
  | _, _ => 0

/-- `m` further blocks (the next one with index `ℓ`), followed by the readout `K`. -/
private def blockNet {c D d' : ℕ} (q : ℕ) (K : (Hid2 c D → ℝ) → Fin d' → ℝ) :
    ℕ → ℕ → (Hid2 c D → ℝ) → Fin d' → ℝ
  | 0, _ => K
  | m + 1, ℓ => fun s ↦
      blockNet q K m (ℓ + 1) (reluLayer (A2 q ℓ) 0 (reluLayer sel1 shift1 s))

/-- The full network: the first block reads its state linearly from the input via `P`. -/
private def fullNet {ι : Type*} [Fintype ι] {c D d' : ℕ} (q : ℕ)
    (K : (Hid2 c D → ℝ) → Fin d' → ℝ) (m : ℕ) (P : Hid2 c D → ι → ℝ) (z : ι → ℝ) :
    Fin d' → ℝ :=
  blockNet q K m 1 (reluLayer (A2 q 0) 0 (reluLayer (fun h v ↦ P (sel h) v) shift1 z))

private lemma abs_cT_le (q : ℕ) (j : Fin (2 ^ q)) : |cT q j| ≤ 2 * 2 ^ q := by
  have := abs_hcoef_le (n := 2 ^ q) (f := saw q) (A := 2 ^ q) (by positivity)
    (fun a ha b hb ↦ abs_saw_sub_le q ha hb) j.2
  simpa [cT] using this

private lemma abs_cF_le (q : ℕ) (j : Fin (2 ^ q)) : |cF q j| ≤ 2 * 2 ^ q := by
  have := abs_hcoef_le (n := 2 ^ q) (f := sawSum q) (A := q) (by positivity)
    (fun a ha b hb ↦ abs_sawSum_sub_le q ha hb) j.2
  have hq : (q : ℝ) ≤ 2 ^ q := by exact_mod_cast (Nat.lt_two_pow_self).le
  simp only [cF]; linarith

private lemma abs_A2_le {c D : ℕ} (q ℓ : ℕ) (u : Hid2 c D) (h : Hid1 c (2 ^ q) D) :
    |A2 q ℓ u h| ≤ 2 * 2 ^ q := by
  have h1 : (1 : ℝ) ≤ 2 * 2 ^ q := by
    have : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    linarith
  rcases u with (i | i) | k <;> rcases h with ⟨i', j | _⟩ | k' <;> simp only [A2] <;>
    try split_ifs
  all_goals first
    | exact abs_cT_le q j
    | (rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
       calc (1 / 4 : ℝ) ^ (ℓ * q) * |cF q j| ≤ 1 * |cF q j| := by
              gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
         _ ≤ 2 * 2 ^ q := by rw [one_mul]; exact abs_cF_le q j)
    | simp [h1]

private lemma abs_shift1_le {c n D : ℕ} (h : Hid1 c n D) : |shift1 h| ≤ 1 := by
  rcases h with ⟨i, j | _⟩ | k <;> simp only [shift1]
  · have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
    rw [abs_of_nonneg (by positivity), div_le_one hn]
    exact_mod_cast j.2.le
  all_goals simp

private lemma abs_sel1_le {c n D : ℕ} (h : Hid1 c n D) (u : Hid2 c D) : |sel1 h u| ≤ 1 := by
  unfold sel1; split_ifs <;> simp

private lemma monNet_blockNet {c D d' N d₀ : ℕ} {B : ℝ} (q : ℕ) (hqB : 2 * 2 ^ q ≤ B)
    (hN1 : c * (2 ^ q + 1) + D ≤ N) (hN2 : 2 * c + D ≤ N)
    {K : (Hid2 c D → ℝ) → Fin d' → ℝ} (hK : NetOn (Fintype.equivFin (Hid2 c D)) d' N d₀ B K) :
    ∀ m ℓ, NetOn (Fintype.equivFin (Hid2 c D)) d' N (d₀ + 2 * m) B (blockNet q K m ℓ) := by
  have h1 : (1 : ℝ) ≤ B := by
    have : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    linarith
  intro m
  induction m with
  | zero => exact fun _ ↦ hK
  | succ m ih =>
    intro ℓ
    have h := netOn_cons (Fintype.equivFin (Hid2 c D))
      (netOn_cons (Fintype.equivFin (Hid1 c (2 ^ q) D)) (ih (ℓ + 1))
        (by simp only [Fintype.card_sum,
            Fintype.card_fin]; linarith) (A2 q ℓ) 0 (fun u k ↦ (abs_A2_le q ℓ u k).trans hqB)
        (fun _ ↦ by simp only [Pi.zero_apply, abs_zero]; linarith))
      (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_unique]; linarith) sel1 shift1 (fun u k ↦ (abs_sel1_le u k).trans h1)
      (fun u ↦ (abs_shift1_le u).trans h1)
    rw [show d₀ + 2 * (m + 1) = d₀ + 2 * m + 1 + 1 by ring]
    exact h

private lemma monNet_fullNet {ι : Type*} [Fintype ι] {d c D d' N d₀ : ℕ} {B : ℝ}
    (e : ι ≃ Fin d) (q : ℕ) (hqB : 2 * 2 ^ q ≤ B)
    (hN1 : c * (2 ^ q + 1) + D ≤ N) (hN2 : 2 * c + D ≤ N)
    {K : (Hid2 c D → ℝ) → Fin d' → ℝ} (hK : NetOn (Fintype.equivFin (Hid2 c D)) d' N d₀ B K)
    (m : ℕ) (P : Hid2 c D → ι → ℝ) (hP : ∀ u v, |P u v| ≤ B) :
    NetOn e d' N (d₀ + 2 * m + 2) B (fullNet q K m P) := by
  have h1 : (1 : ℝ) ≤ B := by
    have : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    linarith
  exact netOn_cons e
    (netOn_cons (Fintype.equivFin (Hid1 c (2 ^ q) D))
      (monNet_blockNet q hqB hN1 hN2 hK m 1)
      (by simp only [Fintype.card_sum,
          Fintype.card_fin]; linarith) (A2 q 0) 0 (fun u k ↦ (abs_A2_le q 0 u k).trans hqB)
      (fun _ ↦ by simp only [Pi.zero_apply, abs_zero]; linarith))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unique]; linarith)
      _ shift1 (fun u k ↦ hP _ _) (fun u ↦ (abs_shift1_le u).trans h1)

/-! #### Semantics of the block network on `[0, 1]` -/

/-- The block state after `ℓ` blocks started from `(t, t)`: `(S_{ℓq}(tᵢ), τ_{ℓq}(tᵢ))`. -/
private def stateOf {c D : ℕ} (q ℓ : ℕ) (t : Fin c → ℝ) (x : Fin D → ℝ) : Hid2 c D → ℝ :=
  Sum.elim (Sum.elim (fun i ↦ t i - sawSum (ℓ * q) (t i)) (fun i ↦ saw (ℓ * q) (t i))) x

private lemma reluLayer_apply {ι κ : Type*} [Fintype ι] (A : κ → ι → ℝ) (s : κ → ℝ)
    (z : ι → ℝ) (u : κ) : reluLayer A s z u = Real.relu (∑ k, A u k * z k - s u) := rfl

private lemma reluLayer_sel1 {c n D : ℕ} (s : Hid2 c D → ℝ) (h : Hid1 c n D) :
    reluLayer sel1 shift1 s h = Real.relu (s (sel h) - shift1 h) := by
  simp [reluLayer, sel1]

private lemma sum_A2_a {c D : ℕ} (q ℓ : ℕ) (H : Hid1 c (2 ^ q) D → ℝ) (i : Fin c) :
    ∑ h, A2 q ℓ (.inl (.inl i)) h * H h =
      H (.inl (i, .inr ())) - (1 / 4 : ℝ) ^ (ℓ * q) * ∑ j, cF q j * H (.inl (i, .inl j)) := by
  simp only [A2, one_div, inv_pow, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul, neg_mul,
      mul_assoc, zero_mul, Finset.sum_ite_irrel, Finset.sum_neg_distrib, Finset.sum_const_zero,
      Finset.univ_unique, PUnit.default_eq_unit, one_mul, Finset.sum_singleton,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_zero,
      Finset.mul_sum]
  ring

private lemma sum_A2_y {c D : ℕ} (q ℓ : ℕ) (H : Hid1 c (2 ^ q) D → ℝ) (i : Fin c) :
    ∑ h, A2 q ℓ (.inl (.inr i)) h * H h = ∑ j, cT q j * H (.inl (i, .inl j)) := by
  simp [A2, Fintype.sum_sum_type, Fintype.sum_prod_type]

private lemma sum_A2_x {c D : ℕ} (q ℓ : ℕ) (H : Hid1 c (2 ^ q) D → ℝ) (k : Fin D) :
    ∑ h, A2 q ℓ (.inr k) h * H h = H (.inr k) := by
  simp [A2, Fintype.sum_sum_type]

private lemma sum_cT_eq (q : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j : Fin (2 ^ q), cT q j * Real.relu (y - ((j : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) = saw q y := by
  have h := hinge_expand (n := 2 ^ q) (by positivity) (by simpa using saw_pwAff q 0) hy
  rw [saw_zero_right, zero_add] at h
  exact h.symm

private lemma sum_cF_eq (q : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j : Fin (2 ^ q), cF q j * Real.relu (y - ((j : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) =
      sawSum q y := by
  have h := hinge_expand (n := 2 ^ q) (by positivity) (sawSum_pwAff q) hy
  rw [show sawSum q 0 = 0 by simp [sawSum, saw_zero_right], zero_add] at h
  exact h.symm

private lemma block_step {c D : ℕ} (q ℓ : ℕ) {t : Fin c → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) {x : Fin D → ℝ} (hx : ∀ k, 0 ≤ x k) :
    reluLayer (A2 q ℓ) 0 (reluLayer sel1 shift1 (stateOf q ℓ t x)) = stateOf q (ℓ + 1) t x := by
  funext u
  have hy : ∀ i, saw (ℓ * q) (t i) ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ saw_mem _ (ht i)
  rcases u with (i | i) | k
  · have ha := (sawSum_bounds (ℓ * q) (ht i)).1
    have hb := (sawSum_bounds ((ℓ + 1) * q) (ht i)).1
    rw [reluLayer_apply, sum_A2_a]
    simp only [reluLayer_sel1, sel, shift1, stateOf, Sum.elim_inl, Sum.elim_inr, sub_zero,
      Pi.zero_apply]
    rw [Real.relu_of_nonneg (show 0 ≤ t i - sawSum (ℓ * q) (t i) by nlinarith [sq_nonneg (t i)]),
      sum_cF_eq q (hy i),
      show (ℓ + 1) * q = ℓ * q + q by ring, sawSum_block, ← sub_sub]
    rw [show (ℓ + 1) * q = ℓ * q + q by ring, sawSum_block, ← sub_sub] at hb
    exact Real.relu_of_nonneg (by nlinarith [sq_nonneg (t i)])
  · rw [reluLayer_apply, sum_A2_y]
    simp only [reluLayer_sel1, sel, shift1, stateOf, Sum.elim_inl, Sum.elim_inr, sub_zero,
      Pi.zero_apply]
    rw [sum_cT_eq q (hy i), Real.relu_of_nonneg (saw_mem _ (hy i)).1, saw, saw, saw,
      show (ℓ + 1) * q = q + ℓ * q by ring, Function.iterate_add_apply]
  · rw [reluLayer_apply, sum_A2_x]
    simp only [reluLayer_sel1, sel, shift1, stateOf, Sum.elim_inr, sub_zero, Pi.zero_apply]
    rw [Real.relu_of_nonneg (hx k), Real.relu_of_nonneg (hx k)]

private lemma blockNet_stateOf {c D d' : ℕ} (q : ℕ) (K : (Hid2 c D → ℝ) → Fin d' → ℝ)
    {t : Fin c → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) {x : Fin D → ℝ} (hx : ∀ k, 0 ≤ x k) :
    ∀ m ℓ, blockNet q K m ℓ (stateOf q ℓ t x) = K (stateOf q (ℓ + m) t x)
  | 0, ℓ => rfl
  | m + 1, ℓ => by
    dsimp only [blockNet]
    rw [block_step q ℓ ht hx, blockNet_stateOf q K ht hx m (ℓ + 1),
      show ℓ + 1 + m = ℓ + (m + 1) by ring]

private lemma fullNet_eq {ι : Type*} [Fintype ι] {c D d' : ℕ} (q : ℕ)
    (K : (Hid2 c D → ℝ) → Fin d' → ℝ) (m : ℕ) (P : Hid2 c D → ι → ℝ) (z : ι → ℝ)
    {t : Fin c → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) {x : Fin D → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hP : ∀ u, ∑ v, P u v * z v = Sum.elim (Sum.elim t t) x u) :
    fullNet q K m P z = K (stateOf q (m + 1) t x) := by
  have h0 : reluLayer (fun (h : Hid1 c (2 ^ q) D) v ↦ P (sel h) v) shift1 z =
      reluLayer sel1 shift1 (stateOf q 0 t x) := by
    funext h
    rw [reluLayer_sel1]
    simp only [reluLayer]
    rw [hP]
    congr 2
    rcases sel h with (i | i) | k <;> simp [stateOf, sawSum, saw]
  rw [fullNet, h0, block_step q 0 ht hx, blockNet_stateOf q K ht hx, add_comm]

/-! ### Lemma B.3 -/

private lemma sq_props (r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ x - sawSum r x ∧ x - sawSum r x ≤ 1 ∧ |x - sawSum r x - x ^ 2| ≤ (1 / 4 : ℝ) ^ r / 4 := by
  obtain ⟨h1, h2⟩ := sawSum_bounds r hx
  have h3 := sawSum_nonneg r hx
  refine ⟨by nlinarith [sq_nonneg x], by linarith [hx.2], ?_⟩
  rw [abs_of_nonneg h1]; exact h2

private lemma sq_err_le {N : ℕ} (hN : 2 ≤ N) (L : ℕ) :
    (1 / 4 : ℝ) ^ (L * Nat.log 2 N) / 4 ≤ ((N : ℝ) ^ L)⁻¹ := by
  set q := Nat.log 2 N with hq
  have h1 : N < 2 ^ (q + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hq1 : 1 ≤ q := Nat.log_pos (by norm_num) hN
  have h2 : N ≤ 4 ^ q := by
    calc N ≤ 2 ^ (q + 1) := h1.le
      _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 ^ q := by rw [pow_mul]; norm_num
  have h3 : (N : ℝ) ^ L ≤ (4 : ℝ) ^ (L * q) := by
    rw [mul_comm, pow_mul]
    gcongr
    exact_mod_cast h2
  have hNpos : (0 : ℝ) < (N : ℝ) ^ L := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  calc (1 / 4 : ℝ) ^ (L * q) / 4 = 1 / ((4 : ℝ) ^ (L * q) * 4) := by
        rw [one_div_pow, div_div]
    _ ≤ 1 / (4 : ℝ) ^ (L * q) := by
        gcongr; linarith [one_le_pow₀ (M₀ := ℝ) (a := 4) (n := L * q) (by norm_num)]
    _ ≤ 1 / (N : ℝ) ^ L := by gcongr
    _ = ((N : ℝ) ^ L)⁻¹ := one_div _

/-- Readout of the first `a`-coordinate. -/
private def sqK : (Hid2 1 0 → ℝ) → Fin 1 → ℝ :=
  fun s o ↦ ∑ k, (fun (_ : Fin 1) (k : Hid2 1 0) ↦ if k = .inl (.inl 0) then (1 : ℝ) else 0) o k *
    s k + (0 : Fin 1 → ℝ) o

/-- Input map of the square network: both `a` and `y` start at `x`. -/
private def sqP : Hid2 1 0 → Fin 1 → ℝ :=
  fun u _ ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) u

private lemma squareApprox_aux {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) :
    fullNet (Nat.log 2 N) sqK (L - 1) sqP ∈ fnnClass 1 1 (2 * N) (2 * L) ((4 * N : ℕ) : ℝ) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, fullNet (Nat.log 2 N) sqK (L - 1) sqP (fun _ ↦ x) 0 =
      x - sawSum (L * Nat.log 2 N) x := by
  set q := Nat.log 2 N
  have hq : 2 ^ q ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hqB : 2 * 2 ^ q ≤ ((4 * N : ℕ) : ℝ) := by
    have : (2 : ℝ) ^ q ≤ N := by exact_mod_cast hq
    push_cast; linarith
  have h1B : (1 : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast; linarith
  have h1B' : (1 : ℝ) ≤ 4 * N := by exact_mod_cast h1B
  constructor
  · have hK : NetOn (Fintype.equivFin (Hid2 1 0)) 1 (2 * N) 0 ((4 * N : ℕ) : ℝ) sqK :=
      netOn_affine _ _ _ (fun o k ↦ by split_ifs <;> simp [h1B'])
        (fun o ↦ by simp)
    have h := monNet_fullNet (Equiv.refl (Fin 1)) q hqB (by omega) (by omega) hK (L - 1) sqP
      (fun u v ↦ by rcases u with _ | _ <;> simp [sqP, h1B'])
    rw [show 0 + 2 * (L - 1) + 2 = 2 * L by omega] at h
    exact fnnClass_of_netOn h
  · intro x hx
    rw [fullNet_eq q sqK (L - 1) sqP (fun _ ↦ x) (t := fun _ ↦ x) (fun _ ↦ hx)
      (x := Fin.elim0) (fun k ↦ k.elim0) (fun u ↦ by
        rcases u with (_ | _) | k
        · simp [sqP]
        · simp [sqP]
        · exact k.elim0)]
    rw [Nat.sub_add_cancel hL]
    simp [sqK, stateOf]

/-- Lemma B.3 (approximation of `x²`): for `N ≥ 2` and `L ≥ 1` there is
`φ_sq ∈ 𝓕_{1,1}(2N, 2L, 4N)` with `|φ_sq| ≤ 1` and `|φ_sq(x) - x²| ≤ N^{-L}` on `[0, 1]`. -/
theorem squareApprox {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) :
    ∃ g ∈ scalarFnnClass (2 * N) (2 * L) ((4 * N : ℕ) : ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |g x| ≤ 1 ∧ |g x - x ^ 2| ≤ ((N : ℝ) ^ L)⁻¹ := by
  obtain ⟨hmem, heq⟩ := squareApprox_aux hN hL
  refine ⟨fun x ↦ fullNet (Nat.log 2 N) sqK (L - 1) sqP (fun _ ↦ x) 0, ⟨_, hmem, fun x ↦ rfl⟩,
    fun x hx ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := sq_props (L * Nat.log 2 N) hx
  simp only [heq x hx]
  exact ⟨abs_le.2 ⟨by linarith, h1⟩, h2.trans (sq_err_le hN L)⟩

/-! ### Proposition 4.6: multiplication steps and monomials -/

/-- Hidden layer of the clipping stage: `σ(T)`, `σ(T - 1)` and the carried coordinates. -/
private abbrev Hid3 (D : ℕ) := Fin 2 ⊕ Fin D

private def Aclip {D : ℕ} : Hid3 D → Hid2 3 D → ℝ
  | .inl _, .inl (.inl i) => ![2, -1 / 2, -1 / 2] i
  | .inr k, .inr k' => if k = k' then 1 else 0
  | _, _ => 0

private def sclip {D : ℕ} : Hid3 D → ℝ
  | .inl i => (i : ℕ)
  | .inr _ => 0

private def Cout {D : ℕ} (o : Fin (D + 1)) : Hid3 D → ℝ
  | .inl i => if o = 0 then ![1, -1] i else 0
  | .inr k => if o = k.succ then 1 else 0

/-- Readout of a multiplication step: `clip_{[0,1]}(2a₀ - a₁/2 - a₂/2)` and the carried input. -/
private def clipK {D : ℕ} (s : Hid2 3 D → ℝ) : Fin (D + 1) → ℝ :=
  (fun y o ↦ ∑ h, Cout o h * y h + (0 : Fin (D + 1) → ℝ) o) (reluLayer Aclip sclip s)

private lemma monNet_clipK {D W : ℕ} {B : ℝ} (hB : 2 ≤ B) (hW : 2 + D ≤ W) :
    NetOn (Fintype.equivFin (Hid2 3 D)) (D + 1) W 1 B clipK := by
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hB1 : (1 : ℝ) ≤ B := by linarith
  refine netOn_cons _ (netOn_affine (Fintype.equivFin (Hid3 D)) Cout 0 ?_ ?_) ?_ Aclip sclip
    ?_ ?_
  · intro o h
    rcases h with i | k <;> simp only [Cout] <;> split_ifs <;> try fin_cases i
    all_goals norm_num [hB, hB0, hB1]
  · intro o; simp [hB0]
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · intro u h
    rcases u with i | k <;> rcases h with (i' | i') | k' <;> simp only [Aclip] <;> try split_ifs
    all_goals try fin_cases i'
    all_goals norm_num [hB, hB0, hB1]
    all_goals linarith
  · intro u
    rcases u with i | k <;> simp only [sclip] <;> try fin_cases i
    all_goals norm_num [hB, hB0, hB1]

private lemma relu_sub_relu_sub_one (T : ℝ) : Real.relu T - Real.relu (T - 1) = clip 0 1 T := by
  simp only [Real.relu_def, clip]
  rcases le_total T 0 with h | h
  · rw [max_eq_left h, max_eq_left (by linarith), max_eq_right h, min_eq_left (by norm_num)]
    ring
  rcases le_total T 1 with h' | h'
  · rw [max_eq_right h, max_eq_left (by linarith), max_eq_left h, min_eq_left h']; ring
  · rw [max_eq_right h, max_eq_right (by linarith), max_eq_left h, min_eq_right h']; ring

private lemma clipK_eq {D : ℕ} (s : Hid2 3 D → ℝ) (hs : ∀ k, 0 ≤ s (.inr k)) :
    clipK s = Fin.cons (clip 0 1 (2 * s (.inl (.inl 0)) - s (.inl (.inl 1)) / 2 -
      s (.inl (.inl 2)) / 2)) (fun k ↦ s (.inr k)) := by
  have hz : ∀ x : Fin D, (0 : Fin (D + 1)) = x.succ ↔ False :=
    fun x ↦ ⟨fun h ↦ Fin.succ_ne_zero x h.symm, False.elim⟩
  funext o
  refine Fin.cases ?_ (fun k ↦ ?_) o
  · simp only [clipK, Cout, ↓reduceIte, Nat.succ_eq_add_one, Nat.reduceAdd, hz, reluLayer, Aclip,
      Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.succ_one_eq_two, zero_mul,
      Finset.sum_const_zero, add_zero, sclip, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, sub_zero, one_mul,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, Fin.val_succ, Fin.val_eq_zero, zero_add,
      Nat.cast_one, neg_mul, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton,
      one_smul, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, Pi.zero_apply, Fin.cons_zero]
    rw [← relu_sub_relu_sub_one]
    ring_nf
  · simp only [clipK, Cout, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj, reluLayer, Aclip,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
      add_zero, sclip, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, zero_add, sub_zero,
      Pi.zero_apply, Fin.isValue, Fin.cons_succ]
    exact Real.relu_of_nonneg (hs k)

/-- Inputs `((p + xᵢ)/2, p, xᵢ)` of the three square networks, read from `(p, x)`. -/
private def stepQ {D : ℕ} (i : Fin D) (c : Fin 3) (v : Fin (D + 1)) : ℝ :=
  ![(if v = 0 then 1 / 2 else 0) + (if v = i.succ then 1 / 2 else 0),
    if v = 0 then 1 else 0, if v = i.succ then 1 else 0] c

private def stepP {D : ℕ} (i : Fin D) (u : Hid2 3 D) (v : Fin (D + 1)) : ℝ :=
  Sum.elim (Sum.elim (fun c ↦ stepQ i c v) (fun c ↦ stepQ i c v))
    (fun k ↦ if v = k.succ then 1 else 0) u

private lemma abs_stepP_le {D : ℕ} (i : Fin D) (u : Hid2 3 D) (v : Fin (D + 1)) :
    |stepP i u v| ≤ 1 := by
  have hQ : ∀ c, |stepQ i c v| ≤ 1 := by
    intro c
    fin_cases c <;> simp only [stepQ] <;> split_ifs <;> norm_num
  rcases u with (c | c) | k <;> simp only [stepP, Sum.elim_inl, Sum.elim_inr, hQ]
  split_ifs <;> norm_num

/-- The interpolant `S_r(x) = x - ∑_{i ≤ r} 4^{-i} τ_i(x)` of `x²`. -/
private def sqFn (r : ℕ) (x : ℝ) : ℝ := x - sawSum r x

/-- The multiplication module `clip_{[0,1]}(2 S((u+v)/2) - S(u)/2 - S(v)/2)`. -/
private def multV (r : ℕ) (u v : ℝ) : ℝ :=
  clip 0 1 (2 * sqFn r ((u + v) / 2) - sqFn r u / 2 - sqFn r v / 2)

private lemma stepFn_eq {D : ℕ} (q L : ℕ) (hL : 1 ≤ L) (i : Fin D) {z : Fin (D + 1) → ℝ}
    (hz : ∀ v, z v ∈ Set.Icc (0 : ℝ) 1) :
    fullNet q clipK (L - 1) (stepP i) z =
      Fin.cons (multV (L * q) (z 0) (z i.succ)) (fun k ↦ z k.succ) := by
  have ht : ∀ c, (![(z 0 + z i.succ) / 2, z 0, z i.succ] : Fin 3 → ℝ) c ∈ Set.Icc (0 : ℝ) 1 := by
    intro c
    fin_cases c
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      constructor <;> linarith [(hz 0).1, (hz 0).2, (hz i.succ).1, (hz i.succ).2]
    · exact hz 0
    · exact hz i.succ
  rw [fullNet_eq q clipK (L - 1) (stepP i) z ht (x := fun k ↦ z k.succ) (fun k ↦ (hz _).1)]
  · rw [clipK_eq _ (fun k ↦ (hz _).1), Nat.sub_add_cancel hL]
    simp [stateOf, multV, sqFn]
  · intro u
    rcases u with (c | c) | k
    all_goals try fin_cases c
    all_goals simp [stepP, stepQ, add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_eq']
    all_goals ring

private lemma abs_clip_sub_le {a T : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    |clip 0 1 T - a| ≤ |T - a| := by
  obtain ⟨h0, h1⟩ := ha
  simp only [clip]
  rcases le_total T 0 with h | h
  · rw [max_eq_right h, min_eq_left zero_le_one, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  rcases le_total T 1 with h' | h'
  · rw [max_eq_left h, min_eq_left h']
  · rw [max_eq_left h, min_eq_right h', abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith

private lemma multV_props (r : ℕ) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    multV r u v ∈ Set.Icc (0 : ℝ) 1 ∧ |multV r u v - u * v| ≤ 3 * ((1 / 4 : ℝ) ^ r / 4) := by
  have hm : (u + v) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
  obtain ⟨-, -, e1⟩ := sq_props r hm
  obtain ⟨-, -, e2⟩ := sq_props r hu
  obtain ⟨-, -, e3⟩ := sq_props r hv
  have huv : u * v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hu.1 hv.1, by nlinarith [hu.1, hu.2, hv.1, hv.2]⟩
  refine ⟨⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩, ?_⟩
  refine (abs_clip_sub_le huv).trans ?_
  simp only [sqFn]
  rw [abs_le] at e1 e2 e3 ⊢
  constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- Width bound shared by all modules of the monomial network. -/
private lemma width_le {D N q : ℕ} (hN : 2 ≤ N) (hq : 2 ^ q ≤ N) :
    3 * (2 ^ q + 1) + D ≤ (D + 6) * N ∧ 2 * 3 + D ≤ (D + 6) * N ∧ 2 + D ≤ (D + 6) * N ∧
      2 * (D + 1) ≤ (D + 6) * N := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma stepFn_mem {D N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (i : Fin D) :
    fullNet (Nat.log 2 N) clipK (L - 1) (stepP i) ∈
      fnnClass (D + 1) (D + 1) ((D + 6) * N) (2 * L + 1) ((4 * N : ℕ) : ℝ) := by
  set q := Nat.log 2 N
  have hq : 2 ^ q ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hqB : 2 * 2 ^ q ≤ ((4 * N : ℕ) : ℝ) := by
    have : (2 : ℝ) ^ q ≤ N := by exact_mod_cast hq
    push_cast; linarith
  obtain ⟨w1, w2, w3, -⟩ := width_le (D := D) hN hq
  have h := monNet_fullNet (Equiv.refl (Fin (D + 1))) q hqB w1 w2
    (monNet_clipK (by push_cast; linarith) w3) (L - 1) (stepP i)
    (fun u v ↦ (abs_stepP_le i u v).trans (by push_cast; linarith))
  rw [show 1 + 2 * (L - 1) + 2 = 2 * L + 1 by omega] at h
  exact fnnClass_of_netOn h

/-- Initial state `(x_{i₁}, x)`. -/
private def initFn {D : ℕ} (i₁ : Fin D) (x : Fin D → ℝ) : Fin (D + 1) → ℝ :=
  fun o ↦ ∑ k, (fun (o : Fin (D + 1)) (k : Fin D) ↦
    if o = 0 then (if k = i₁ then (1 : ℝ) else 0) else if o = k.succ then 1 else 0) o k * x k +
    (0 : Fin (D + 1) → ℝ) o

/-- Output `p` of the state `(p, x)`. -/
private def projFn {D : ℕ} (z : Fin (D + 1) → ℝ) : Fin 1 → ℝ :=
  fun o ↦ ∑ k, (fun (_ : Fin 1) (k : Fin (D + 1)) ↦ if k = 0 then (1 : ℝ) else 0) o k * z k +
    (0 : Fin 1 → ℝ) o

/-- The chain `p ↦ φ_mult(p, x_j)` over the directions in `l`, started from `p = x_{i₁}`. -/
private def chainFn {D : ℕ} (q L : ℕ) (i₁ : Fin D) :
    List (Fin D) → (Fin D → ℝ) → Fin (D + 1) → ℝ
  | [] => initFn i₁
  | j :: l => fullNet q clipK (L - 1) (stepP j) ∘ chainFn q L i₁ l

private lemma chainFn_mem {D N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (i₁ : Fin D) :
    ∀ l : List (Fin D), chainFn (Nat.log 2 N) L i₁ l ∈
      fnnClass D (D + 1) ((D + 6) * N) (l.length * (2 * L + 2)) ((4 * N : ℕ) : ℝ)
  | [] => by
    have h1 : (1 : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast; linarith
    have := mem_fnnClass_affine (N := (D + 6) * N) (B := ((4 * N : ℕ) : ℝ))
      (Equiv.refl (Fin D))
      (fun (o : Fin (D + 1)) (k : Fin D) ↦
        if o = 0 then (if k = i₁ then (1 : ℝ) else 0) else if o = k.succ then 1 else 0) 0
      (fun o k ↦ by
        split_ifs <;> simp only [abs_one, abs_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.ofNat_pos,
          mul_nonneg_iff_of_pos_left, Nat.cast_nonneg] <;> exact_mod_cast h1) (fun o ↦ by simp)
    rw [List.length_nil, zero_mul]
    exact this
  | j :: l => by
    have hq : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h1 : (1 : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast; linarith
    obtain ⟨-, -, -, hW⟩ := width_le (D := D) hN hq
    have h := fnnClass_comp h1 h1 (chainFn_mem hN hL i₁ l) (stepFn_mem hN hL j)
    rw [max_self, max_self, max_eq_left hW,
      show l.length * (2 * L + 2) + (2 * L + 1) + 1 = (l.length + 1) * (2 * L + 2) by ring] at h
    exact h

private lemma chainFn_spec {D : ℕ} (q L : ℕ) (hL : 1 ≤ L) (i₁ : Fin D) {x : Fin D → ℝ}
    (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) : ∀ l : List (Fin D),
    ∃ p ∈ Set.Icc (0 : ℝ) 1, chainFn q L i₁ l x = Fin.cons p x ∧
      |p - x i₁ * (l.map x).prod| ≤ l.length * (3 * ((1 / 4 : ℝ) ^ (L * q) / 4))
  | [] => by
    refine ⟨x i₁, hx i₁, ?_, by simp⟩
    funext o
    refine Fin.cases ?_ (fun k ↦ ?_) o
    · simp [chainFn, initFn]
    · simp [chainFn, initFn, Fin.succ_ne_zero]
  | j :: l => by
    obtain ⟨p, hp, hpeq, hperr⟩ := chainFn_spec q L hL i₁ hx l
    have hz : ∀ v, (Fin.cons p x : Fin (D + 1) → ℝ) v ∈ Set.Icc (0 : ℝ) 1 :=
      fun v ↦ Fin.cases hp (fun k ↦ hx k) v
    obtain ⟨hm, hmerr⟩ := multV_props (L * q) hp (hx j)
    refine ⟨multV (L * q) p (x j), hm, ?_, ?_⟩
    · simp only [chainFn, Function.comp_apply, hpeq]
      rw [stepFn_eq q L hL j hz]
      simp
    · have hprod : ((j :: l).map x).prod = x j * (l.map x).prod := by simp
      have hxj := hx j
      rw [hprod, List.length_cons]
      have e : multV (L * q) p (x j) - x i₁ * (x j * (l.map x).prod) =
          (multV (L * q) p (x j) - p * x j) + x j * (p - x i₁ * (l.map x).prod) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hxj.1]
      have : x j * |p - x i₁ * (l.map x).prod| ≤ |p - x i₁ * (l.map x).prod| :=
        mul_le_of_le_one_left (abs_nonneg _) hxj.2
      push_cast
      nlinarith

private lemma prod_map_multiIndexDirs {D : ℕ} (α : Fin D → ℕ) (x : Fin D → ℝ) :
    ((multiIndexDirs α).map x).prod = monomial α x := by
  simp only [multiIndexDirs, monomial, List.map_flatMap, Fin.prod_univ_def, List.map_replicate]
  induction (List.finRange D) with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.prod_append, ih]; simp

/-- Proposition 4.6 (monomial networks): for `D, k ≥ 1`, `N ≥ 2`, `L ≥ 1`, and
`‖α‖₁ ≤ k`, there is `φ_{mon,α} ∈ 𝓕_{D,1}((D + 6)N, 4kL, 4N)` with `|φ_{mon,α}| ≤ 1` and
`|φ_{mon,α}(x) - x^α| ≤ 3k N^{-L}` on `[0, 1]^D`. -/
theorem monomialApprox {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L)
    (α : Fin D → ℕ) (hα : multiIndexOrder α ≤ k) :
    ∃ φ ∈ fnnClass D 1 ((D + 6) * N) (4 * k * L) ((4 * N : ℕ) : ℝ),
      ∀ x ∈ unitCube D, |φ x 0| ≤ 1 ∧ |φ x 0 - monomial α x| ≤ 3 * k * ((N : ℝ) ^ L)⁻¹ := by
  set q := Nat.log 2 N
  have hq : 2 ^ q ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h1 : (1 : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast; linarith
  have h1' : (1 : ℝ) ≤ 4 * N := by exact_mod_cast h1
  obtain ⟨-, -, -, hW⟩ := width_le (D := D) hN hq
  have hW1 : 2 * 1 ≤ (D + 6) * N := by nlinarith
  have hlen := length_multiIndexDirs α
  have hprod := prod_map_multiIndexDirs α
  generalize multiIndexDirs α = l at hlen hprod
  have hε : 0 ≤ ((N : ℝ) ^ L)⁻¹ := by positivity
  cases l with
  | nil =>
    have h := mem_fnnClass_affine (N := (D + 6) * N) (B := ((4 * N : ℕ) : ℝ))
      (Equiv.refl (Fin D)) (fun (_ : Fin 1) (_ : Fin D) ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun o k ↦ by simp) (fun o ↦ by simp only [abs_one, Nat.cast_mul, Nat.cast_ofNat]; exact h1')
    refine ⟨_, fnnClass_le le_rfl (Nat.zero_le _) le_rfl hW1 h1 h, fun x hx ↦ ?_⟩
    rw [← hprod x]
    simp only [Equiv.refl_apply, zero_mul, Finset.sum_const_zero, zero_add, List.map_nil,
      List.prod_nil, sub_self, abs_zero, abs_one, le_refl, true_and]
    positivity
  | cons i₁ rest =>
    have hproj : (projFn : (Fin (D + 1) → ℝ) → Fin 1 → ℝ) ∈
        fnnClass (D + 1) 1 ((D + 6) * N) 0 ((4 * N : ℕ) : ℝ) :=
      mem_fnnClass_affine (Equiv.refl (Fin (D + 1))) _ 0
        (fun o k ↦ by split_ifs <;> simp [h1']) (fun o ↦ by simp)
    have h := fnnClass_comp h1 h1 (chainFn_mem hN hL i₁ rest) hproj
    rw [max_self, max_self, max_eq_left hW] at h
    have hlen' : rest.length + 1 ≤ k := by simp only [List.length_cons] at hlen; omega
    have hdepth : rest.length * (2 * L + 2) + 0 + 1 ≤ 4 * k * L := by nlinarith
    refine ⟨_, fnnClass_le le_rfl hdepth le_rfl hW1 h1 h, fun x hx ↦ ?_⟩
    obtain ⟨p, hp, hpeq, hperr⟩ := chainFn_spec q L hL i₁ (fun j ↦ ⟨hx.1 j, hx.2 j⟩) rest
    have hpx : (projFn ∘ chainFn q L i₁ rest) x 0 = p := by
      simp [Function.comp_apply, hpeq, projFn]
    rw [hpx, ← hprod x]
    refine ⟨abs_le.2 ⟨by linarith [hp.1], hp.2⟩, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    refine hperr.trans ?_
    have he := sq_err_le hN L
    have hlenR : (rest.length : ℝ) ≤ k := by exact_mod_cast (by omega : rest.length ≤ k)
    have he0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (L * q) / 4 := by positivity
    calc (rest.length : ℝ) * (3 * ((1 / 4 : ℝ) ^ (L * q) / 4))
        ≤ k * (3 * ((N : ℝ) ^ L)⁻¹) := by gcongr
      _ = 3 * k * ((N : ℝ) ^ L)⁻¹ := by ring

end Papers.arxiv_2610_22693
