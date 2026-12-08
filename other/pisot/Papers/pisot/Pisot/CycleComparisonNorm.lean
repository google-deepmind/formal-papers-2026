/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeIterates
public import Papers.pisot.Pisot.NativeL1
public import Papers.pisot.Pisot.NativePerron

public section

/-! # Uniform comparison from a cleared Laurent relation

The strip multiplier depends on the divisor and the initial chain being
estimated. Iterated semilinearity and the one-step word-length bound control
the other side of the cleared relation at every level.
-/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Strip
open scoped BigOperators

/-- A single constant bounds every level of a closed chain by the same level
of a specified nonzero closed chain. Both norms use the native prefix substitution. -/
@[expose] def CycleNormComparison (σ : Substitution) : Prop :=
  ∀ C D : Chain, C ≠ 0 → boundary C = 0 → boundary D = 0 →
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      chainL1 ((edgeSubstitution σ)^[n] D) ≤ K * chainL1 ((edgeSubstitution σ)^[n] C)

theorem l1_iterate_alpha_le (σ : Substitution) (P : Laurent) (n : ℕ) :
    l1 ((alpha σ)^[n] P) ≤ l1 P := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (l1_alpha_le σ _).trans ih

/-- Apply a common number of actual substitutions to a cleared relation.
Its second generator becomes the one-step image of the first at that level. -/
theorem iterate_cleared_chain_relation (σ : Substitution) (C D : Chain)
    (A U V : Laurent) (hrel : ∀ i, A * D i = U * C i + V * edgeSubstitution σ C i)
    (n : ℕ) :
    (fun i ↦ (alpha σ)^[n] A * (edgeSubstitution σ)^[n] D i) =
      (fun i ↦ (alpha σ)^[n] U * (edgeSubstitution σ)^[n] C i) +
      (fun i ↦ (alpha σ)^[n] V * edgeSubstitution σ ((edgeSubstitution σ)^[n] C) i) := by
  have hadd : Function.Semiconj₂ (edgeSubstitution σ) (· + ·) (· + ·) :=
    edgeSubstitution_add σ
  have h := congrArg ((edgeSubstitution σ)^[n])
    (show (fun i ↦ A * D i) = (fun i ↦ U * C i) + (fun i ↦ V * edgeSubstitution σ C i)
      from funext hrel)
  rw [hadd.iterate n (fun i ↦ U * C i) (fun i ↦ V * edgeSubstitution σ C i)] at h
  simpa only [iterate_edgeSubstitution_semilinear,
    Function.Commute.iterate_self (edgeSubstitution σ) n C] using h

private theorem chainL1_add_le (P Q : Chain) :
    chainL1 (P + Q) ≤ chainL1 P + chainL1 Q := by
  simp only [chainL1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ l1_add_le (P i) (Q i)

private theorem chainL1_mul_le (W : Laurent) (P : Chain) :
    chainL1 (fun i ↦ W * P i) ≤ l1 W * chainL1 P := by
  simp only [chainL1, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ l1_mul_le W (P i)

private theorem chainL1_nonneg (P : Chain) : 0 ≤ chainL1 P :=
  Finset.sum_nonneg fun i _ ↦ l1_nonneg (P i)

/-- The multiplied iterate admits an explicit upper bound in terms of the
original numerator coefficients and the maximum length of an image word. -/
theorem iterate_cleared_chain_norm_le (σ : Substitution) (C D : Chain)
    (A U V : Laurent) (hrel : ∀ i, A * D i = U * C i + V * edgeSubstitution σ C i)
    (n : ℕ) :
    chainL1 (fun i ↦ (alpha σ)^[n] A * (edgeSubstitution σ)^[n] D i) ≤
      (l1 U + l1 V * maxWordLength σ) * chainL1 ((edgeSubstitution σ)^[n] C) := by
  let P := (edgeSubstitution σ)^[n] C
  have hterm (W : Laurent) (Q : Chain) :
      chainL1 (fun i ↦ (alpha σ)^[n] W * Q i) ≤ l1 W * chainL1 Q :=
    (chainL1_mul_le _ Q).trans
      (mul_le_mul_of_nonneg_right (l1_iterate_alpha_le σ W n) (chainL1_nonneg Q))
  rw [iterate_cleared_chain_relation σ C D A U V hrel n]
  calc
    _ ≤ l1 U * chainL1 P + l1 V * chainL1 (edgeSubstitution σ P) :=
      (chainL1_add_le _ _).trans (add_le_add (hterm U P) (hterm V _))
    _ ≤ l1 U * chainL1 P + l1 V * (maxWordLength σ * chainL1 P) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (chainL1_edgeSubstitution_le σ P)
        (l1_nonneg V)) _
    _ = _ := by dsimp [P]; ring

/-- One positive constant compares all levels, including level zero, from
a single cleared relation. The compared chains may be arbitrary signed chains. -/
theorem cycle_comparison_of_cleared_relation (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hPisot : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ)
    (C D : Chain) (A U V : Laurent) (hA : A ≠ 0)
    (hrel : ∀ i, A * D i = U * C i + V * edgeSubstitution σ C i) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      chainL1 ((edgeSubstitution σ)^[n] D) ≤ K * chainL1 ((edgeSubstitution σ)^[n] C) := by
  obtain ⟨H, hH, hstrip⟩ := native_pisot_iterate_band_division σ β ℓ hPisot hℓ A hA D
  let B := l1 U + l1 V * maxWordLength σ
  refine ⟨H * max 1 B, mul_pos hH (lt_max_of_lt_left zero_lt_one), fun n ↦ ?_⟩
  calc
    _ ≤ H * chainL1 (fun i ↦ (alpha σ)^[n] A * (edgeSubstitution σ)^[n] D i) := hstrip n
    _ ≤ H * (B * chainL1 ((edgeSubstitution σ)^[n] C)) :=
      mul_le_mul_of_nonneg_left (iterate_cleared_chain_norm_le σ C D A U V hrel n) hH.le
    _ ≤ H * (max 1 B * chainL1 ((edgeSubstitution σ)^[n] C)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right 1 B)
        (chainL1_nonneg _)) hH.le
    _ = _ := (mul_assoc ..).symm

private theorem chainL1_iterate_le (σ : Substitution) (C : Chain) (k : ℕ) :
    chainL1 ((edgeSubstitution σ)^[k] C) ≤ (maxWordLength σ : ℝ) ^ k * chainL1 C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (chainL1_edgeSubstitution_le σ _).trans (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

/-- Clear a denominator against any finite list of consecutive orbit generators.
The comparison constant may depend on their coefficients and lengths, but is
uniform in the subsequent inflation level. -/
theorem cycle_comparison_of_cleared_iterates (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hPisot : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ)
    (C D : Chain) {m : ℕ} (A : Laurent) (U : Fin m → Laurent) (hA : A ≠ 0)
    (hrel : ∀ i, A * D i = ∑ k, U k * ((edgeSubstitution σ)^[k.val] C) i) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      chainL1 ((edgeSubstitution σ)^[n] D) ≤ K * chainL1 ((edgeSubstitution σ)^[n] C) := by
  classical
  let B := ∑ k, l1 (U k) * (maxWordLength σ : ℝ) ^ k.val
  obtain ⟨H, hH, hstrip⟩ := native_pisot_iterate_band_division σ β ℓ hPisot hℓ A hA D
  refine ⟨H * max 1 B, mul_pos hH (lt_max_of_lt_left zero_lt_one), fun n ↦ ?_⟩
  let P := (edgeSubstitution σ)^[n] C
  let Q (k : Fin m) : Chain := fun i ↦
    (alpha σ)^[n] (U k) * ((edgeSubstitution σ)^[k.val] P) i
  have hadd : Function.Semiconj₂ (edgeSubstitution σ) (· + ·) (· + ·) := edgeSubstitution_add σ
  let E : Chain →+ Chain :=
    { toFun := (edgeSubstitution σ)^[n]
      map_zero' := Function.iterate_fixed (edgeSubstitution_zero σ) n
      map_add' := hadd.iterate n }
  have hsplit : (fun i ↦ (alpha σ)^[n] A * ((edgeSubstitution σ)^[n] D) i) = ∑ k, Q k := by
    calc
      _ = E (fun i ↦ A * D i) := (iterate_edgeSubstitution_semilinear σ n A D).symm
      _ = E (∑ k, fun i ↦ U k * ((edgeSubstitution σ)^[k.val] C) i) :=
        congrArg E (funext fun i ↦ by simpa only [Finset.sum_apply] using hrel i)
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        change (edgeSubstitution σ)^[n] (fun i ↦ U k * ((edgeSubstitution σ)^[k.val] C) i) = _
        rw [iterate_edgeSubstitution_semilinear, ← Function.iterate_add_apply, Nat.add_comm n k.val,
          Function.iterate_add_apply]
  have hterm (k : Fin m) :
      chainL1 (Q k) ≤ (l1 (U k) * (maxWordLength σ : ℝ) ^ k.val) * chainL1 P := by
    apply (chainL1_mul_le _ _).trans
    rw [mul_assoc]
    exact mul_le_mul (l1_iterate_alpha_le σ (U k) n) (chainL1_iterate_le σ P k.val)
      (chainL1_nonneg _) (l1_nonneg _)
  have hsum : chainL1 (∑ k, Q k) ≤ B * chainL1 P := by
    calc
      _ = ∑ i : Letter, l1 (∑ k, Q k i) := by simp [chainL1, Finset.sum_apply]
      _ ≤ ∑ i : Letter, ∑ k, l1 (Q k i) := Finset.sum_le_sum fun _ _ ↦ l1_sum_le _ _
      _ = ∑ k, chainL1 (Q k) := Finset.sum_comm
      _ ≤ ∑ k, (l1 (U k) * (maxWordLength σ : ℝ) ^ k.val) * chainL1 P :=
        Finset.sum_le_sum fun k _ ↦ hterm k
      _ = _ := (Finset.sum_mul ..).symm
  calc
    _ ≤ H * chainL1 (∑ k, Q k) := hsplit ▸ hstrip n
    _ ≤ H * (B * chainL1 P) := mul_le_mul_of_nonneg_left hsum hH.le
    _ ≤ H * (max 1 B * chainL1 P) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_right 1 B) (chainL1_nonneg P)) hH.le
    _ = _ := (mul_assoc ..).symm


end Papers.pisot.Pisot.Native
