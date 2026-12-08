/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.KernelFractionRow
public import Papers.pisot.Pisot.NativeIterates
public import Papers.pisot.Pisot.NativePerron
public import Papers.pisot.Pisot.NativeL1
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

public section

/-! Native attachment of the abstract finite-cycle estimates. The project that
supplies `Pisot.Native` determines the letter type. -/

noncomputable section
open scoped BigOperators Matrix
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]
open Papers.pisot.Pisot.Strip Papers.pisot.Pisot.FiniteCycleComparison

private theorem boundaryRow_ne_zero_for_comparison (i : Letter) : boundaryRow i ≠ 0 := by
  have hs : step i ≠ 0 := by
    intro h
    have he := congrFun h i
    simp [step] at he
  intro h
  have hm := sub_eq_zero.mp h
  have hc := congrArg (fun W : Laurent ↦ W.coeff (step i)) hm
  simp [monomial, AddMonoidAlgebra.one_def, Ne.symm hs] at hc

/-- The first `r` iterates span all closed chains over the fraction field as
soon as they are independent and `r + 1` is the size of the alphabet. -/
theorem native_closed_mem_fraction_iterate_span (σ : Substitution) (r : ℕ)
    (hsize : r + 1 = Fintype.card Letter) (C D : Chain)
    (hC : boundary C = 0) (hD : boundary D = 0)
    (hfree : LinearIndependent (FractionRing Laurent) (fun t : Fin r ↦ fun i : Letter ↦
      algebraMap Laurent (FractionRing Laurent) ((edgeSubstitution σ)^[t.val] C i))) :
    (fun i : Letter ↦ algebraMap Laurent (FractionRing Laurent) (D i)) ∈
      Submodule.span (FractionRing Laurent) (Set.range (fun t : Fin r ↦ fun i : Letter ↦
        algebraMap Laurent (FractionRing Laurent) ((edgeSubstitution σ)^[t.val] C i))) := by
  classical
  have hiter (k : ℕ) : boundary ((edgeSubstitution σ)^[k] C) = 0 := by
    induction k with
    | zero => exact hC
    | succ k ih => rw [Function.iterate_succ_apply']; exact closed_edgeSubstitution σ ih
  exact fraction_row_span (F := FractionRing Laurent) boundaryRow
    ⟨0,boundaryRow_ne_zero_for_comparison 0⟩
    (fun t : Fin r ↦ (edgeSubstitution σ)^[t.val] C) D (fun t ↦ hiter t.val) hD
    (by simpa only [Fintype.card_fin] using hsize) hfree

/-- Use the actual word-substitution operator, its coefficient mass and its
physical strip bound to obtain a uniform-in-level comparison. -/
theorem native_cycle_comparison_from_finite_span (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hPisot : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ)
    (r : ℕ) (C D : Chain)
    (hspan : (fun i : Letter ↦ algebraMap Laurent (FractionRing Laurent) (D i)) ∈
      Submodule.span (FractionRing Laurent) (Set.range (fun t : Fin r ↦ fun i : Letter ↦
        algebraMap Laurent (FractionRing Laurent) ((edgeSubstitution σ)^[t.val] C i)))) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      chainL1 ((edgeSubstitution σ)^[n] D) ≤ K * chainL1 ((edgeSubstitution σ)^[n] C) := by
  classical
  obtain ⟨A,hA,U,hu⟩ := clear_finite_fraction_span
    (F := FractionRing Laurent) (fun t : Fin r ↦ (edgeSubstitution σ)^[t.val] C) D hspan
  let S : Chain →+ Chain :=
    { toFun := edgeSubstitution σ
      map_zero' := edgeSubstitution_zero σ
      map_add' := edgeSubstitution_add σ }
  have hScoe : (S : Chain → Chain) = edgeSubstitution σ := rfl
  have hrel : A • D = ∑ t : Fin r, U t • S^[t.val] C := by
    funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hScoe] using hu i
  exact norm_comparison_of_cleared S (alpha σ) (edgeSubstitution_semilinear σ)
    chainL1 l1 (fun x ↦ Finset.sum_nonneg (fun i _ ↦ l1_nonneg (x i))) l1_nonneg
    coefficient_mass_sum_le coefficient_mass_smul_le (l1_alpha_le σ)
    (maxWordLength σ : ℝ) (Nat.cast_nonneg _) (chainL1_edgeSubstitution_le σ)
    C D A U Fin.val hrel (native_pisot_iterate_band_division σ β ℓ hPisot hℓ A hA D)

theorem native_cycle_comparison_from_finite_independence (σ : Substitution)
    (β : ℝ) (ℓ : Letter → ℝ) (hPisot : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ)
    (r : ℕ) (hsize : r + 1 = Fintype.card Letter) (C D : Chain)
    (hC : boundary C = 0) (hD : boundary D = 0)
    (hfree : LinearIndependent (FractionRing Laurent) (fun t : Fin r ↦ fun i : Letter ↦
      algebraMap Laurent (FractionRing Laurent) ((edgeSubstitution σ)^[t.val] C i))) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      chainL1 ((edgeSubstitution σ)^[n] D) ≤ K * chainL1 ((edgeSubstitution σ)^[n] C) :=
  native_cycle_comparison_from_finite_span σ β ℓ hPisot hℓ r C D
    (native_closed_mem_fraction_iterate_span σ r hsize C D hC hD hfree)

end Papers.pisot.Pisot.Native
