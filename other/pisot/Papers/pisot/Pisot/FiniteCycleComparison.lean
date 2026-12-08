/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Strip
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic

public section

/-! Finite-dimensional cycle spanning, clearing denominators and comparison of
iterated coefficient mass. All label and generator types are parameters. -/

noncomputable section
open scoped BigOperators

namespace Papers.pisot.Pisot.FiniteCycleComparison

/-- An independent family of the correct cardinality spans the kernel of a
nonzero linear functional. No choice of a coordinate minor is needed. -/
theorem mem_span_of_closed_independent {I T F : Type*} [Fintype I] [Fintype T] [Field F]
    (b : (I → F) →ₗ[F] F) (hb : b ≠ 0) (v : T → I → F)
    (hclosed : ∀ t, b (v t) = 0) (hfree : LinearIndependent F v)
    (hsize : Fintype.card T + 1 = Fintype.card I) (z : I → F) (hz : b z = 0) :
    z ∈ Submodule.span F (Set.range v) := by
  classical
  have hle : Submodule.span F (Set.range v) ≤ LinearMap.ker b := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact hclosed t
  have hsur : Function.Surjective b := by
    obtain ⟨x,hx⟩ : ∃ x, b x ≠ 0 := by
      by_contra! he
      exact hb (LinearMap.ext he)
    intro y
    refine ⟨(y / b x) • x, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
  have hdim := b.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self,
    Module.finrank_pi] at hdim
  have hspan : Submodule.span F (Set.range v) = LinearMap.ker b := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_span_eq_card hfree]
    omega
  rw [hspan]
  exact hz

/-- Clear the finitely many rational-function coefficients representing one
source-ring vector in the span of a finite family of source-ring vectors. -/
theorem clear_finite_fraction_span {I T R F : Type*} [Fintype T]
    [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    (v : T → I → R) (z : I → R)
    (hz : (fun i ↦ algebraMap R F (z i)) ∈ Submodule.span F
      (Set.range fun t i ↦ algebraMap R F (v t i))) :
    ∃ A : R, A ≠ 0 ∧ ∃ U : T → R, ∀ i, A * z i = ∑ t, U t * v t i := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hz
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) c
  choose U hU using fun t ↦ (ha t : ∃ u : R, algebraMap R F u = (a : R) • c t)
  refine ⟨a,nonZeroDivisors.ne_zero a.property,U,fun i ↦ ?_⟩
  apply IsFractionRing.injective R F
  have hci := congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci
  simp only [map_mul, map_sum]
  rw [← hci, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [hU t, Algebra.smul_def, mul_assoc]

/-- A finite cleared expression in forward iterates controls all simultaneous
forward iterates. The strip hypothesis goes in the division direction. -/
theorem norm_comparison_of_cleared {T R V : Type*} [Fintype T]
    [CommRing R] [AddCommGroup V] [Module R V]
    (S : V →+ V) (α : R →+* R) (hsemi : ∀ a x, S (a • x) = α a • S x)
    (N : V → ℝ) (normR : R → ℝ) (hnorm : ∀ x, 0 ≤ N x) (hnormR : ∀ a, 0 ≤ normR a)
    (hnorm_sum : ∀ f : T → V, N (∑ t, f t) ≤ ∑ t, N (f t))
    (hnorm_smul : ∀ a x, N (a • x) ≤ normR a * N x)
    (hα : ∀ a, normR (α a) ≤ normR a) (B : ℝ) (hB : 0 ≤ B)
    (hS : ∀ x, N (S x) ≤ B * N x) (C D : V) (A : R) (U : T → R) (p : T → ℕ)
    (hrel : A • D = ∑ t, U t • S^[p t] C)
    (hband : ∃ H > 0, ∀ n : ℕ, N (S^[n] D) ≤ H * N (α^[n] A • S^[n] D)) :
    ∃ K > 0, ∀ n : ℕ, N (S^[n] D) ≤ K * N (S^[n] C) := by
  classical
  obtain ⟨H,hH,hstrip⟩ := hband
  have hαn (n : ℕ) (a : R) : normR (α^[n] a) ≤ normR a := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hα _).trans ih
  have hSn (k : ℕ) (x : V) : N (S^[k] x) ≤ B ^ k * N x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hS _).trans (mul_le_mul_of_nonneg_left ih hB)
  have hsemin (n : ℕ) (a : R) (x : V) : S^[n] (a • x) = α^[n] a • S^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, hsemi]
  let E := ∑ t, normR (U t) * B ^ p t
  refine ⟨H * max 1 E, mul_pos hH (lt_max_of_lt_left zero_lt_one), fun n ↦ ?_⟩
  let Sn : V →+ V :=
    { toFun := S^[n]
      map_zero' := (show Function.IsFixedPt S 0 from S.map_zero).iterate n
      map_add' := (show Function.Semiconj₂ S (· + ·) (· + ·) from S.map_add).iterate n }
  have hi : α^[n] A • S^[n] D = ∑ t, α^[n] (U t) • S^[n] (S^[p t] C) := by
    have h := congrArg Sn hrel
    rw [map_sum] at h
    change S^[n] (A • D) = ∑ t, S^[n] (U t • S^[p t] C) at h
    simpa only [hsemin] using h
  have hterm (t : T) : N (α^[n] (U t) • S^[n] (S^[p t] C)) ≤
      (normR (U t) * B ^ p t) * N (S^[n] C) := by
    have hcomm : S^[n] (S^[p t] C) = S^[p t] (S^[n] C) := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    rw [hcomm, mul_assoc]
    exact (hnorm_smul _ _).trans (mul_le_mul (hαn n (U t)) (hSn (p t) _)
      (hnorm _) (hnormR _))
  have hprod : N (α^[n] A • S^[n] D) ≤ E * N (S^[n] C) := by
    rw [hi, show E = ∑ t, normR (U t) * B ^ p t from rfl, Finset.sum_mul]
    exact (hnorm_sum _).trans (Finset.sum_le_sum fun t _ ↦ hterm t)
  calc
    N (S^[n] D) ≤ H * N (α^[n] A • S^[n] D) := hstrip n
    _ ≤ H * (E * N (S^[n] C)) := mul_le_mul_of_nonneg_left hprod hH.le
    _ ≤ H * (max 1 E * N (S^[n] C)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_right 1 E) (hnorm _)) hH.le
    _ = _ := (mul_assoc ..).symm

/-- The chain mass used in the geometric strip estimate obeys the finite-sum
and scalar estimates on every finite label alphabet. -/
theorem coefficient_mass_sum_le {I T G : Type*} [Fintype I] [Fintype T]
    (f : T → I → AddMonoidAlgebra ℚ G) :
    Papers.pisot.Pisot.Strip.chainL1 (∑ t, f t) ≤ ∑ t, Papers.pisot.Pisot.Strip.chainL1 (f t) := by
  classical
  simp only [Papers.pisot.Pisot.Strip.chainL1, Finset.sum_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset T))]
  exact Finset.sum_le_sum fun i _ ↦ Papers.pisot.Pisot.Strip.l1_sum_le Finset.univ (fun t ↦ f t i)

theorem coefficient_mass_smul_le {I G : Type*} [Fintype I] [AddCommGroup G]
    (a : AddMonoidAlgebra ℚ G) (x : I → AddMonoidAlgebra ℚ G) :
    Papers.pisot.Pisot.Strip.chainL1 (a • x) ≤ Papers.pisot.Pisot.Strip.l1 a *
        Papers.pisot.Pisot.Strip.chainL1 x := by
  simp only [Papers.pisot.Pisot.Strip.chainL1, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ ↦ Papers.pisot.Pisot.Strip.l1_mul_le a (x i)


end Papers.pisot.Pisot.FiniteCycleComparison
