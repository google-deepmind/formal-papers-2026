/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

public section

/-! Formal specialization of a Laurent group algebra along an injective
additive height. No assertion about analytic convergence is needed. -/

namespace Papers.pisot.Pisot.Algebra

open scoped BigOperators

variable {G K : Type*} [AddCommMonoid G] [Field K] [CharZero K]

/-- The formal exponential with exponent scaled by the additive height of a group element. -/
@[expose] noncomputable def exponentialWeight (height : G →+ K) :
    Multiplicative G →* PowerSeries K where
  toFun u := PowerSeries.rescale (height u.toAdd) (PowerSeries.exp K)
  map_one' := by
    change PowerSeries.rescale (height 0) (PowerSeries.exp K) = 1
    simp
  map_mul' a b := by
    change PowerSeries.rescale (height (a.toAdd + b.toAdd)) (PowerSeries.exp K) = _
    rw [map_add, ← PowerSeries.exp_mul_exp_eq_exp_add]

/-- Extend the formal exponential weight to a rational algebra homomorphism. -/
@[expose] noncomputable def exponentialCurve (height : G →+ K) :
    AddMonoidAlgebra ℚ G →ₐ[ℚ] PowerSeries K :=
  AddMonoidAlgebra.lift ℚ (PowerSeries K) G (exponentialWeight height)

theorem coefficient_exponentialCurve_mul_factorial (height : G →+ K)
    (p : AddMonoidAlgebra ℚ G) (n : ℕ) :
    PowerSeries.coeff n (exponentialCurve height p) * (n.factorial : K) =
      ∑ u ∈ p.coeff.support, (p.coeff u : K) * height u ^ n := by
  classical
  rw [exponentialCurve, AddMonoidAlgebra.lift_apply, Finsupp.sum,
    map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  change PowerSeries.coeff n ((p.coeff u : ℚ) •
    PowerSeries.rescale (height u) (PowerSeries.exp K)) * _ = _
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.smul_def, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  have hn : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

theorem exponentialCurve_injective (height : G →+ K) (hh : Function.Injective height) :
    Function.Injective (exponentialCurve height) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  let s := p.coeff.support
  let e : Fin s.card ≃ s := s.equivFin.symm
  let w (i : Fin s.card) := height (e i).val
  let c (i : Fin s.card) := (p.coeff (e i).val : K)
  have hinj : Function.Injective w := hh.comp (Subtype.val_injective.comp e.injective)
  have hzero (n : ℕ) : (∑ u ∈ s, (p.coeff u : K) * height u ^ n) = 0 := by
    rw [← coefficient_exponentialCurve_mul_factorial, hp]
    simp
  have hc : c = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj
    intro k
    calc
      (∑ i : Fin s.card, c i * w i ^ (k : ℕ)) =
          ∑ u : s, (p.coeff u.val : K) * height u.val ^ (k : ℕ) :=
        e.sum_comp (fun u : s ↦ (p.coeff u.val : K) * height u.val ^ (k : ℕ))
      _ = ∑ u ∈ s, (p.coeff u : K) * height u ^ (k : ℕ) :=
        s.sum_attach (fun u ↦ (p.coeff u : K) * height u ^ (k : ℕ))
      _ = 0 := hzero (k : ℕ)
  ext u
  change p.coeff u = 0
  by_cases hu : u ∈ s
  · obtain ⟨i, hi⟩ := e.surjective ⟨u, hu⟩
    have hci := congrFun hc i
    change (p.coeff (e i).val : K) = 0 at hci
    rw [hi] at hci
    exact_mod_cast hci
  · exact Finsupp.notMem_support_iff.mp hu

end Papers.pisot.Pisot.Algebra
