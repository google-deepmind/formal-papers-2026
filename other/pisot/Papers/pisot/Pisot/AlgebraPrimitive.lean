/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

public section

namespace Papers.pisot.Pisot.Algebra

section Primitive

variable {I R F : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable [Field F] [Algebra R F] [IsFractionRing R F]

/-- A rational multiple of a primitive vector with integral coordinates
has scalar in the base UFD. A generating-unit-ideal hypothesis is unnecessary. -/
theorem scalar_in_ring_of_primitive (Q B : I → R)
    (hprim : ∀ d : R, (∀ i, d ∣ Q i) → IsUnit d)
    (f : F) (heq : ∀ i, algebraMap R F (B i) = f * algebraMap R F (Q i)) :
    ∃ c : R, algebraMap R F c = f := by
  apply IsFractionRing.isInteger_of_isUnit_den
  apply hprim
  intro i
  apply (IsFractionRing.num_den_reduced R f).symm.dvd_of_dvd_mul_left
  refine ⟨B i, ?_⟩
  apply IsFractionRing.injective R F
  have hn : f * algebraMap R F (IsFractionRing.den R f : R) =
      algebraMap R F (IsFractionRing.num R f) :=
    IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl
  simp only [map_mul, heq i, ← hn]
  ring

/-- Remove a common factor while retaining the semilinear eigen-equation.
The old and new scalar can differ, as the substitution acts on the factor. -/
theorem primitive_semilinear_eigenvector
    [Finite I] [Nonempty I] [NormalizedGCDMonoid R]
    (α : R →+* R) (hα : Function.Injective α)
    (S : (I → R) → I → R)
    (hS : ∀ (d : R) (Q : I → R) i, S (fun j ↦ d * Q j) i = α d * S Q i)
    (P : I → R) (hP : P ≠ 0)
    (f : F) (heig : ∀ i, algebraMap R F (S P i) = f * algebraMap R F (P i)) :
    ∃ (d : R) (Q : I → R) (c : R),
      d ≠ 0 ∧ Q ≠ 0 ∧ (∀ i, P i = d * Q i) ∧
        (∀ a : R, (∀ i, a ∣ Q i) → IsUnit a) ∧ ∀ i, S Q i = c * Q i := by
  classical
  let _ := Fintype.ofFinite I
  let d := Finset.univ.gcd P
  obtain ⟨Q, hPQ, hQ⟩ := Finset.extract_gcd (s := Finset.univ) P Finset.univ_nonempty
  have hP' (i : I) : P i = d * Q i := hPQ i (Finset.mem_univ i)
  have hd : d ≠ 0 := by
    intro hd
    apply hP
    ext i
    simp [hP' i, hd]
  have hQ0 : Q ≠ 0 := by
    rintro h
    apply hP
    ext i
    simp [hP' i, h]
  have hprim (a : R) (ha : ∀ i, a ∣ Q i) : IsUnit a := by
    have hdiv : a ∣ Finset.univ.gcd Q := Finset.dvd_gcd (fun i _ ↦ ha i)
    rw [hQ] at hdiv
    exact isUnit_of_dvd_one hdiv
  let g : F := f * algebraMap R F d / algebraMap R F (α d)
  have hαd : algebraMap R F (α d) ≠ 0 := by
    intro h
    apply hd
    exact hα <| (IsFractionRing.injective R F <| h.trans (map_zero _).symm).trans
      (map_zero α).symm
  have heq (i : I) : algebraMap R F (S Q i) = g * algebraMap R F (Q i) := by
    have hp := heig i
    rw [funext hP', hS, map_mul, map_mul] at hp
    dsimp [g]
    field_simp [hαd]
    linear_combination hp
  obtain ⟨c, hc⟩ := scalar_in_ring_of_primitive Q (S Q) hprim g heq
  refine ⟨d, Q, c, hd, hQ0, hP', hprim, fun i ↦ ?_⟩
  apply IsFractionRing.injective R F
  rw [heq i, map_mul, hc]

end Primitive

end Papers.pisot.Pisot.Algebra
