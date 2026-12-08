/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.RingTheory.PowerBasis
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

public section

/-!
# Rational independence of native Perron coordinates

These are algebraic lemmas used by the candidate route. They do not assert
the Pisot spectral conjecture. No dynamical or spectral conclusion is
hidden in their hypotheses.
-/
noncomputable section
open scoped BigOperators
namespace Papers.pisot.Pisot.Perron

variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ}

/-- If multiplication by an algebraic element of degree n preserves the
rational span of n coordinates, and one coordinate is nonzero, those
coordinates are rationally independent. -/
theorem independent_of_degree_of_eigenrelation
    (β : K) (v : Fin n → K) (M : Matrix (Fin n) (Fin n) ℚ)
    (hdeg : (minpoly ℚ β).natDegree = n)
    (hv : v ≠ 0)
    (heigen : ∀ j, β * v j = ∑ i, (M i j) • v i) :
    LinearIndependent ℚ v := by
  classical
  let W : Submodule ℚ K := Submodule.span ℚ (Set.range v)
  let : Module.Finite ℚ W :=
    Module.Finite.span_of_finite ℚ (Set.finite_range v)
  have hcoord (i : Fin n) : v i ∈ W :=
    Submodule.subset_span ⟨i, rfl⟩
  have hgen (j : Fin n) : β * v j ∈ W := by
    rw [heigen j]
    exact W.sum_mem fun i _ => W.smul_mem (M i j) (hcoord i)
  have hstable {x : K} (hx : x ∈ W) : β * x ∈ W := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro x ⟨i, rfl⟩
      exact hgen i
    · simp
    · intro x y _ _ hx hy
      simpa only [mul_add] using W.add_mem hx hy
    · intro a x _ hx
      simpa only [mul_smul_comm] using W.smul_mem a hx
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    apply hv
    funext j
    simpa using not_exists.mp h j
  have hpows (k : ℕ) : β ^ k * v j ∈ W := by
    induction k with
    | zero => simpa using hcoord j
    | succ k ih => simpa only [pow_succ', mul_assoc] using hstable ih
  have hpow : LinearIndependent ℚ (fun i : Fin n => β ^ (i : ℕ)) := by
    have h := linearIndependent_pow (K := ℚ) β
    rw [hdeg] at h
    exact h
  have hmul : LinearIndependent ℚ (fun i : Fin n => β ^ (i : ℕ) * v j) := by
    simpa only [Function.comp_def, LinearMap.mulRight_apply] using
      hpow.map' (LinearMap.mulRight ℚ (v j))
        (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ hj))
  let w : Fin n → W := fun i => ⟨β ^ (i : ℕ) * v j, hpows i⟩
  have hw : LinearIndependent ℚ w := by
    apply LinearIndependent.of_comp W.subtype
    exact hmul
  apply linearIndependent_iff_card_le_finrank_span.mpr
  exact hw.fintype_card_le_finrank

/-- An irreducible characteristic polynomial having beta as a root is its
minimal polynomial. No determinant-unit hypothesis occurs. -/
theorem minpoly_eq_charpoly
    (β : K) (M : Matrix (Fin n) (Fin n) ℚ)
    (hirr : Irreducible M.charpoly)
    (hroot : Polynomial.aeval β M.charpoly = 0) :
    minpoly ℚ β = M.charpoly := by
  have h := minpoly.eq_of_irreducible hirr hroot
  simpa only [(Matrix.charpoly_monic M).leadingCoeff, inv_one,
    Polynomial.C_1, mul_one] using h.symm

/-- Rational coordinate independence of a nonzero left eigenvector for an
irreducible rational matrix, with its characteristic-root equation supplied
explicitly. The root equation is part of the original Pisot hypotheses. -/
theorem independent_of_irreducible_charpoly
    (β : K) (v : Fin n → K) (M : Matrix (Fin n) (Fin n) ℚ)
    (hirr : Irreducible M.charpoly)
    (hroot : Polynomial.aeval β M.charpoly = 0)
    (hv : v ≠ 0)
    (heigen : ∀ j, β * v j = ∑ i, (M i j) • v i) :
    LinearIndependent ℚ v := by
  apply independent_of_degree_of_eigenrelation β v M
  · rw [minpoly_eq_charpoly β M hirr hroot, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  · exact hv
  · exact heigen


/-- The exact additive embedding of the integer population lattice. -/
@[expose] def populationHeight (v : Fin n → K) : (Fin n → ℤ) →+ K where
  toFun u := ∑ i, (u i : ℚ) • v i
  map_zero' := by simp
  map_add' u w := by
    simp only [Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

theorem populationHeight_injective (v : Fin n → K)
    (hli : LinearIndependent ℚ v) :
    Function.Injective (populationHeight v) := by
  intro u w h
  have hs : ∑ i, ((u i : ℚ) - (w i : ℚ)) • v i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have hc := Fintype.linearIndependent_iff.mp hli
    (fun i => (u i : ℚ) - (w i : ℚ)) hs
  funext i
  exact Int.cast_injective (sub_eq_zero.mp (hc i))

/-- Native substitution scales the population height by its Perron root.
This equality is valid without any assumption that M is unimodular. -/
theorem populationHeight_mulVec
    (β : K) (v : Fin n → K) (M : Matrix (Fin n) (Fin n) ℤ)
    (heigen : ∀ j, β * v j = ∑ i, (M i j : ℚ) • v i)
    (u : Fin n → ℤ) :
    populationHeight v (M.mulVec u) = β * populationHeight v u := by
  classical
  calc
    populationHeight v (M.mulVec u) =
        ∑ i, ∑ j, (u j : ℚ) • ((M i j : ℚ) • v i) := by
      simp only [populationHeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul, mul_comm]
    _ = ∑ j, (u j : ℚ) • (β * v j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [heigen j]
      change (∑ i : Fin n, (u j : ℚ) • ((M i j : ℚ) • v i)) =
        (u j : ℚ) • (∑ i : Fin n, (M i j : ℚ) • v i)
      exact (map_sum (LinearMap.lsmul ℚ K (u j : ℚ))
        (fun i : Fin n => (M i j : ℚ) • v i) Finset.univ).symm
    _ = β * populationHeight v u := by
      simp only [populationHeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Finset.mul_sum, mul_smul_comm]


end Papers.pisot.Pisot.Perron
