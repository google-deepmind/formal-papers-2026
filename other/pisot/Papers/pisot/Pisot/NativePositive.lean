/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Native
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Linarith

public section

/-! # Ordinary polynomials inside the native Laurent group algebra

All exponents in the genuine prefix matrix are positive-orthant exponents.
An arbitrary finite family of native Laurent polynomials can be translated
by one common monomial to lie in the same ordinary polynomial ring.
-/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open scoped BigOperators

/-- A finitely supported vector of natural polynomial exponents indexed by letters. -/
abbrev OrdinaryExponent := Letter →₀ ℕ
/-- A multivariate polynomial over the rationals with one variable for each letter. -/
abbrev OrdinaryPolynomial := MvPolynomial Letter ℚ

/-- Embed a polynomial exponent into the lattice of integer populations coordinatewise. -/
def mvExponent : OrdinaryExponent →+ Population where
  toFun a i := (a i : ℤ)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp

theorem mvExponent_injective : Function.Injective mvExponent := by
  intro a b h
  ext i
  have hc : (a i : ℤ) = (b i : ℤ) := congrFun h i
  exact_mod_cast hc

/-- Transform a natural exponent vector using the counts in the substituted words. -/
def positivePush (σ : Substitution) : OrdinaryExponent →+ OrdinaryExponent where
  toFun u := Finsupp.equivFunOnFinite.symm (fun i => ∑ j, (σ j).count i * u j)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp [mul_add, Finset.sum_add_distrib]

theorem pushPopulation_mvExponent (σ : Substitution) (u : OrdinaryExponent) :
    pushPopulation σ (mvExponent u) = mvExponent (positivePush σ u) := by
  funext i
  change (∑ j, incidence σ i j * (u j : ℤ)) = ((∑ j, (σ j).count i * u j : ℕ) : ℤ)
  simp [incidence_eq_count]

/-- Embed ordinary polynomials into the Laurent group algebra by mapping their exponents. -/
def mvEmbed : OrdinaryPolynomial →+* Laurent :=
  AddMonoidAlgebra.mapDomainRingHom ℚ mvExponent

theorem mvEmbed_injective : Function.Injective mvEmbed :=
  AddMonoidAlgebra.mapDomain_injective mvExponent_injective

@[simp] theorem mvEmbed_monomial (a : OrdinaryExponent) (q : ℚ) :
    mvEmbed (MvPolynomial.monomial a q) = AddMonoidAlgebra.single (mvExponent a) q := by
  change AddMonoidAlgebra.mapDomain mvExponent (AddMonoidAlgebra.single a q) = _
  simp

@[simp] theorem mvExponent_single (i : Letter) :
    mvExponent (Finsupp.single i 1) = step i := by
  funext j
  by_cases h : i = j
  · subst j
    simp [mvExponent, step]
  · simp [mvExponent, step, Ne.symm h]

@[simp] theorem mvEmbed_X (i : Letter) :
    mvEmbed (MvPolynomial.X i) = monomial (step i) := by
  simp [MvPolynomial.X, monomial]

@[simp] theorem mvEmbed_boundaryRow (i : Letter) :
    mvEmbed (MvPolynomial.X i - 1) = boundaryRow i := by simp [boundaryRow]

/-- The polynomial ring endomorphism induced by substitution on natural exponents. -/
@[expose] def ordinaryAlpha (σ : Substitution) : OrdinaryPolynomial →+* OrdinaryPolynomial :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (positivePush σ)

theorem mvEmbed_ordinaryAlpha (σ : Substitution) (p : OrdinaryPolynomial) :
    mvEmbed (ordinaryAlpha σ p) = alpha σ (mvEmbed p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    change mvEmbed (AddMonoidAlgebra.mapDomain (positivePush σ)
      (AddMonoidAlgebra.single u c)) = _
    simp [alpha, mvEmbed, AddMonoidAlgebra.mapDomain_single,
      MvPolynomial.monomial, pushPopulation_mvExponent]
  | add p q hp hq => simp [hp, hq]

/-- Trace a word from a natural exponent vector and record its edges as ordinary monomials. -/
def ordinaryWordChain (u : OrdinaryExponent) : Word → Letter → OrdinaryPolynomial
  | [] => 0
  | a :: w => fun i => (if a = i then MvPolynomial.monomial u 1 else 0) +
      ordinaryWordChain (u + Finsupp.single a 1) w i

theorem mvEmbed_ordinaryWordChain (u : OrdinaryExponent) (w : Word) (i : Letter) :
    mvEmbed (ordinaryWordChain u w i) = wordChain (mvExponent u) w i := by
  induction w generalizing u with
  | nil => simp [ordinaryWordChain, wordChain]
  | cons a w ih =>
    by_cases h : a = i
    · subst a
      simp [ordinaryWordChain, wordChain, edge, monomial, ih]
    · simp [ordinaryWordChain, wordChain, edge, ih, h, Ne.symm h]

/-- The polynomial matrix whose columns trace the words substituted for the letters. -/
def ordinaryPrefixMatrix (σ : Substitution) : Matrix Letter Letter OrdinaryPolynomial :=
  fun i j => ordinaryWordChain 0 (σ j) i

@[simp] theorem mvEmbed_ordinaryPrefixMatrix (σ : Substitution) (i j : Letter) :
    mvEmbed (ordinaryPrefixMatrix σ i j) = prefixMatrix σ i j := by
  simp [ordinaryPrefixMatrix, prefixMatrix, mvEmbed_ordinaryWordChain]

theorem evalOne_eq_augmentation_mvEmbed (p : OrdinaryPolynomial) :
    MvPolynomial.eval (fun _ => (1 : ℚ)) p = augmentation (mvEmbed p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    simp [MvPolynomial.eval_monomial, augmentation, AddMonoidAlgebra.liftNC_single]
  | add p q hp hq => simp [hp, hq]

theorem evalOne_ordinaryPrefixMatrix (σ : Substitution) (i j : Letter) :
    MvPolynomial.eval (fun _ => (1 : ℚ)) (ordinaryPrefixMatrix σ i j) =
      (incidence σ i j : ℚ) := by
  rw [evalOne_eq_augmentation_mvEmbed, mvEmbed_ordinaryPrefixMatrix, augmentation_prefixMatrix]

/-- Take the natural part of each coordinate of an integer population vector. -/
def nonnegativeExponent (u : Population) : OrdinaryExponent :=
  Finsupp.equivFunOnFinite.symm (fun i => (u i).toNat)

theorem mvExponent_nonnegativeExponent (u : Population) (h : ∀ i, 0 ≤ u i) :
    mvExponent (nonnegativeExponent u) = u := by
  funext i
  exact Int.toNat_of_nonneg (h i)

/-- A single translate clears negative coordinates simultaneously in every
entry of any finite family. The bound sums absolute coordinates over its
finite combined support, so the construction also works for a zero family. -/
theorem simultaneous_ordinary_lift {ι : Type*} [Finite ι] (P : ι → Laurent) :
    ∃ t : Population, ∃ Q : ι → OrdinaryPolynomial,
      ∀ i, mvEmbed (Q i) = monomial t * P i := by
  classical
  let _ := Fintype.ofFinite ι
  let s : Finset Population := Finset.univ.biUnion (fun i => (P i).coeff.support)
  let t : Population := fun k => ∑ u ∈ s, |u k|
  have hclear (i : ι) (u : Population) (hu : u ∈ (P i).coeff.support) :
      ∀ k, 0 ≤ (t + u) k := by
    intro k
    have hus : u ∈ s := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩
    have hsum : |u k| ≤ t k :=
      Finset.single_le_sum (fun (v : Population) (_ : v ∈ s) => abs_nonneg (v k)) hus
    change 0 ≤ t k + u k
    linarith [neg_le_abs (u k)]
  refine ⟨t, fun i => ∑ u ∈ (P i).coeff.support,
    MvPolynomial.monomial (nonnegativeExponent (t + u)) ((P i).coeff u), ?_⟩
  intro i
  rw [map_sum]
  calc
    _ = ∑ u ∈ (P i).coeff.support, AddMonoidAlgebra.single (t + u) ((P i).coeff u) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [mvEmbed_monomial, mvExponent_nonnegativeExponent (t + u) (hclear i u hu)]
    _ = ∑ u ∈ (P i).coeff.support, monomial t * AddMonoidAlgebra.single u ((P i).coeff u) := by
      simp [monomial]
    _ = monomial t * (P i).coeff.sum AddMonoidAlgebra.single := by rw [← Finset.mul_sum]; rfl
    _ = monomial t * P i := by rw [AddMonoidAlgebra.sum_coeff_single]

end Papers.pisot.Pisot.Native
