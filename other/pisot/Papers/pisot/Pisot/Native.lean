/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.Abel

/-! # A substitution, its prefix matrix and its action on population chains

Every term in a column of the prefix matrix comes from a letter occurrence at
the actual abelianized prefix. All words, including auxiliary positive words
outside the legal language, are handled by the same operator.
-/

public section

namespace Papers.pisot.Pisot.Native

open scoped BigOperators

/-- The number of letters of the substitution under consideration. -/
class AlphabetSize (alphabetCard : outParam ℕ) : Prop where
  /-- The alphabet cardinality is strictly positive. -/
  pos : 0 < alphabetCard

namespace AlphabetSize

/-- The positive natural number specifying the alphabet. -/
abbrev positiveCard {alphabetCard : ℕ} [h : AlphabetSize alphabetCard] : {n : ℕ // 0 < n} :=
  ⟨alphabetCard, h.pos⟩

/-- The cardinality represented by a positive alphabet-size witness. -/
abbrev card {alphabetCard : ℕ} [AlphabetSize alphabetCard] : ℕ :=
  (positiveCard (alphabetCard := alphabetCard)).val

theorem two_le {alphabetCard : ℕ} [AlphabetSize alphabetCard]
    [Nat.AtLeastTwo alphabetCard] : 2 ≤ card := Nat.AtLeastTwo.prop

end AlphabetSize

scoped instance {alphabetCard : ℕ} [AlphabetSize alphabetCard] :
    NeZero (AlphabetSize.card) := ⟨(AlphabetSize.positiveCard (alphabetCard := alphabetCard)).2.ne'⟩

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- A letter of the finite alphabet of the specified positive cardinality. -/
abbrev Letter := Fin AlphabetSize.card

theorem letter_zero_ne_one [Nat.AtLeastTwo AlphabetSize.card] : (0 : Letter) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  change 0 = 1 % AlphabetSize.card at hv
  rw [Nat.mod_eq_of_lt AlphabetSize.two_le] at hv
  exact Nat.zero_ne_one hv

/-- A finite list of letters. -/
abbrev Word := List Letter
/-- An assignment of a finite word to each letter. -/
abbrev Substitution := Letter → Word
/-- An integer vector indexed by the letters of the alphabet. -/
abbrev Population := Letter → ℤ
/-- The rational group algebra of integer population vectors. -/
abbrev Laurent := AddMonoidAlgebra ℚ Population
/-- A family of Laurent polynomials indexed by the edge label. -/
abbrev Chain := Letter → Laurent

/-- The unit population vector of a letter. -/
@[expose] def step (a : Letter) : Population := Pi.single a 1

/-- The vector of letter counts of a finite word. -/
@[expose] def population : Word → Population
  | [] => 0
  | a :: w => step a + population w

theorem population_apply_count (w : Word) (i : Letter) :
    population w i = (w.count i : ℤ) := by
  induction w with
  | nil => simp [population]
  | cons a w ih =>
    by_cases h : a = i
    · subst a
      simp [population, step, ih, add_comm]
    · simp [population, step, ih, h, Ne.symm h]

/-- The integer matrix whose column at `j` counts letters in the image of `j`. -/
@[expose] def incidence (σ : Substitution) : Matrix Letter Letter ℤ :=
  fun i j => population (σ j) i

theorem incidence_eq_count (σ : Substitution) (i j : Letter) :
    incidence σ i j = ((σ j).count i : ℤ) :=
  population_apply_count _ _

/-- Replace every letter of a word and concatenate the resulting words. -/
@[expose] def substitute (σ : Substitution) (w : Word) : Word := w.flatMap σ

/-- Iterate the word substitution the specified number of times. -/
@[expose] def iterWord (σ : Substitution) : ℕ → Word → Word
  | 0, w => w
  | n + 1, w => substitute σ (iterWord σ n w)

/-- List each letter together with the population vector of its start, beginning at `u`. -/
@[expose] def occurrences (u : Population) : Word → List (Population × Letter)
  | [] => []
  | a :: w => (u, a) :: occurrences (u + step a) w

noncomputable section

/-- The Laurent monomial with exponent `u` and coefficient one. -/
@[expose] def monomial (u : Population) : Laurent := AddMonoidAlgebra.single u 1

@[simp] theorem monomial_zero : monomial 0 = 1 := rfl

@[simp] theorem monomial_mul (u v : Population) :
    monomial u * monomial v = monomial (u + v) := by
  simp [monomial]

/-- A unit edge of the specified label based at the population vector `u`. -/
@[expose] def edge (u : Population) (a : Letter) : Chain := Pi.single a (monomial u)

/-- Sum the consecutive labelled edges of a word along its population path. -/
@[expose] def wordChain (u : Population) : Word → Chain
  | [] => 0
  | a :: w => edge u a + wordChain (u + step a) w

theorem wordChain_coeff (u v : Population) (w : Word) (i : Letter) :
    (wordChain u w i).coeff v = ((occurrences u w).count (v, i) : ℚ) := by
  induction w generalizing u with
  | nil => simp [wordChain, occurrences]
  | cons a w ih =>
    by_cases h : (u, a) = (v, i)
    · cases h
      simp [wordChain, occurrences, edge, monomial, ih, add_comm]
    · by_cases ha : a = i
      · subst a
        have huv : u ≠ v := fun e => h (by rw [e])
        simp [wordChain, occurrences, edge, monomial, ih, huv, h]
      · simp [wordChain, occurrences, edge, ih, Ne.symm ha, h]

theorem wordChain_coeff_ne_zero_iff (u v : Population) (w : Word) (i : Letter) :
    (wordChain u w i).coeff v ≠ 0 ↔ (v, i) ∈ occurrences u w := by
  rw [wordChain_coeff]
  simp [List.count_eq_zero]

theorem wordChain_append (u : Population) (v w : Word) :
    wordChain u (v ++ w) = wordChain u v + wordChain (u + population v) w := by
  induction v generalizing u with
  | nil => simp [wordChain, population]
  | cons a v ih => simp [wordChain, population, ih, add_assoc]

theorem wordChain_translate (u v : Population) (w : Word) (i : Letter) :
    wordChain (u + v) w i = monomial u * wordChain v w i := by
  induction w generalizing v with
  | nil => simp [wordChain]
  | cons a w ih =>
    by_cases h : a = i
    · subst a
      simp [wordChain, edge, mul_add, add_assoc, ih]
    · simp [wordChain, edge, add_assoc, ih, Ne.symm h]

/-- Laurent polynomial giving the boundary of the unit edge with label `i`. -/
@[expose] def boundaryRow (i : Letter) : Laurent := monomial (step i) - 1

/-- The boundary of a labelled edge chain in the population lattice. -/
@[expose] def boundary (C : Chain) : Laurent := ∑ i, boundaryRow i * C i

@[simp] theorem boundary_zero : boundary 0 = 0 := by simp [boundary]

theorem boundary_add (C D : Chain) : boundary (C + D) = boundary C + boundary D := by
  simp [boundary, mul_add, Finset.sum_add_distrib]

theorem boundary_edge (u : Population) (a : Letter) :
    boundary (edge u a) = monomial (u + step a) - monomial u := by
  classical
  rw [boundary, Finset.sum_eq_single a]
  · simp [boundaryRow, edge, sub_mul, add_comm]
  · intro j _ h
    simp [edge, Pi.single_eq_of_ne h]
  · simp

theorem boundary_wordChain (u : Population) (w : Word) :
    boundary (wordChain u w) = monomial (u + population w) - monomial u := by
  induction w generalizing u with
  | nil => simp [wordChain, population]
  | cons a w ih =>
    simp only [wordChain, boundary_add, boundary_edge, ih, population, add_assoc]
    abel

/-- Column `j` records the labelled edge chain of the substituted word at `j`. -/
@[expose] def prefixMatrix (σ : Substitution) : Matrix Letter Letter Laurent :=
  fun i j => wordChain 0 (σ j) i

/-- The additive map on populations given by the substitution incidence matrix. -/
@[expose] def pushPopulation (σ : Substitution) : Population →+ Population :=
  (incidence σ).mulVecLin.toAddMonoidHom

@[simp] theorem pushPopulation_step (σ : Substitution) (a : Letter) :
    pushPopulation σ (step a) = population (σ a) := by
  change (incidence σ).mulVec (Pi.single a 1) = _
  rw [Matrix.mulVec_single_one]
  rfl

/-- The Laurent ring endomorphism induced by the substitution on population exponents. -/
@[expose] def alpha (σ : Substitution) : Laurent →+* Laurent :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (pushPopulation σ)

@[simp] theorem alpha_monomial (σ : Substitution) (u : Population) :
    alpha σ (monomial u) = monomial (pushPopulation σ u) := by
  simp [alpha, monomial]

/-- The prefix-column form of the boundary identity dJ = α(d). -/
theorem boundary_prefix_column (σ : Substitution) (j : Letter) :
    boundary (fun i => prefixMatrix σ i j) = alpha σ (boundaryRow j) := by
  change boundary (wordChain 0 (σ j)) = _
  simp [boundary_wordChain, boundaryRow]

/-- Substitute each labelled edge, translating its start by the induced population map. -/
@[expose] def edgeSubstitution (σ : Substitution) (C : Chain) : Chain :=
  fun i => ∑ j, prefixMatrix σ i j * alpha σ (C j)

theorem edgeSubstitution_eq_mulVec (σ : Substitution) (C : Chain) :
    edgeSubstitution σ C = (prefixMatrix σ).mulVec (fun j => alpha σ (C j)) := rfl

@[simp] theorem edgeSubstitution_zero (σ : Substitution) : edgeSubstitution σ 0 = 0 := by
  funext i
  simp [edgeSubstitution]

theorem edgeSubstitution_add (σ : Substitution) (C D : Chain) :
    edgeSubstitution σ (C + D) = edgeSubstitution σ C + edgeSubstitution σ D := by
  funext i
  simp [edgeSubstitution, mul_add, Finset.sum_add_distrib]

/-- Substitution carries every edge to the full positive path spelling its image. -/
theorem edgeSubstitution_edge (σ : Substitution) (u : Population) (a : Letter) :
    edgeSubstitution σ (edge u a) = wordChain (pushPopulation σ u) (σ a) := by
  classical
  funext i
  rw [edgeSubstitution, Finset.sum_eq_single a]
  · simpa [edge, prefixMatrix, mul_comm] using
      (wordChain_translate (pushPopulation σ u) 0 (σ a) i).symm
  · intro j _ h
    simp [edge, Pi.single_eq_of_ne h]
  · simp

theorem edgeSubstitution_wordChain (σ : Substitution) (u : Population) (w : Word) :
    edgeSubstitution σ (wordChain u w) =
      wordChain (pushPopulation σ u) (substitute σ w) := by
  induction w generalizing u with
  | nil => simp [wordChain, substitute]
  | cons a w ih =>
    simp [wordChain, substitute, edgeSubstitution_add, edgeSubstitution_edge,
      ih, wordChain_append]

theorem boundary_edgeSubstitution (σ : Substitution) (C : Chain) :
    boundary (edgeSubstitution σ C) = alpha σ (boundary C) := by
  classical
  calc
    boundary (edgeSubstitution σ C) =
        ∑ j, (∑ i, boundaryRow i * prefixMatrix σ i j) * alpha σ (C j) := by
      simp only [boundary, edgeSubstitution, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ j, alpha σ (boundaryRow j) * alpha σ (C j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← boundary_prefix_column σ j]
      rfl
    _ = alpha σ (boundary C) := by simp [boundary]

theorem closed_edgeSubstitution (σ : Substitution) {C : Chain} (h : boundary C = 0) :
    boundary (edgeSubstitution σ C) = 0 := by simp [boundary_edgeSubstitution, h]

/-- The additive map that evaluates every population monomial at one. -/
@[expose] def augmentation : Laurent →+ ℚ :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id ℚ) (fun _ => 1)

@[simp] theorem augmentation_monomial (u : Population) : augmentation (monomial u) = 1 := by
  simp [augmentation, monomial, AddMonoidAlgebra.liftNC_single]

theorem augmentation_wordChain (u : Population) (w : Word) (i : Letter) :
    augmentation (wordChain u w i) = (w.count i : ℚ) := by
  induction w generalizing u with
  | nil => simp [wordChain]
  | cons a w ih =>
    by_cases h : a = i
    · subst a
      simp [wordChain, edge, ih, add_comm]
    · simp [wordChain, edge, ih, h, Ne.symm h]

theorem augmentation_prefixMatrix (σ : Substitution) (i j : Letter) :
    augmentation (prefixMatrix σ i j) = (incidence σ i j : ℚ) := by
  simp [prefixMatrix, augmentation_wordChain, incidence_eq_count]

end
end Papers.pisot.Pisot.Native
