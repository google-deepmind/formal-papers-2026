/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Native

public section

/-! # Iterated substitution on genuine words and Laurent-weighted chains -/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open scoped BigOperators

theorem population_append (p q : Word) :
    population (p ++ q) = population p + population q := by
  induction p with
  | nil => simp [population]
  | cons a p ih => simp [population, ih, add_assoc]

theorem population_substitute (σ : Substitution) (w : Word) :
    population (substitute σ w) = pushPopulation σ (population w) := by
  induction w with
  | nil => simp [substitute, population]
  | cons a w ih =>
    simpa [substitute, population, population_append] using
      congrArg (population (σ a) + ·) ih

theorem population_iterWord (σ : Substitution) (n : ℕ) (w : Word) :
    population (iterWord σ n w) = (pushPopulation σ)^[n] (population w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterWord, population_substitute, ih, Function.iterate_succ_apply']

/-- The stored edge occurs precisely at the population of its actual prefix. -/
theorem mem_occurrences_iff (u v : Population) (w : Word) (i : Letter) :
    (v, i) ∈ occurrences u w ↔
      ∃ p q : Word, w = p ++ i :: q ∧ v = u + population p := by
  induction w generalizing u with
  | nil =>
    constructor
    · simp [occurrences]
    · rintro ⟨p, q, hw, _⟩
      have hlen := congrArg List.length hw
      simp at hlen
  | cons a w ih =>
    rw [occurrences, List.mem_cons]
    constructor
    · rintro (h | h)
      · cases h
        exact ⟨[], w, rfl, by simp [population]⟩
      · obtain ⟨p, q, hw, hv⟩ := (ih (u + step a)).1 h
        exact ⟨a :: p, q, by simp [hw], by simpa [population, add_assoc] using hv⟩
    · rintro ⟨p, q, hw, hv⟩
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        left
        simp_all [population]
      | cons b p =>
        simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, hw⟩ := hw
        right
        apply (ih (u + step a)).2
        exact ⟨p, q, hw, by simpa [population, add_assoc] using hv⟩

theorem edgeSubstitution_semilinear (σ : Substitution) (A : Laurent) (C : Chain) :
    edgeSubstitution σ (fun i => A * C i) =
      fun i => alpha σ A * edgeSubstitution σ C i := by
  funext i
  simp [edgeSubstitution, Finset.mul_sum, mul_left_comm]

theorem iterate_edgeSubstitution_semilinear (σ : Substitution) (n : ℕ)
    (A : Laurent) (C : Chain) :
    (edgeSubstitution σ)^[n] (fun i => A * C i) =
      fun i => (alpha σ)^[n] A * (edgeSubstitution σ)^[n] C i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, edgeSubstitution_semilinear]
    simp only [Function.iterate_succ_apply']

theorem iterate_edgeSubstitution_wordChain (σ : Substitution) (u : Population) (w : Word)
    (n : ℕ) :
    (edgeSubstitution σ)^[n] (wordChain u w) =
      wordChain ((pushPopulation σ)^[n] u) (iterWord σ n w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, edgeSubstitution_wordChain,
      Function.iterate_succ_apply', iterWord]

/-- Every algebraic coefficient is exactly the multiplicity of the
corresponding positioned letter in the iterated substitution word. -/
theorem iterate_wordChain_coeff (σ : Substitution) (u v : Population) (w : Word)
    (i : Letter) (n : ℕ) :
    ((edgeSubstitution σ)^[n] (wordChain u w) i).coeff v =
      ((occurrences ((pushPopulation σ)^[n] u) (iterWord σ n w)).count (v, i) : ℚ) := by
  rw [iterate_edgeSubstitution_wordChain, wordChain_coeff]

theorem iterate_wordChain_coeff_ne_zero_iff (σ : Substitution) (u v : Population)
    (w : Word) (i : Letter) (n : ℕ) :
    ((edgeSubstitution σ)^[n] (wordChain u w) i).coeff v ≠ 0 ↔
      ∃ p q : Word, iterWord σ n w = p ++ i :: q ∧
        v = (pushPopulation σ)^[n] u + population p := by
  rw [iterate_edgeSubstitution_wordChain, wordChain_coeff_ne_zero_iff, mem_occurrences_iff]

end Papers.pisot.Pisot.Native
