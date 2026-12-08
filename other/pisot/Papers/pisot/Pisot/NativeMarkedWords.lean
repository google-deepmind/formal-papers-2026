/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeIterates
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

/-! # Positive marked words at a prescribed signed population offset

The construction is for arbitrary formal positive words. Their designated
tiles can be copied from two legal tilings without imposing legality on the
auxiliary prefixes and suffixes.
-/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open scoped BigOperators

/-- Concatenate blocks of each letter with the prescribed multiplicity. -/
def wordFromCounts (c : Letter → ℕ) : Word :=
  (List.ofFn fun i : Letter => List.replicate (c i) i).flatten

theorem population_wordFromCounts (c : Letter → ℕ) (i : Letter) :
    population (wordFromCounts c) i = (c i : ℤ) := by
  rw [population_apply_count, wordFromCounts, List.count_flatten, List.map_ofFn, List.sum_ofFn]
  simp [List.count_replicate]

/-- Two words with marked letters, prescribed population offset and a common end population. -/
structure BalancedMarkedWords (i j : Letter) (z : Population) where
  /-- Letters before the marked letter in the upper word. -/
  upperPrefix : Word
  /-- Letters before the marked letter in the lower word. -/
  lowerPrefix : Word
  /-- Letters after the marked letter in the upper word. -/
  upperSuffix : Word
  /-- Letters after the marked letter in the lower word. -/
  lowerSuffix : Word
  /-- The lower marked start differs from the upper one by the prescribed population. -/
  startOffset : population lowerPrefix = population upperPrefix + z
  /-- The two complete words have equal endpoint populations. -/
  endpoint : population (upperPrefix ++ i :: upperSuffix) =
    population (lowerPrefix ++ j :: lowerSuffix)

/-- The upper prefix uses the negative part of the offset and the lower
prefix the positive part. Appending the other marked prefix balances both
words, since their swapped concatenations have the same population. -/
@[expose] def markAtOffset (i j : Letter) (z : Population) : BalancedMarkedWords i j z := by
  let p := wordFromCounts (fun k => (-(z k)).toNat)
  let q := wordFromCounts (fun k => (z k).toNat)
  refine ⟨p, q, q ++ [j], p ++ [i], ?_, ?_⟩
  · funext k
    simp only [q, p, population_wordFromCounts, Pi.add_apply]
    omega
  · simp [population_append, population, add_comm, add_left_comm]

/-- The upper word assembled from its prefix, marked letter and suffix. -/
@[expose] def BalancedMarkedWords.upperWord {i j : Letter} {z : Population}
    (B : BalancedMarkedWords i j z) : Word := B.upperPrefix ++ i :: B.upperSuffix

/-- The lower word assembled from its prefix, marked letter and suffix. -/
@[expose] def BalancedMarkedWords.lowerWord {i j : Letter} {z : Population}
    (B : BalancedMarkedWords i j z) : Word := B.lowerPrefix ++ j :: B.lowerSuffix

/-- The difference of the upper and lower word chains based at the origin. -/
noncomputable def BalancedMarkedWords.cycle {i j : Letter} {z : Population}
    (B : BalancedMarkedWords i j z) : Chain :=
  wordChain 0 B.upperWord - wordChain 0 B.lowerWord

theorem boundary_sub (C D : Chain) : boundary (C - D) = boundary C - boundary D := by
  simp [boundary, mul_sub, Finset.sum_sub_distrib]

theorem BalancedMarkedWords.cycle_closed {i j : Letter} {z : Population}
    (B : BalancedMarkedWords i j z) : boundary B.cycle = 0 := by
  have h : population B.upperWord = population B.lowerWord := B.endpoint
  simp [BalancedMarkedWords.cycle, boundary_sub, boundary_wordChain, h]

theorem edgeSubstitution_sub (σ : Substitution) (C D : Chain) :
    edgeSubstitution σ (C - D) = edgeSubstitution σ C - edgeSubstitution σ D := by
  funext i
  simp [edgeSubstitution, mul_sub, Finset.sum_sub_distrib]

theorem iterate_edgeSubstitution_sub (σ : Substitution) (n : ℕ) (C D : Chain) :
    (edgeSubstitution σ)^[n] (C - D) =
      (edgeSubstitution σ)^[n] C - (edgeSubstitution σ)^[n] D := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, edgeSubstitution_sub]
    simp only [Function.iterate_succ_apply']

theorem iterate_edgeSubstitution_add (σ : Substitution) (n : ℕ) (C D : Chain) :
    (edgeSubstitution σ)^[n] (C + D) =
      (edgeSubstitution σ)^[n] C + (edgeSubstitution σ)^[n] D := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, edgeSubstitution_add]
    simp only [Function.iterate_succ_apply']

theorem iterate_pushPopulation_zero (σ : Substitution) (n : ℕ) :
    (pushPopulation σ)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

theorem iterate_pushPopulation_add (σ : Substitution) (n : ℕ) (u v : Population) :
    (pushPopulation σ)^[n] (u + v) = (pushPopulation σ)^[n] u + (pushPopulation σ)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

theorem BalancedMarkedWords.iterate_cycle {i j : Letter} {z : Population}
    (B : BalancedMarkedWords i j z) (σ : Substitution) (n : ℕ) :
    (edgeSubstitution σ)^[n] B.cycle =
      wordChain 0 (iterWord σ n B.upperWord) - wordChain 0 (iterWord σ n B.lowerWord) := by
  simp [BalancedMarkedWords.cycle, iterate_edgeSubstitution_sub,
    iterate_edgeSubstitution_wordChain]

theorem BalancedMarkedWords.iterate_startOffset {i j : Letter} {z : Population}
    (B : BalancedMarkedWords i j z) (σ : Substitution) (n : ℕ) :
    (pushPopulation σ)^[n] (population B.lowerPrefix) =
      (pushPopulation σ)^[n] (population B.upperPrefix) + (pushPopulation σ)^[n] z := by
  rw [B.startOffset, iterate_pushPopulation_add]

theorem wordChain_marked (p : Word) (a : Letter) (q : Word) :
    wordChain 0 (p ++ a :: q) =
      wordChain 0 p + wordChain (population p) [a] + wordChain (population p + step a) q := by
  rw [wordChain_append]
  simp [wordChain, add_assoc]

/-- The middle summand is exactly the entire image of the designated parent.
The surrounding words keep their own true starts at every level. -/
theorem iterate_wordChain_marked (σ : Substitution) (n : ℕ) (p : Word) (a : Letter) (q : Word) :
    (edgeSubstitution σ)^[n] (wordChain 0 (p ++ a :: q)) =
      wordChain 0 (iterWord σ n p) +
      wordChain ((pushPopulation σ)^[n] (population p)) (iterWord σ n [a]) +
      wordChain ((pushPopulation σ)^[n] (population p + step a)) (iterWord σ n q) := by
  rw [wordChain_marked, iterate_edgeSubstitution_add, iterate_edgeSubstitution_add,
    iterate_edgeSubstitution_wordChain, iterate_edgeSubstitution_wordChain,
    iterate_edgeSubstitution_wordChain, iterate_pushPopulation_zero]

theorem wordChain_coeff_nonneg (u v : Population) (w : Word) (i : Letter) :
    0 ≤ (wordChain u w i).coeff v := by rw [wordChain_coeff]; positivity

theorem marked_descendant_coeff_le (σ : Substitution) (n : ℕ) (p : Word)
    (a : Letter) (q : Word) (k : Letter) (v : Population) :
    (wordChain ((pushPopulation σ)^[n] (population p)) (iterWord σ n [a]) k).coeff v ≤
      ((edgeSubstitution σ)^[n] (wordChain 0 (p ++ a :: q)) k).coeff v := by
  rw [iterate_wordChain_marked]
  simp only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have h₁ := wordChain_coeff_nonneg 0 v (iterWord σ n p) k
  have h₂ := wordChain_coeff_nonneg ((pushPopulation σ)^[n] (population p + step a))
    v (iterWord σ n q) k
  linarith

theorem occurrences_nodup (u : Population) (w : Word) : (occurrences u w).Nodup := by
  induction w generalizing u with
  | nil => simp [occurrences]
  | cons a w ih =>
    simp only [occurrences, List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro h
    obtain ⟨p, _, _, hv⟩ := (mem_occurrences_iff _ _ _ _).1 h
    have hc := congrFun hv a
    have hp : 0 ≤ population p a := by rw [population_apply_count]; positivity
    simp only [Pi.add_apply, step, Pi.single_eq_same] at hc
    omega

/-- Each positioned, labelled edge in a positive word has multiplicity one. -/
theorem wordChain_coeff_indicator (u v : Population) (w : Word) (i : Letter) :
    (wordChain u w i).coeff v = if (v, i) ∈ occurrences u w then 1 else 0 := by
  classical
  rw [wordChain_coeff, (occurrences_nodup u w).count]
  split <;> simp

end Papers.pisot.Pisot.Native
