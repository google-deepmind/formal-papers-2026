/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeFastPairing
public import Papers.pisot.Pisot.NativePerron

public section

/-! # Full growth from two genuinely noncoincident native parent tiles

The input concerns membership in the actual iterated-word occurrence lists
of two positioned parents. No norm, cycle or growth rate is an input.
-/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Strip
open scoped BigOperators

/-- The physical intervals of the two positioned parents share a subinterval of positive length.
-/
@[expose] def PositiveParentOverlap (ℓ : Letter → ℝ) (i j : Letter) (z : Population) : Prop :=
  ∃ a b : ℝ, a < b ∧ 0 ≤ a ∧ b ≤ ℓ i ∧
    physicalHeight ℓ z ≤ a ∧ b ≤ physicalHeight ℓ z + ℓ j

/-- No positioned letter appears in both parent patches at any common inflation depth. -/
@[expose] def DisjointParentDescendants (σ : Substitution) (i j : Letter) (z : Population) : Prop :=
  ∀ (n : ℕ) (e : PositionedLetter), e ∈ occurrences 0 (iterWord σ n [i]) →
    e ∉ occurrences ((pushPopulation σ)^[n] z) (iterWord σ n [j])

theorem iterWord_append (σ : Substitution) (n : ℕ) (p q : Word) :
    iterWord σ n (p ++ q) = iterWord σ n p ++ iterWord σ n q := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterWord, substitute, ih]

theorem physicalHeight_iterate_pushPopulation (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hlen : IsPerronLength σ β ℓ) (n : ℕ) (u : Population) :
    physicalHeight ℓ ((pushPopulation σ)^[n] u) = β ^ n * physicalHeight ℓ u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', physicalHeight_pushPopulation σ β ℓ hlen, ih, pow_succ]
    ring

/-- A positive overlap and no common positioned child at any forward level
force a nonzero finite, closed chain with a uniform lower growth bound. -/
theorem fast_cycle_of_disjoint_parents (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hβ : 0 < β) (hlen : IsPerronLength σ β ℓ) (i j : Letter) (z : Population)
    (hoverlap : PositiveParentOverlap ℓ i j z) (hdis : DisjointParentDescendants σ i j z) :
    ∃ D : Chain, D ≠ 0 ∧ boundary D = 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * β ^ n ≤ chainL1 ((edgeSubstitution σ)^[n] D) := by
  classical
  obtain ⟨a, b, hab, haU, hbU, haL, hbL⟩ := hoverlap
  let B := markAtOffset i j z
  let s : Population := -population B.upperPrefix
  let D := wordChain s B.upperWord - wordChain s B.lowerWord
  let m : ℝ := 1 + ∑ k, ℓ k
  have hsz : s + population B.upperPrefix = 0 := by simp [s]
  have hsl : s + population B.lowerPrefix = z := by rw [B.startOffset]; simp [s]
  have hclosed : boundary D = 0 := by
    have he : population B.upperWord = population B.lowerWord := B.endpoint
    simp [D, boundary_sub, boundary_wordChain, he]
  have hsum : 0 ≤ ∑ k, ℓ k := Finset.sum_nonneg (fun k _ => (hlen.1 k).le)
  have hmpos : 0 < m := by dsimp [m]; linarith
  have hm (k : Letter) : physicalHeight ℓ (step k) ≤ m := by
    have hk : ℓ k ≤ ∑ j, ℓ j :=
      Finset.single_le_sum (fun t _ => (hlen.1 t).le) (Finset.mem_univ k)
    rw [physicalHeight_step]
    dsimp [m]
    linarith
  have hl (k : Letter) : 0 ≤ physicalHeight ℓ (step k) := by simpa using (hlen.1 k).le
  have hbound (n : ℕ) : β ^ n * (b - a) ≤ m * chainL1 ((edgeSubstitution σ)^[n] D) := by
    let f := (pushPopulation σ)^[n]
    have hn : 0 ≤ β ^ n := (pow_pos hβ n).le
    have hu : f s + population (iterWord σ n B.upperPrefix) = 0 := by
      rw [population_iterWord, ← iterate_pushPopulation_add, hsz, iterate_pushPopulation_zero]
    have hlow : f s + population (iterWord σ n B.lowerPrefix) = f z := by
      rw [population_iterWord, ← iterate_pushPopulation_add, hsl]
    have heu : f s + population (iterWord σ n B.upperPrefix) +
        population (iterWord σ n [i]) = f (step i) := by
      rw [hu, zero_add, population_iterWord]
      simp [f, population]
    have hel : f s + population (iterWord σ n B.lowerPrefix) +
        population (iterWord σ n [j]) = f (z + step j) := by
      rw [hlow, population_iterWord, show population [j] = step j by simp [population]]
      exact (iterate_pushPopulation_add σ n _ _).symm
    have hUw : iterWord σ n B.upperWord = iterWord σ n B.upperPrefix ++
        iterWord σ n [i] ++ iterWord σ n B.upperSuffix := by
      change iterWord σ n (B.upperPrefix ++ ([i] ++ B.upperSuffix)) = _
      rw [iterWord_append, iterWord_append, List.append_assoc]
    have hLw : iterWord σ n B.lowerWord = iterWord σ n B.lowerPrefix ++
        iterWord σ n [j] ++ iterWord σ n B.lowerSuffix := by
      change iterWord σ n (B.lowerPrefix ++ ([j] ++ B.lowerSuffix)) = _
      rw [iterWord_append, iterWord_append, List.append_assoc]
    rw [show (edgeSubstitution σ)^[n] D =
        wordChain (f s) (iterWord σ n B.upperWord) - wordChain (f s) (iterWord σ n B.lowerWord) by
      simp [D, f, iterate_edgeSubstitution_sub, iterate_edgeSubstitution_wordChain], hUw, hLw,
      mul_sub]
    apply finite_marked_overlap_bound (physicalHeight ℓ) (β ^ n * a) (β ^ n * b) m
      (mul_le_mul_of_nonneg_left hab.le hn) hl hm
    · rw [hu, map_zero]
      exact mul_nonneg hn haU
    · rw [heu, physicalHeight_iterate_pushPopulation σ β ℓ hlen, physicalHeight_step]
      exact mul_le_mul_of_nonneg_left hbU hn
    · rw [hlow, physicalHeight_iterate_pushPopulation σ β ℓ hlen]
      exact mul_le_mul_of_nonneg_left haL hn
    · rw [hel, physicalHeight_iterate_pushPopulation σ β ℓ hlen, map_add, physicalHeight_step]
      exact mul_le_mul_of_nonneg_left hbL hn
    · rw [hu, hlow]
      exact hdis n
  refine ⟨D, ?_, hclosed, (b - a) / m, div_pos (sub_pos.mpr hab) hmpos, ?_⟩
  · intro hD
    have h := hbound 0
    simp [hD, chainL1] at h
    linarith
  · intro n
    calc
      (b - a) / m * β ^ n = (β ^ n * (b - a)) / m := by ring
      _ ≤ chainL1 ((edgeSubstitution σ)^[n] D) :=
        (div_le_iff₀ hmpos).2 (by simpa [mul_comm] using hbound n)

end Papers.pisot.Pisot.Native
