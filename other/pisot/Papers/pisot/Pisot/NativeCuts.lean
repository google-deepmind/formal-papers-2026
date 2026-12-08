/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeMarkedWords

public section

/-! # The signed chain of finite whole-word segments cut from two packets

A row is an actual finite word together with the common-grid position of
its first vertex. Initial and terminal vertices may match under different
permutations. All counts retain the original multiplicities.
-/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- A word recorded together with the population vector where its path starts. -/
structure RegisteredSegment where
  /-- Population vector at the start of the segment. -/
  start : Population
  /-- Consecutive letters traversed by the segment. -/
  word : Word

/-- Population vector at the end of a registered word segment. -/
@[expose]
def RegisteredSegment.finish (R : RegisteredSegment) : Population := R.start + population R.word

/-- Concatenate the lists of positioned letters of the registered segments. -/
@[expose] def packetOccurrences (P : List RegisteredSegment) : List (Population × Letter) :=
  P.flatMap (fun R => occurrences R.start R.word)

/-- Sum of the edge chains traced by the registered segments. -/
@[expose] noncomputable def packetChain (P : List RegisteredSegment) : Chain :=
  (P.map (fun R => wordChain R.start R.word)).sum

/-- Difference between the edge chains of two packets of registered segments. -/
@[expose] noncomputable def packetCutCycle (P Q : List RegisteredSegment) : Chain :=
  packetChain P - packetChain Q

theorem packetChain_coeff (P : List RegisteredSegment) (u : Population) (i : Letter) :
    (packetChain P i).coeff u = ((packetOccurrences P).count (u, i) : ℚ) := by
  induction P with
  | nil => simp [packetChain, packetOccurrences]
  | cons R P ih =>
    change ((wordChain R.start R.word + packetChain P) i).coeff u = _
    simp [packetOccurrences, wordChain_coeff, ih]

theorem boundary_packetChain (P : List RegisteredSegment) :
    boundary (packetChain P) =
      ((P.map RegisteredSegment.finish).map monomial).sum -
        ((P.map RegisteredSegment.start).map monomial).sum := by
  induction P with
  | nil => simp [packetChain]
  | cons R P ih =>
    change boundary (wordChain R.start R.word + packetChain P) = _
    rw [boundary_add, boundary_wordChain, ih]
    simp only [List.map_cons, List.sum_cons, RegisteredSegment.finish]
    abel

theorem packetCutCycle_closed {P Q : List RegisteredSegment}
    (hStart : (P.map RegisteredSegment.start).Perm (Q.map RegisteredSegment.start))
    (hEnd : (P.map RegisteredSegment.finish).Perm (Q.map RegisteredSegment.finish)) :
    boundary (packetCutCycle P Q) = 0 := by
  rw [packetCutCycle, boundary_sub, boundary_packetChain, boundary_packetChain,
    (hStart.map monomial).sum_eq, (hEnd.map monomial).sum_eq, sub_self]

theorem packetCutCycle_coeff (P Q : List RegisteredSegment) (u : Population) (i : Letter) :
    (packetCutCycle P Q i).coeff u =
      ((packetOccurrences P).count (u, i) : ℚ) - ((packetOccurrences Q).count (u, i) : ℚ) := by
  simp [packetCutCycle, packetChain_coeff]

theorem packetCutCycle_ne_zero {P Q : List RegisteredSegment} {u : Population} {i : Letter}
    (h : (packetOccurrences P).count (u, i) ≠ (packetOccurrences Q).count (u, i)) :
    packetCutCycle P Q ≠ 0 := by
  intro hzero
  have he := congrArg (fun C : Chain => (C i).coeff u) hzero
  change (packetCutCycle P Q i).coeff u = 0 at he
  rw [packetCutCycle_coeff, sub_eq_zero] at he
  exact h (by exact_mod_cast he)

/-- Inflate each starting population and substitute each segment word `n` times. -/
@[expose] def inflateSegments (σ : Substitution) (n : ℕ) (P : List RegisteredSegment) :
    List RegisteredSegment :=
  P.map (fun R => ⟨(pushPopulation σ)^[n] R.start, iterWord σ n R.word⟩)

@[simp] theorem iterate_edgeSubstitution_zero (σ : Substitution) (n : ℕ) :
    (edgeSubstitution σ)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

theorem inflate_packetChain (σ : Substitution) (n : ℕ) (P : List RegisteredSegment) :
    (edgeSubstitution σ)^[n] (packetChain P) = packetChain (inflateSegments σ n P) := by
  induction P with
  | nil => simp [packetChain, inflateSegments]
  | cons R P ih =>
    change (edgeSubstitution σ)^[n] (wordChain R.start R.word + packetChain P) =
      wordChain ((pushPopulation σ)^[n] R.start) (iterWord σ n R.word) +
      packetChain (inflateSegments σ n P)
    rw [iterate_edgeSubstitution_add, iterate_edgeSubstitution_wordChain, ih]

/-- This is an exact coefficient identity at every level, also for
cross-cut parents whose complete copies cancel on the two sides. -/
theorem inflate_packetCutCycle_coeff (σ : Substitution) (n : ℕ) (P Q : List RegisteredSegment)
    (u : Population) (i : Letter) :
    ((edgeSubstitution σ)^[n] (packetCutCycle P Q) i).coeff u =
      ((packetOccurrences (inflateSegments σ n P)).count (u, i) : ℚ) -
        ((packetOccurrences (inflateSegments σ n Q)).count (u, i) : ℚ) := by
  rw [packetCutCycle, iterate_edgeSubstitution_sub, inflate_packetChain, inflate_packetChain]
  exact packetCutCycle_coeff _ _ _ _

end Papers.pisot.Pisot.Native
