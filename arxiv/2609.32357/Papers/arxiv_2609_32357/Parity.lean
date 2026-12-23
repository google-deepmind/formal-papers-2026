/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.CSP
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Four-variable parity CSPs

Section 4.3.2 of arXiv:2609.32357v1 constructs instances from systematic parity tests.
An instance has two representatives per code coordinate, one auxiliary variable per
test, and one message constraint per message coordinate.
-/

namespace Papers.arxiv_2609_32357

public section

open scoped BigOperators

/-- XOR of the four arguments in the relation `R_b` from Section 4.3. -/
@[expose] def parity4 (a b c d : Bool) : Bool := a ^^ b ^^ c ^^ d

/-- The arity-four relation `R_b` testing parity `b`. -/
@[expose] def parityRelation (b : Bool) : BooleanRelation where
  arity := 4
  tuples := Finset.univ.filter fun a => parity4 (a 0) (a 1) (a 2) (a 3) = b

/-- The tuples of `R_b` are exactly the words of parity `b`. -/
theorem mem_parityRelation (b : Bool) (x : Fin 4 → Bool) :
    x ∈ (parityRelation b).tuples ↔ parity4 (x 0) (x 1) (x 2) (x 3) = b := by
  change x ∈ (Finset.univ : Finset (Fin 4 → Bool)).filter
    (fun a : Fin 4 → Bool => parity4 (a 0) (a 1) (a 2) (a 3) = b) ↔ _
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

/-- The source language `Λ₄` consisting of the two parity relations. -/
@[expose] def parityLanguage : Language := {parityRelation false, parityRelation true}

/-- A parity constraint can repeat variables, as in the source's message constraints. -/
@[expose] def parityConstraint {V : Type} (b : Bool) (v₀ v₁ v₂ v₃ : V) : Constraint V where
  relation := parityRelation b
  scope := ![v₀, v₁, v₂, v₃]

@[simp]
theorem parityConstraint_satisfies {V : Type} (b : Bool) (v₀ v₁ v₂ v₃ : V)
    (x : V → Bool) :
    (parityConstraint b v₀ v₁ v₂ v₃).Satisfies x ↔
      parity4 (x v₀) (x v₁) (x v₂) (x v₃) = b := by
  change (fun i : Fin 4 => x (![v₀, v₁, v₂, v₃] i)) ∈ (parityRelation b).tuples ↔ _
  rw [mem_parityRelation]
  rfl

theorem parityConstraint_mem_language {V : Type} (b : Bool) (v₀ v₁ v₂ v₃ : V) :
    (parityConstraint b v₀ v₁ v₂ v₃).relation ∈ parityLanguage := by
  cases b <;> simp [parityConstraint, parityLanguage]

private theorem xor_eq_false (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

/-- One repeated variable lets a four-variable parity relation impose a binary XOR. -/
theorem parity4_with_repetition (x y b : Bool) : parity4 x y x x = b ↔ (x ^^ y) = b := by
  simp [parity4]

/-- The two four-variable tests encode the six-variable test in Section 4.3.2. -/
theorem parity4_split (a b c d e f : Bool) :
    (∃ t, parity4 a b c t = false ∧ parity4 t d e f = false) ↔
      (a ^^ b ^^ c ^^ d ^^ e ^^ f) = false := by
  simp only [parity4, xor_eq_false (a ^^ b ^^ c)]
  exact ⟨fun ⟨_, h, ht⟩ => h.symm ▸ ht, fun h => ⟨a ^^ b ^^ c, rfl, h⟩⟩

/-- Each parity relation permits differing values at any pair of distinct positions (12). -/
theorem parityRelation_irredundant (b : Bool) (i j : Fin 4) (hij : i ≠ j) :
    ∃ x : Fin 4 → Bool, x ∈ (parityRelation b).tuples ∧ x i ≠ x j := by
  simp only [mem_parityRelation]
  cases b <;> revert hij <;> fin_cases i <;> fin_cases j <;> decide

/-- Both arity-four parity relations are closed under simultaneous Boolean complementation. -/
theorem parityRelation_selfDual (b : Bool) (x : Fin 4 → Bool)
    (hx : x ∈ (parityRelation b).tuples) : (fun i => !x i) ∈ (parityRelation b).tuples := by
  simp only [mem_parityRelation, parity4] at hx ⊢
  rw [Bool.xor_assoc, Bool.not_xor_not, Bool.not_xor_not]
  rwa [Bool.xor_assoc] at hx

/-- Data used by the parity-instance construction. Tests are indexed by occurrence. -/
structure SystematicParityTests (n k m : ℕ) where
  /-- The systematic message prefix fits in the block. -/
  message_le : k ≤ n
  /-- Encode a message to a codeword. -/
  encode : (Fin k → Bool) → Fin n → Bool
  /-- Every test uses three distinct block coordinates. -/
  test : Fin m → (Fin 3 ↪ Fin n)
  /-- The codeword preserves the message in its first `k` positions. -/
  systematic : ∀ σ i, encode σ (Fin.castLE message_le i) = σ i
  /-- Each codeword satisfies each ternary parity test. -/
  test_passes : ∀ σ t, (encode σ (test t 0) ^^ encode σ (test t 1) ^^
    encode σ (test t 2)) = false

namespace SystematicParityTests

variable {n k m : ℕ}

/-- The disjoint variable set in the parity-instance construction. -/
abbrev Variable (n m : ℕ) := (Fin n × Bool) ⊕ Fin m

/-- A variable representing a code coordinate. -/
def representative (i : Fin n) (copy : Bool) : Variable n m := Sum.inl (i, copy)

/-- The first arity-four parity constraint replacing a local test. -/
def firstTest (C : SystematicParityTests n k m) (t : Fin m) : Constraint (Variable n m) :=
  parityConstraint false (representative (C.test t 0) false)
    (representative (C.test t 0) true) (representative (C.test t 1) false) (Sum.inr t)

/-- The second arity-four parity constraint replacing a local test. -/
def secondTest (C : SystematicParityTests n k m) (t : Fin m) : Constraint (Variable n m) :=
  parityConstraint false (Sum.inr t) (representative (C.test t 1) true)
    (representative (C.test t 2) false) (representative (C.test t 2) true)

/-- The single constraint fixing one message bit. -/
def messageConstraint (C : SystematicParityTests n k m) (σ : Fin k → Bool) (i : Fin k) :
    Constraint (Variable n m) :=
  let p := Fin.castLE C.message_le i
  parityConstraint (σ i) (representative p false) (representative p true)
    (representative p false) (representative p false)

/-- The multiset instance `I_σ` of Section 4.3.2. -/
@[expose] def parityInstance (C : SystematicParityTests n k m) (σ : Fin k → Bool) :
    Instance (Variable n m) :=
  ((Finset.univ : Finset (Fin m)).val.map C.firstTest +
    (Finset.univ : Finset (Fin m)).val.map C.secondTest) +
    (Finset.univ : Finset (Fin k)).val.map (C.messageConstraint σ)

theorem parityInstance_over (C : SystematicParityTests n k m) (σ : Fin k → Bool) :
    (C.parityInstance σ).Over parityLanguage := by
  intro c hc
  simp only [parityInstance, Multiset.mem_add, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and] at hc
  rcases hc with ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨i, rfl⟩)
  · exact parityConstraint_mem_language ..
  · exact parityConstraint_mem_language ..
  · exact parityConstraint_mem_language ..

/-- Witness that the instance for any message is satisfiable. -/
def encodedAssignment (C : SystematicParityTests n k m) (σ : Fin k → Bool) :
    Variable n m → Bool :=
  Sum.elim (fun p => if p.2 then false else C.encode σ p.1)
    fun t => C.encode σ (C.test t 0) ^^ C.encode σ (C.test t 1)

theorem parityInstance_satisfiable (C : SystematicParityTests n k m) (σ : Fin k → Bool) :
    (C.parityInstance σ).Satisfiable := by
  refine ⟨C.encodedAssignment σ, ?_⟩
  intro c hc
  simp only [parityInstance, Multiset.mem_add, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and] at hc
  rcases hc with ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨i, rfl⟩)
  · simp [firstTest, representative, encodedAssignment, parity4]
  · simpa [secondTest, representative, encodedAssignment, parity4] using C.test_passes σ t
  · simp [messageConstraint, representative, encodedAssignment, parity4_with_repetition,
      C.systematic]

/-- The two counts in (13). -/
theorem parityInstance_sizes (C : SystematicParityTests n k m) (σ : Fin k → Bool) :
    Fintype.card (Variable n m) = 2 * n + m ∧ (C.parityInstance σ).card = 2 * m + k := by
  simp [Variable, parityInstance, Nat.mul_two, Nat.two_mul, Nat.add_assoc]

/-- Flipping one message bit changes only the constraint fixing that bit, as in (14). -/
theorem parityInstance_erase_flip (C : SystematicParityTests n k m) (σ : Fin k → Bool)
    (i : Fin k) :
    (C.parityInstance σ).erase (C.messageConstraint σ i) =
      (C.parityInstance (Function.update σ i (!σ i))).erase
        (C.messageConstraint (Function.update σ i (!σ i)) i) := by
  classical
  let M := (Finset.univ : Finset (Fin k)).val
  have hi : i ∈ M := by simp [M]
  have hM : M = i ::ₘ M.erase i := (Multiset.cons_erase hi).symm
  change
    ((_ + _) + M.map (C.messageConstraint σ)).erase (C.messageConstraint σ i) =
      ((_ + _) + M.map (C.messageConstraint (Function.update σ i (!σ i)))).erase
        (C.messageConstraint (Function.update σ i (!σ i)) i)
  rw [hM]
  simp only [Multiset.map_cons, Multiset.add_cons, Multiset.erase_cons_head]
  congr 1
  apply Multiset.map_congr rfl
  intro j hj
  have hM_nodup : M.Nodup := (Finset.univ : Finset (Fin k)).nodup
  have hji : j ≠ i := (hM_nodup.mem_erase_iff.mp hj).1
  simp [messageConstraint, Function.update_of_ne hji]

/-- XOR the two representatives of each code coordinate. -/
def decode (x : Variable n m → Bool) (i : Fin n) : Bool :=
  x (representative i false) ^^ x (representative i true)

/-- Decoding the representatives by XOR cannot increase Hamming distance. -/
theorem hammingDist_decode_le (x y : Variable n m → Bool) :
    hammingDist (decode x : Fin n → Bool) (decode y) ≤ hammingDist x y := by
  classical
  unfold hammingDist
  let f (i : Fin n) : Variable n m :=
    representative i (decide (x (representative i false) = y (representative i false)))
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases h : x (representative i false) = y (representative i false)
    · have h' : x (representative i true) ≠ y (representative i true) := by
        intro heq
        exact hi (by simp [decode, h, heq])
      simpa [f, h] using h'
    · simp [f, h]
  · intro i _ j _ hij
    exact congrArg Prod.fst (Sum.inl.inj hij)

/-- If both replacement constraints hold, the decoded word passes their local test. -/
theorem test_passes_of_satisfies (C : SystematicParityTests n k m) (x : Variable n m → Bool)
    (t : Fin m) (h₀ : (C.firstTest t).Satisfies x) (h₁ : (C.secondTest t).Satisfies x) :
    (decode x (C.test t 0) ^^ decode x (C.test t 1) ^^ decode x (C.test t 2)) = false := by
  simp only [firstTest, secondTest, parityConstraint_satisfies] at h₀ h₁
  have h := (parity4_split _ _ _ _ _ _).mp ⟨x (Sum.inr t), h₀, h₁⟩
  simpa only [decode, Bool.xor_assoc] using h

/-- Message constraints record exactly the mismatches of the decoded message prefix. -/
theorem messageConstraint_satisfies_iff (C : SystematicParityTests n k m) (σ : Fin k → Bool)
    (x : Variable n m → Bool) (i : Fin k) :
    (C.messageConstraint σ i).Satisfies x ↔ decode x (Fin.castLE C.message_le i) = σ i := by
  simp [messageConstraint, decode, parity4_with_repetition]

/-- The failed test occurrences for a decoded word. -/
@[expose] def failedTests (C : SystematicParityTests n k m) (w : Fin n → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun t => (w (C.test t 0) ^^ w (C.test t 1) ^^ w (C.test t 2)) ≠ false

/-- Membership in `failedTests` means the three queried bits have odd parity. -/
theorem mem_failedTests {C : SystematicParityTests n k m} {w : Fin n → Bool} {t : Fin m} :
    t ∈ C.failedTests w ↔ (w (C.test t 0) ^^ w (C.test t 1) ^^ w (C.test t 2)) ≠ false := by
  simp [failedTests]

/-- The sum of failed local tests and message mismatches is bounded by violations in `I_σ`.
This is the counting step before changing the decoded prefix to the specified message. -/
theorem failedTests_add_message_mismatches_le (C : SystematicParityTests n k m)
    (σ : Fin k → Bool) (x : Variable n m → Bool) :
    (C.failedTests (decode x)).card +
      (Finset.univ.filter (fun i => decode x (Fin.castLE C.message_le i) ≠ σ i)).card ≤
      (C.parityInstance σ).violations x := by
  let F₀ := (Finset.univ : Finset (Fin m)).filter fun t => ¬ (C.firstTest t).Satisfies x
  let F₁ := (Finset.univ : Finset (Fin m)).filter fun t => ¬ (C.secondTest t).Satisfies x
  let M := (Finset.univ : Finset (Fin k)).filter fun i => ¬ (C.messageConstraint σ i).Satisfies x
  have hsubset : C.failedTests (decode x) ⊆ F₀ ∪ F₁ := by
    classical
    intro t ht
    simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      failedTests] at ht ⊢
    by_contra! h
    exact ht (C.test_passes_of_satisfies x t h.1 h.2)
  have htests := (Finset.card_le_card hsubset).trans (Finset.card_union_le F₀ F₁)
  have hmessages : M = Finset.univ.filter
      (fun i => decode x (Fin.castLE C.message_le i) ≠ σ i) := by
    ext i
    simp [M, C.messageConstraint_satisfies_iff]
  have hviolations : (C.parityInstance σ).violations x = F₀.card + F₁.card + M.card := by
    simp only [Instance.violations, parityInstance, Multiset.filter_add, Multiset.filter_map,
      Multiset.card_add, Multiset.card_map]
    rfl
  rw [hviolations, ← hmessages]
  exact Nat.add_le_add_right htests _

/-- Replace the message prefix of a word by the requested message. -/
def patchMessage (σ : Fin k → Bool) (w : Fin n → Bool) (i : Fin n) : Bool :=
  if hi : i.val < k then σ ⟨i.val, hi⟩ else w i

@[simp]
theorem patchMessage_castLE (hkn : k ≤ n) (σ : Fin k → Bool) (w : Fin n → Bool) (i : Fin k) :
    patchMessage σ w (Fin.castLE hkn i) = σ i := by
  simp [patchMessage, i.isLt]

/-- Patching two words with neighboring messages increases Hamming distance by at most one. -/
theorem hammingDist_patchMessage_flip_le (hkn : k ≤ n) (σ : Fin k → Bool) (i : Fin k)
    (x y : Fin n → Bool) :
    hammingDist (patchMessage σ x) (patchMessage (Function.update σ i (!σ i)) y) ≤
      hammingDist x y + 1 := by
  unfold hammingDist
  apply le_trans (Finset.card_le_card ?_) (Finset.card_insert_le (Fin.castLE hkn i) _)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  by_cases h : j.val < k
  · apply Finset.mem_insert.mpr
    left
    have hji : (⟨j.val, h⟩ : Fin k) = i := by
      by_contra hne
      exact hj (by simp [patchMessage, h, Function.update_of_ne hne])
    exact Fin.ext (congrArg (fun t : Fin k => t.val) hji)
  · exact Finset.mem_insert.mpr (Or.inr (by
      simpa [patchMessage, h] using hj))

/-- The tests containing a coordinate, with occurrences counted separately. -/
@[expose] def testsAt (C : SystematicParityTests n k m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun t => ∃ j : Fin 3, C.test t j = i

theorem mem_testsAt (C : SystematicParityTests n k m) (i : Fin n) (t : Fin m) :
    t ∈ C.testsAt i ↔ ∃ j : Fin 3, C.test t j = i := by
  simp [testsAt]

/-- Flipping an untested coordinate in a codeword leaves all tests satisfied. -/
theorem card_failedTests_flip_of_untested (C : SystematicParityTests n k m) (σ : Fin k → Bool)
    (i : Fin n) (hi : C.testsAt i = ∅) :
    (C.failedTests (Function.update (C.encode σ) i (!C.encode σ i))).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro t ht
  have hne (j : Fin 3) : C.test t j ≠ i := fun h => by
    have hmem := (C.mem_testsAt i t).mpr ⟨j, h⟩
    rw [hi] at hmem
    exact Finset.notMem_empty _ hmem
  have hbad : (C.encode σ (C.test t 0) ^^ C.encode σ (C.test t 1) ^^
      C.encode σ (C.test t 2)) ≠ false := by
    simpa only [failedTests, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.update_of_ne (hne 0), Function.update_of_ne (hne 1),
      Function.update_of_ne (hne 2)] using ht
  exact hbad (C.test_passes σ t)

/-- The pointwise violation bound used to obtain the approximation guarantee in Section 4.3.2.
Replacing the decoded message prefix changes at most `D` tests for each wrong message bit. -/
theorem failedTests_patchMessage_le (C : SystematicParityTests n k m) (σ : Fin k → Bool)
    (x : Variable n m → Bool) (D : ℕ) (hD : 1 ≤ D)
    (hdegree : ∀ v, (C.testsAt v).card ≤ D) :
    (C.failedTests (patchMessage σ (decode x))).card ≤
      D * (C.parityInstance σ).violations x := by
  classical
  let w := decode x
  let M := (Finset.univ : Finset (Fin k)).filter fun i => w (Fin.castLE C.message_le i) ≠ σ i
  let B := M.biUnion fun i => C.testsAt (Fin.castLE C.message_le i)
  have hsubset : C.failedTests (patchMessage σ w) ⊆ C.failedTests w ∪ B := by
    intro t ht
    by_cases h : t ∈ C.failedTests w
    · exact Finset.mem_union_left _ h
    apply Finset.mem_union_right
    by_contra htB
    have heq (j : Fin 3) : patchMessage σ w (C.test t j) = w (C.test t j) := by
      unfold patchMessage
      split
      next hi =>
        have heq_idx : Fin.castLE C.message_le (⟨(C.test t j).val, hi⟩ : Fin k) = C.test t j :=
          Fin.ext rfl
        by_contra hne
        apply htB
        refine Finset.mem_biUnion.mpr ⟨⟨(C.test t j).val, hi⟩, ?_, ?_⟩
        · simpa [M, heq_idx] using Ne.symm hne
        · simp only [testsAt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j, heq_idx.symm⟩
      next => rfl
    apply h
    simpa only [failedTests, Finset.mem_filter, Finset.mem_univ, true_and, heq] using ht
  have hB : B.card ≤ D * M.card := by
    calc B.card ≤ ∑ i ∈ M, (C.testsAt (Fin.castLE C.message_le i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ M, D := Finset.sum_le_sum fun i _ => hdegree (Fin.castLE C.message_le i)
      _ = D * M.card := by simp [Nat.mul_comm]
  calc
    (C.failedTests (patchMessage σ w)).card ≤ (C.failedTests w).card + B.card :=
      (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
    _ ≤ D * (C.failedTests w).card + D * M.card := by
      exact Nat.add_le_add (by simpa using Nat.mul_le_mul_right (C.failedTests w).card hD) hB
    _ ≤ D * (C.parityInstance σ).violations x := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left D (C.failedTests_add_message_mismatches_le σ x)

private def threeBitParityTest : SystematicParityTests 3 2 1 where
  message_le := by decide
  encode σ := ![σ 0, σ 1, σ 0 ^^ σ 1]
  test _ := Function.Embedding.refl (Fin 3)
  systematic σ i := by fin_cases i <;> rfl
  test_passes σ _ := by
    change (σ 0 ^^ σ 1 ^^ (σ 0 ^^ σ 1)) = false
    simp

/-- A single ternary parity test produces a satisfiable instance with an auxiliary variable,
two representatives per block coordinate, and two independent message constraints. -/
example (σ : Fin 2 → Bool) :
    (threeBitParityTest.parityInstance σ).Satisfiable ∧
      Fintype.card (Variable 3 1) = 7 ∧ (threeBitParityTest.parityInstance σ).card = 4 :=
  ⟨threeBitParityTest.parityInstance_satisfiable σ, threeBitParityTest.parityInstance_sizes σ⟩

end SystematicParityTests

end

end Papers.arxiv_2609_32357
