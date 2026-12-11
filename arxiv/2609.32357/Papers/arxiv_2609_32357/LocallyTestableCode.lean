/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.PPTransferIndex
public import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.Data.Finset.Sort

/-! # Systematic locally testable codes and their induced CSPs

Definitions 4.12, 4.13, and 4.15 of arXiv:2609.32357v1. One index is used for each local test
occurrence, including when multiple tests query the same set of coordinates.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

/-- The encoder, with the code itself its range. Injectivity gives a bijection onto the code. -/
structure BinaryCode (n k : ℕ) where
  /-- The message has at least one bit. -/
  message_pos : 0 < k
  /-- The message fits in the block. -/
  message_le : k ≤ n
  /-- The encoder from messages to block words. -/
  encode : (Fin k → Bool) → (Fin n → Bool)
  /-- Distinct messages give distinct codewords. -/
  encode_injective : Function.Injective encode

namespace BinaryCode

variable {n k : ℕ}

/-- Code rate as a function of the block and message sizes. For a code the block size is
positive by `message_pos` and `message_le`. -/
@[expose] def rate (n k : ℕ) : ℝ := (k : ℝ) / n

/-- The minimum unnormalized Hamming distance between distinct codewords. -/
def minimumDistance (C : BinaryCode n k) : ℕ :=
  sInf {d | ∃ σ τ, σ ≠ τ ∧ d = hammingDist (C.encode σ) (C.encode τ)}

/-- Relative distance uses the block size for normalization. -/
@[expose] def relativeDistance (C : BinaryCode n k) : ℝ := (C.minimumDistance : ℝ) / n

/-- The encoder leaves every bit of the message prefix unchanged. -/
@[expose] def Systematic (C : BinaryCode n k) : Prop :=
  ∀ σ i, C.encode σ (Fin.castLE C.message_le i) = σ i

theorem minimumDistance_le (C : BinaryCode n k) {σ τ : Fin k → Bool} (h : σ ≠ τ) :
    C.minimumDistance ≤ hammingDist (C.encode σ) (C.encode τ) :=
  Nat.sInf_le ⟨σ, τ, h, rfl⟩

theorem minimumDistance_pos (C : BinaryCode n k) : 0 < C.minimumDistance := by
  let s := {d | ∃ σ τ, σ ≠ τ ∧ d = hammingDist (C.encode σ) (C.encode τ)}
  have hn : s.Nonempty := by
    let σ : Fin k → Bool := fun _ => false
    let τ : Fin k → Bool := fun _ => true
    have h : σ ≠ τ := fun he => by
      have he' : false = true := congrFun he ⟨0, C.message_pos⟩
      contradiction
    exact ⟨_, σ, τ, h, rfl⟩
  obtain ⟨σ, τ, hne, heq⟩ := Nat.sInf_mem hn
  change 0 < sInf s
  rw [heq]
  exact hammingDist_pos.mpr (C.encode_injective.ne hne)

/-- Choose a nearest codeword and recover its message. The code is nonempty. -/
theorem exists_nearest (C : BinaryCode n k) (w : Fin n → Bool) :
    ∃ σ, hammingDist w (C.encode σ) = TauCeti.hammingDistInf w (Set.range C.encode) := by
  obtain ⟨_, ⟨σ, rfl⟩, h⟩ :=
    TauCeti.exists_mem_hammingDist_eq_hammingDistInf w (Set.range_nonempty C.encode)
  exact ⟨σ, h⟩

end BinaryCode

/-- A tested subset and the allowed local views on precisely that subset. -/
structure BinaryLocalTest (n : ℕ) where
  /-- The tested coordinates. -/
  scope : Finset (Fin n)
  /-- The local views accepted by this occurrence. -/
  allowed : Finset (↥scope → Bool)

namespace BinaryLocalTest

variable {n k : ℕ}

/-- A block word passes a local test when its restriction is an allowed view. -/
@[expose] def Accepts (t : BinaryLocalTest n) (w : Fin n → Bool) : Prop :=
  (fun i : ↥t.scope => w i.val) ∈ t.allowed

instance (t : BinaryLocalTest n) (w : Fin n → Bool) : Decidable (t.Accepts w) :=
  inferInstanceAs (Decidable ((fun i : ↥t.scope => w i.val) ∈ t.allowed))

/-- The suffix coordinates are the block indices outside the message prefix. -/
abbrev Suffix (n k : ℕ) := {i : Fin n // k ≤ i.val}

/-- Combine the message prefix and a suffix assignment into a full block word. -/
@[expose] def assemble (σ : Fin k → Bool) (x : Suffix n k → Bool) (i : Fin n) : Bool :=
  if h : i.val < k then σ ⟨i.val, h⟩ else x ⟨i, Nat.le_of_not_gt h⟩

@[simp]
theorem assemble_castLE (hkn : k ≤ n) (σ : Fin k → Bool) (x : Suffix n k → Bool) (i : Fin k) :
    assemble σ x (Fin.castLE hkn i) = σ i := by simp [assemble, i.isLt]

@[simp]
theorem assemble_suffix (σ : Fin k → Bool) (x : Suffix n k → Bool) (i : Suffix n k) :
    assemble σ x i.val = x i := by simp [assemble, Nat.not_lt_of_ge i.property]

/-- The queried variables left after fixing the prefix. -/
def suffixScope (t : BinaryLocalTest n) (k : ℕ) : Finset (Suffix n k) :=
  Finset.univ.filter fun i => i.val ∈ t.scope

private def scopeOrder (t : BinaryLocalTest n) (k : ℕ) :
    Fin (t.suffixScope k).card ≃ ↥(t.suffixScope k) :=
  (t.suffixScope k).orderIsoOfFin rfl |>.toEquiv

private def localView (t : BinaryLocalTest n) (σ : Fin k → Bool)
    (a : Fin (t.suffixScope k).card → Bool) (i : ↥t.scope) : Bool :=
  if h : i.val.val < k then σ ⟨i.val.val, h⟩ else
    a ((t.scopeOrder k).symm ⟨⟨i.val, Nat.le_of_not_gt h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩)

/-- A local test with message bits fixed, represented as one suffix constraint. -/
def inducedConstraint (t : BinaryLocalTest n) (σ : Fin k → Bool) : Constraint (Suffix n k) := by
  classical
  exact ⟨⟨(t.suffixScope k).card, Finset.univ.filter fun a => t.localView σ a ∈ t.allowed⟩,
    fun j => (t.scopeOrder k j).val⟩

theorem inducedConstraint_arity_pos (t : BinaryLocalTest n) (σ : Fin k → Bool)
    (h : (t.suffixScope k).Nonempty) : 0 < (t.inducedConstraint σ).relation.arity :=
  Finset.card_pos.mpr h

/-- For a fixed suffix tuple, there is only one possible local view agreeing with the message
and the tuple. This proves the induced constraint's satisfaction condition. -/
theorem inducedConstraint_satisfies_iff (t : BinaryLocalTest n) (σ : Fin k → Bool)
    (x : Suffix n k → Bool) : (t.inducedConstraint σ).Satisfies x ↔ t.Accepts (assemble σ x) := by
  classical
  have heq : t.localView σ (fun j => x (t.scopeOrder k j).val) =
      fun i : ↥t.scope => assemble σ x i.val := by
    funext i
    unfold localView assemble
    split
    · rfl
    · simp
  change (fun j => x (t.scopeOrder k j).val) ∈ Finset.univ.filter
      (fun a : Fin (t.suffixScope k).card → Bool => t.localView σ a ∈ t.allowed) ↔ _
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), heq]
  rfl

end BinaryLocalTest

open BinaryLocalTest

/-- A bounded-width tester with a uniform choice of one indexed test occurrence. -/
structure BoundedBinaryLTC (n k m q D : ℕ) (κ : ℝ) where
  /-- The binary error-correcting code. -/
  code : BinaryCode n k
  /-- There is a test occurrence to sample. -/
  tests_pos : 0 < m
  /-- The width bound is positive. -/
  queries_pos : 0 < q
  /-- The upper bound on variable degree is positive. -/
  degree_pos : 0 < D
  /-- Positive detection probability. -/
  soundness_pos : 0 < κ
  /-- The sample space of test occurrences. -/
  test : Fin m → BinaryLocalTest n
  /-- Each occurrence queries at most `q` distinct coordinates. -/
  query_count_le : ∀ i, (test i).scope.card ≤ q
  /-- Upper bound on the number of tests which read each coordinate. -/
  degree_bound : ∀ j, (Finset.univ.filter (fun i => j ∈ (test i).scope)).card ≤ D
  /-- Codewords pass every test. -/
  completeness : ∀ σ i, (test i).Accepts (code.encode σ)
  /-- The rejection probability is at least `κ` times the relative distance to the code. -/
  soundness : ∀ w, κ * (TauCeti.hammingDistInf w (Set.range code.encode) : ℝ) / n ≤
    ((Finset.univ.filter (fun i => ¬ (test i).Accepts w)).card : ℝ) / m

/-- Definition 4.13. A uniform tester whose scopes all have exactly the same positive size. -/
structure BinaryLTC (n k m q D : ℕ) (κ : ℝ) extends BoundedBinaryLTC n k m q D κ where
  /-- Each occurrence queries exactly `q` distinct coordinates. -/
  query_count : ∀ i, (test i).scope.card = q

namespace BinaryLTC

variable {n k m q D : ℕ} {κ : ℝ}

/-- Residual CSP for a fixed message, with one constraint per test. -/
def inducedInstance (C : BinaryLTC n k m q D κ) (σ : Fin k → Bool) : Instance (Suffix n k) :=
  indexedMultiset fun i : Fin m => (C.test i).inducedConstraint σ

theorem inducedInstance_card (C : BinaryLTC n k m q D κ) (σ : Fin k → Bool) :
    (C.inducedInstance σ).card = m := by simp [inducedInstance]

theorem violations_inducedInstance (C : BinaryLTC n k m q D κ) (σ : Fin k → Bool)
    (x : Suffix n k → Bool) : (C.inducedInstance σ).violations x =
      (Finset.univ.filter fun i => ¬(C.test i).Accepts (assemble σ x)).card := by
  simp only [inducedInstance, Instance.violations, indexedMultiset, Multiset.filter_map,
    Multiset.card_map, Function.comp_def, BinaryLocalTest.inducedConstraint_satisfies_iff,
    Finset.card, Finset.filter_val]

/-- A codeword with the specified message gives a satisfying suffix assignment. -/
theorem inducedInstance_satisfiable (C : BinaryLTC n k m q D κ) (hC : C.code.Systematic)
    (σ : Fin k → Bool) : (C.inducedInstance σ).Satisfiable := by
  let x := fun i : Suffix n k => C.code.encode σ i.val
  have hx : assemble σ x = C.code.encode σ := by
    funext i
    by_cases hi : i.val < k
    · have hs : Fin.castLE C.code.message_le (⟨i.val, hi⟩ : Fin k) = i := Fin.ext rfl
      simp only [assemble, dite_eq_left hi]
      exact (hs ▸ hC σ ⟨i.val, hi⟩).symm
    · simp [assemble, hi, x]
  refine ⟨x, fun c hc => ?_⟩
  obtain ⟨i, rfl⟩ := (mem_indexedMultiset _ _).mp hc
  rw [inducedConstraint_satisfies_iff, hx]
  exact C.completeness σ i

end BinaryLTC

end

end

end Papers.arxiv_2609_32357
