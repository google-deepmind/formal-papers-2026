module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.RowWitness
import Mathlib.Tactic.Positivity

/-!
# Comparing the independent child trials in a forcing row

Explore the variables in each clause before proceeding to the next clause.
The unused labels of the current row remain reserved. Each exploration
adds its revealed labels to the past before the following trial.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread

variable {n k m j r : ℕ} {z : Assignment n} {v : Fin n} {S : Multiset (RandomClause n k)}

open ForwardForcing

variable {T : Trial} {u w δ : ℝ} {b : ℕ} {hkn : k ≤ n} {B W : Finset (Fin n)}

/-- All alternatives of a clause may be explored in sequence while
retaining the first successful choice. -/
theorem sim_choices (ht : Moments T u w) (hd : 0 ≤ δ)
    (V : Finset (Fin n)) (hf : Disjoint V (B ∪ W))
    (h : ∀ B' W' : Finset (Fin n), B'.card + W'.card ≤ B.card + W.card + V.card * (b + 1) →
      ∀ v, v ∉ B' ∪ W' → Simulates hkn m z B' W' T (rootW r z v) b δ) :
    Simulates hkn m z B W (choices T V.card) (choiceW r z V)
      (V.card * b) ((V.card : ℝ) * δ) := by
  induction V using Finset.induction_on generalizing B W with
  | empty =>
    rw [card_empty, choices]
    exact sim_trivial none (fun _ _ he ↦ nomatch he) (by positivity)
  | @insert v V hv ih =>
    rw [card_insert_of_notMem hv] at h ⊢
    rw [choices]
    obtain ⟨hv', hf'⟩ := disjoint_insert_left.mp hf
    have h₁ : Simulates hkn m z B (W ∪ V) T (rootW r z v) b δ := by
      apply h
      · rw [Nat.succ_mul]
        have := card_union_le W V
        rw [Nat.mul_succ]
        omega
      · rwa [← union_assoc, mem_union, not_or, and_iff_left hv]
    refine sim_pair ht (ht.choices V.card)
      (mul_nonneg (Nat.cast_nonneg V.card) hd) Option.or h₁
      (R₂ := choiceW r z V) (b₂ := V.card * b) ?_ ?_ ?_
      (fun _ _ _ _ _ _ ↦ choiceW_insert)
    · intro U hu hU
      apply ih
      · rw [union_assoc, union_comm U W, ← union_assoc, disjoint_union_right]
        exact ⟨hf', (disjoint_union_right.mp (disjoint_union_right.mp hU).2).2.symm⟩
      · intro B' W' hw
        apply h B' W'
        rw [Nat.succ_mul]
        have := card_union_le B U
        omega
    · rw [Nat.succ_mul, add_comm]
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Simulate all forcing clauses for the current vertex. The larger past
in the induction hypothesis includes the labels of the previous
explorations. The reserved labels include the entire remaining row. -/
theorem sim_children (ht : Moments T u w) (hd : 0 ≤ δ)
    (V : Fin j → Finset (Fin n)) (hw : ∀ i, (V i).card = k - 1)
    (hp : Pairwise (fun i l ↦ Disjoint (V i) (V l)))
    (hf : ∀ i, Disjoint (V i) (B ∪ W))
    (h : ∀ B' W' : Finset (Fin n),
      B'.card + W'.card ≤ B.card + W.card + j * (k - 1) * (b + 1) →
      ∀ v, v ∉ B' ∪ W' → Simulates hkn m z B' W' T (rootW r z v) b δ) :
    Simulates hkn m z B W (required (choices T (k - 1)) j) (allW r z V)
      (j * (k - 1) * b) (((j * (k - 1) : ℕ) : ℝ) * δ) := by
  induction j generalizing B W with
  | zero =>
    rw [required]
    exact sim_trivial (some 0) (allW_empty _ _ _) (by positivity)
  | succ j ih =>
    let D := fun i : Fin j ↦ V i.succ
    let L := univ.biUnion D
    have hl : L.card ≤ j * (k - 1) := by
      simpa only [card_fin] using
        card_biUnion_le_card_mul univ D (k - 1) (fun i _ ↦ (hw _).le)
    have hf' : Disjoint (V 0) (B ∪ (W ∪ L)) := by
      rw [← union_assoc, disjoint_union_right]
      refine ⟨hf _, disjoint_left.mpr ?_⟩
      intro x hx hx'
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx'
      exact disjoint_left.mp (hp (Fin.succ_ne_zero i).symm) hx hi
    have h₁ : Simulates hkn m z B (W ∪ L) (choices T (k - 1)) (choiceW r z (V 0))
        ((k - 1) * b) (((k - 1 : ℕ) : ℝ) * δ) := by
      rw [← hw 0]
      apply sim_choices ht hd _ hf'
      intro B' W' h'
      apply h B' W'
      rw [hw 0] at h'
      rw [Nat.succ_mul, Nat.add_mul, Nat.mul_succ (j * (k - 1))]
      have := card_union_le W L
      omega
    rw [required]
    have ht' := ht.choices (k - 1)
    refine sim_pair ht' (ht'.required j)
      (mul_nonneg (Nat.cast_nonneg (j * (k - 1))) hd) (Option.map₂ (· + ·)) h₁
      (R₂ := allW r z D) (b₂ := j * (k - 1) * b) ?_ ?_ ?_
      (fun _ _ _ _ _ ↦ allW_cons V)
    · intro U hu hU
      apply ih D (fun i ↦ hw i.succ) (fun i l hi ↦ hp (Fin.succ_injective _ |>.ne hi))
      · intro i
        rw [union_assoc, union_comm U W, ← union_assoc, disjoint_union_right]
        have hs : D i ⊆ L := fun _ hx ↦ mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
        exact ⟨hf _, (disjoint_union_right.mp (disjoint_union_right.mp hU).2).2.symm.mono_left hs⟩
      · intro B' W' h'
        apply h B' W'
        rw [Nat.succ_mul, Nat.add_mul, Nat.mul_succ (k - 1)]
        have := card_union_le B U
        omega
    · rw [Nat.succ_mul, Nat.add_mul, add_comm]
    · rw [Nat.succ_mul, Nat.cast_add, add_mul, add_comm]

end

end Papers.arxiv_2611_05981.LocalRepair
