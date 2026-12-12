/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Averaging
public import Papers.arxiv_2609_32357.LayerSeparation
public import Papers.arxiv_2609_32357.StableUpper
import Mathlib.Tactic

/-!
# The dichotomy for stable solvability

Theorem 3.1 of arXiv:2609.32357v1. For the linear lower bound we use
products of links and squares with a number of links divisible by three.
-/

namespace Papers.arxiv_2609_32357

public section

/-- The constant-sensitivity alternative of Theorem 3.1. -/
@[expose] def StableSolvability (Γ : Language) : Prop :=
  Γ.FiniteDuality ∧
    ∃ A : DeterministicAlgorithm, Solves A.toAlgorithm Γ ∧
      ∃ C : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V),
        I.Over Γ → I.Satisfiable → 2 ≤ Fintype.card V →
          averageSensitivity A.toAlgorithm I ≤ C

/-- The linear-sensitivity alternative of Theorem 3.1, with an unbounded set of sizes
and a constant depending only on the language. -/
@[expose] def UnstableSolvability (Γ : Language) : Prop :=
  ¬ Γ.FiniteDuality ∧
    ∃ C : ℝ, 0 < C ∧ ∃ sizes : Set ℕ, (∀ m, ∃ n ∈ sizes, m ≤ n) ∧
      ∀ A : Algorithm, Solves A Γ → ∀ n ∈ sizes,
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (I : Instance V),
          Fintype.card V = n ∧ I.Over Γ ∧ I.Satisfiable ∧
            C * n ≤ averageSensitivity A I

private theorem stableSolvability_of_finiteDuality {Γ : Language} (hΓ : Γ.WellFormed)
    (hfd : Γ.FiniteDuality) : StableSolvability Γ := by
  obtain ⟨A, hsolves, hbound⟩ :=
    stableSolvability_of_structural ((finiteDuality_iff_structural hΓ).mp hfd)
  exact ⟨hfd, A, hsolves, Γ.maxArity, fun I hI hSat _ => hbound I hI hSat⟩

private theorem unstableSolvability_of_not_finiteDuality {Γ : Language}
    (hΓ : Γ.WellFormed) (hfd : ¬ Γ.FiniteDuality) : UnstableSolvability Γ := by
  classical
  let B : ℕ := Fintype.card (LinkShape Γ) + 1
  have hB : 0 < B := Nat.succ_pos _
  let C : ℝ := 1 / (72 * (B : ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨hfd, C, hC, {m | ∃ k : ℕ, 0 < k ∧ m = 12 * k}, ?_, ?_⟩
  · intro m
    exact ⟨12 * (m + 1), ⟨m + 1, by omega, rfl⟩, by omega⟩
  intro A hA m hm
  obtain ⟨k, hk, rfl⟩ := hm
  let n := 3 * k - 1
  have hn : n + 1 = 3 * k := by dsimp [n]; omega
  obtain ⟨E, hE, hunsat, hsat⟩ :=
    exists_minimal_unsatisfiable (linksInstance_unsatisfiable hΓ hfd n)
  choose r hrE hrCross using
    fun j => exists_crossing_of_unsatisfiable hE hunsat j
  have hr : Function.Injective r := by
    intro i j hij
    apply Fin.ext
    exact crosses_unique (hE _ (hrE i)) (hrCross i) (hij ▸ hrCross j)
  let lIdx (i : Fin k) : Fin (n + 1) := ⟨i.val, by omega⟩
  let rIdx (i : Fin k) : Fin (n + 1) := ⟨2 * k + i.val, by omega⟩
  let left : Fin k ↪ Constraint (LinksVertex n) :=
    ⟨fun i => r (lIdx i), by
      intro i j eq
      have hv : i.val = j.val := congrArg (fun t : Fin (n + 1) => t.val) (hr eq)
      exact Fin.ext hv⟩
  let right : Fin k ↪ Constraint (LinksVertex n) :=
    ⟨fun i => r (rIdx i), by
      intro i j eq
      have hv : 2 * k + i.val = 2 * k + j.val := congrArg Fin.val (hr eq)
      exact Fin.ext (by omega)⟩
  have hdisjoint (i j : Fin k) : left i ≠ right j := by
    intro eq
    have hv : i.val = 2 * k + j.val := congrArg Fin.val (hr eq)
    omega
  have hover (c : Constraint (LinksVertex n)) : Instance.Over (E.val.erase c) Γ := by
    intro d hd
    exact linksInstance_over Γ n d (hE d (Multiset.mem_of_mem_erase hd))
  have hsep (i j : Fin k) :
      (k : ℝ) ≤ wasserstein (A (E.val.erase (left i))) (A (E.val.erase (right j))) := by
    apply le_wasserstein_of_supportedOn _ _ _
      (hA _ (hover _) (hsat _ (hrE (lIdx i))))
      (hA _ (hover _) (hsat _ (hrE (rIdx j))))
    intro x y hx hy
    exact Nat.cast_le.mpr <| hammingDist_ge_of_separating_layers (k := k) x y fun t =>
      exists_layer_disagreement hE hunsat (hrE (lIdx i)) (hrE (rIdx j))
        (hrCross (lIdx i)) (hrCross (rIdx j))
        (by dsimp [lIdx, rIdx]; omega) (by dsimp [lIdx]; omega)
        (by dsimp [rIdx]; omega) hx hy
  obtain ⟨c, hc, hbound⟩ := exists_averageSensitivity_erase_ge_of_crossSeparation A E hk
    left right (fun i => hrE (lIdx i)) (fun j => hrE (rIdx j)) hdisjoint hsep
  have hEcard : E.card ≤ 3 * k * B := by
    have hle : E.val ≤ linksInstance Γ n :=
      (Multiset.le_iff_subset E.nodup).mpr (fun {c} hc => hE c hc)
    have hcard := Multiset.card_le_card hle
    rw [linksInstance_card, hn] at hcard
    exact hcard.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hEpos : 0 < E.card := Finset.card_pos.mpr ⟨c, hc⟩
  refine ⟨LinksVertex n, inferInstance, inferInstance, E.val.erase c, ?_,
    hover c, hsat c hc, ?_⟩
  · rw [LinksVertex.card, hn]
    omega
  · apply le_trans _ hbound
    calc
      C * ((12 * k : ℕ) : ℝ) = (k : ℝ) / (6 * (B : ℝ)) := by
        push_cast
        dsimp [C]
        ring
      _ = (k : ℝ)^2 / (2 * (3 * (k : ℝ) * (B : ℝ))) := by
        have hkR : (k : ℝ) ≠ 0 := by positivity
        have hBR : (B : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      _ ≤ (k : ℝ)^2 / (2 * E.card) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hEcard) (by positivity)

/-- Exactly one of the stable and unstable solvability alternatives holds. -/
theorem stableSolvabilityDichotomy (Γ : Language) (hΓ : Γ.WellFormed) :
    (StableSolvability Γ ∨ UnstableSolvability Γ) ∧
      ¬ (StableSolvability Γ ∧ UnstableSolvability Γ) := by
  refine ⟨?_, fun ⟨hu, hl⟩ => hl.1 hu.1⟩
  by_cases hfd : Γ.FiniteDuality
  · exact Or.inl (stableSolvability_of_finiteDuality hΓ hfd)
  · exact Or.inr (unstableSolvability_of_not_finiteDuality hΓ hfd)

end

end Papers.arxiv_2609_32357
