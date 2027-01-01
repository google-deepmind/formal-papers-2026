/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.PPTransfer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Lower-bound transfer through bounded pp definitions

This is Lemma 4.10 of arXiv:2609.32357v1. The hard source instance is picked after
fixing the transformed algorithm. The hard target instance is then a sampler outcome.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open scoped BigOperators
open ReplacementSystem

/-- A sparse lower bound holding for all algorithms and each size in a fixed unbounded set. -/
@[expose] def SparseApproximationLowerBound (Λ : Language) (ε c : ℝ)
    (D : ℕ) (N : Set ℕ) : Prop :=
  (∀ n ∈ N, 1 ≤ n) ∧ (∀ m : ℕ, ∃ n ∈ N, m ≤ n) ∧
    ∀ B : Algorithm, Approximates B Λ ε → ∀ n ∈ N,
      ∃ (V : Type) (fV : Fintype V) (eV : DecidableEq V) (I : Instance V),
        @Fintype.card V fV = n ∧ I.card ≤ D * n ∧ I.Over Λ ∧ I.Satisfiable ∧
          c * n ≤ @averageSensitivity B V fV eV I

/-- Lemma 4.10. A target algorithm at approximation error `ε₀ / (2a)` inherits the stated
linear lower bound at the expanded source sizes. -/
theorem pp_transfer_approximation_lower_bound {Λ Γ : Language} {a b D : ℕ}
    (ha : 1 ≤ a) (_hD : 1 ≤ D) {ε₀ c₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) (hc₀ : 0 < c₀)
    {N : Set ℕ} (hPP : ∀ R ∈ Λ, Γ.BoundedEqualityFreePPDefines R a b)
    (hLower : SparseApproximationLowerBound Λ ε₀ c₀ D N) :
    let η := ε₀ / (2 * (a : ℝ))
    ∀ A : Algorithm, Approximates A Γ η → ∀ n ∈ N,
      ∃ (V' : Type) (fV' : Fintype V') (eV' : DecidableEq V') (I' : Instance V'),
        @Fintype.card V' fV' = (1 + b * D) * n ∧ I'.card ≤ a * D * n ∧
          I'.Over Γ ∧ I'.Satisfiable ∧
          c₀ * η ^ (a - 1) / a * n ≤ @averageSensitivity A V' fV' eV' I' := by
  classical
  let η := ε₀ / (2 * (a : ℝ))
  let p := 1 - η
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hη : 0 < η := div_pos hε₀ (by positivity)
  have hη' : η < 1 := (div_lt_iff₀ (by positivity : 0 < 2 * (a : ℝ))).mpr (by linarith)
  have hp : 0 ≤ p := sub_nonneg.mpr hη'.le
  have hp' : p < 1 := sub_lt_self _ hη
  have hηp : 1 - p = η := by dsimp [p]; ring
  dsimp only
  intro A hA n hn
  obtain ⟨g⟩ := nonempty_replacementSystem hPP
  let B : Algorithm := g.transferAlgorithm D A p hp hp'.le
  have hAη : Approximates A Γ (1 - p) := by rwa [hηp]
  have hB : Approximates B Λ ε₀ := by
    have h : Approximates B Λ (2 * (a : ℝ) * (1 - p)) :=
      g.transferAlgorithm_approximates D A p hp hp'.le hAη
    have hε : 2 * (a : ℝ) * (1 - p) = ε₀ := by
      rw [hηp]
      exact mul_div_cancel₀ _ (by positivity)
    rwa [hε] at h
  obtain ⟨V, fV, eV, I, hV, hDense, hI, hSat, hHard⟩ := hLower.2.2 B hB n hn
  let : Fintype V := fV
  let : DecidableEq V := eV
  change Fintype.card V = n at hV
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (hLower.1 n hn)
  have hI₀ : I ≠ 0 := by
    intro he
    have h := hHard
    rw [he, averageSensitivity_empty] at h
    exact (mul_pos hc₀ hn₀).not_ge h
  obtain ⟨c, hc⟩ := exists_indexedMultiset I
  have hSparse : I.card ≤ D * Fintype.card V := by rwa [hV]
  let K := D * Fintype.card V
  let slot := Fin.castLEEmb hSparse
  let E (π : Equiv.Perm (Fin K)) := g.expansion c (slot.trans π.toEmbedding)
  let J := Fin K × Constraint (Augmented V K b)
  let U : Finset (Equiv.Perm (Fin K) × Multiset J) :=
    Finset.univ.biUnion fun π => (E π).powerset.toFinset.image fun S => (π, S)
  have hU (π : Equiv.Perm (Fin K)) (S : Multiset J) : (π, S) ∈ U ↔ S ≤ E π := by
    simp [U, Finset.mem_biUnion, Finset.mem_image]
  have hne : U.Nonempty := ⟨(Equiv.refl _, 0), (hU _ _).mpr (Multiset.zero_le _)⟩
  let val (x : Equiv.Perm (Fin K) × Multiset J) := averageSensitivity A (x.2.map Prod.snd)
  obtain ⟨⟨π, S⟩, hmem, hmax⟩ := Finset.exists_max_image U val hne
  have hS := (hU π S).mp hmem
  have hAvg : g.sampledAverageSensitivity A p c slot ≤ val (π, S) := by
    unfold sampledAverageSensitivity
    rw [← uniformExpectation_const (ι := Equiv.Perm (Fin K)) (val (π, S))]
    apply uniformExpectation_mono
    intro σ
    rw [← retentionExpectation_const (E σ) (val (π, S)) p]
    exact retentionExpectation_mono hp hp'.le (fun T hT => hmax (σ, T) ((hU σ T).mpr hT))
  have hSA := g.transferAlgorithm_averageSensitivity_le D A p hp hp' I hI₀ hSparse c hc slot
  have hfactor : 0 ≤ (a : ℝ) * ((1 - p)⁻¹) ^ (a - 1) := by positivity
  have h := hHard.trans (hSA.trans (mul_le_mul_of_nonneg_left hAvg hfactor))
  rw [hηp] at h
  have hcTarget : c₀ * η ^ (a - 1) / a * n ≤ val (π, S) := by
    apply (mul_le_mul_iff_right₀ (mul_pos ha' (pow_pos (inv_pos.mpr hη) _))).mp
    convert h using 1
    rw [inv_pow]
    field_simp
  let I' := S.map Prod.snd
  have hcOver (i : Fin I.card) : (c i).relation ∈ Λ :=
    hI _ (hc ▸ (mem_indexedMultiset c (c i)).mpr ⟨i, rfl⟩)
  have hmap := Multiset.map_le_map (f := Prod.snd) hS
  refine ⟨Augmented V K b, inferInstance, inferInstance, I', ?_, ?_,
    Instance.over_of_le hmap (g.expansion_over c _),
    Instance.satisfiable_of_le hmap (g.expansion_satisfiable c _ hcOver (hc.symm ▸ hSat)),
    hcTarget⟩
  · simp only [Augmented, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, K, hV]
    ring
  · rw [show I'.card = S.card by simp [I']]
    calc
      _ ≤ (E π).card := Multiset.card_le_card hS
      _ ≤ a * Fintype.card (Fin I.card) := g.expansion_card_le c _
      _ ≤ a * D * n := by simpa only [Fintype.card_fin, Nat.mul_assoc] using
        Nat.mul_le_mul_left a hDense

end

end

end Papers.arxiv_2609_32357
