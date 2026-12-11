/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.TernaryParityExpansion
public import Papers.arxiv_2609_32357.ParityLower
import Papers.arxiv_2609_32357.LawTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative ternary conversion of parity testers

Bounded-degree homogeneous parity rows give bounded-degree ternary parity tests. Rate,
distance, and soundness survive the conversion with constants depending only on the old
locality, degree, and soundness.
-/

namespace Papers.arxiv_2609_32357

public section

namespace ParityCheckSystem

variable {n k m : ℕ}

/-- Upper bound on the expanded-to-original block-length ratio. -/
@[expose] def lengthScale (q D : ℕ) : ℕ := 1 + (q + 4) * D

/-- A positive detection constant for the converted tester. -/
@[expose] noncomputable def ternarySoundness (q D : ℕ) (κ : ℝ) : ℝ :=
  κ / ((q + 5) * ((lengthScale q D : ℝ) + κ * (q + 4) * D))

/-- The block length grows by a factor depending only on the number of checks per coordinate
and the size of an auxiliary block. -/
theorem blockLength_le (C : ParityCheckSystem n k m) (q D : ℕ)
    (hQ : ∀ i, (C.check i).card ≤ q) (hD : ∀ v, (C.incidentRows v).card ≤ D) :
    n + Fintype.card C.Auxiliary ≤ lengthScale q D * n := by
  calc
    _ ≤ n + (q + 4) * m := Nat.add_le_add_left (C.auxiliary_card_le q hQ) _
    _ ≤ n + (q + 4) * (D * n) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (C.rows_card_le D hD)) _
    _ = _ := by unfold lengthScale; ring

/-- The original word is the restriction of each expanded word to the first coordinates. -/
theorem distance_le_expanded (C : ParityCheckSystem n k m) (σ τ : Fin k → Bool) :
    hammingDist (C.code.encode σ) (C.code.encode τ) ≤
      hammingDist (C.systematicTernaryTests.encode σ) (C.systematicTernaryTests.encode τ) := by
  calc
    _ ≤ hammingDist (C.expandWord (C.code.encode σ)) (C.expandWord (C.code.encode τ)) := by
      simpa only [Function.comp_def, Function.Embedding.coeFn_mk, expandWord_inl] using
        hammingDist_restrict_le (⟨Sum.inl, Sum.inl_injective⟩ : Fin n ↪ C.Variable)
          (C.expandWord (C.code.encode σ)) (C.expandWord (C.code.encode τ))
    _ = _ := by
      rw [← C.encode_indexVariables σ, ← C.encode_indexVariables τ, C.hammingDist_indexVariables]

private theorem distanceInf_le (C : ParityCheckSystem n k m) (q D : ℕ)
    (hQ : ∀ i, (C.check i).card ≤ q) (hD : ∀ v, (C.incidentRows v).card ≤ D)
    (w : Fin (n + Fintype.card C.Auxiliary) → Bool) :
    TauCeti.hammingDistInf w (Set.range C.systematicTernaryTests.encode) ≤
      (q + 4) * (C.systematicTernaryTests.failedTests w).card +
        lengthScale q D *
          TauCeti.hammingDistInf ((w ∘ C.indexVariables) ∘ Sum.inl) (Set.range C.code.encode) := by
  let x := w ∘ C.indexVariables
  let y := x ∘ Sum.inl
  obtain ⟨σ, hσ⟩ := C.code.exists_nearest y
  calc
    _ ≤ hammingDist w (C.systematicTernaryTests.encode σ) :=
      TauCeti.hammingDistInf_le (Set.mem_range_self σ)
    _ = hammingDist x (C.expandWord (C.code.encode σ)) := by
      rw [← C.encode_indexVariables σ]
      exact (C.hammingDist_indexVariables _ _).symm
    _ ≤ hammingDist x (C.expandWord y) + hammingDist (C.expandWord y)
        (C.expandWord (C.code.encode σ)) := hammingDist_triangle _ _ _
    _ ≤ (q + 4) * (C.failedQueries x).card + lengthScale q D *
        hammingDist y (C.code.encode σ) :=
      Nat.add_le_add (C.hammingDist_expandWord_le_failedQueries q hQ x)
        (C.hammingDist_expandWord_le q D hQ hD _ _)
    _ = _ := by rw [C.failedTests_eq_failedQueries w, hσ]

/-- Detection in the original rows implies detection in the expanded ternary tests. -/
theorem systematicTernaryTests_soundness (C : ParityCheckSystem n k m) (q D : ℕ)
    (hQ : ∀ i, (C.check i).card ≤ q) (hD : ∀ v, (C.incidentRows v).card ≤ D)
    {κ : ℝ} (hκ : 0 < κ)
    (hs : ∀ x, κ * m * (TauCeti.hammingDistInf x (Set.range C.code.encode) : ℝ) ≤
      (n : ℝ) * (C.rejectedRows x).card) :
    C.systematicTernaryTests.HasTestSoundness (ternarySoundness q D κ) := by
  intro w
  let x := w ∘ C.indexVariables
  let y := x ∘ Sum.inl
  let b : ℝ := q + 4
  let a : ℝ := q + 5
  let L : ℝ := lengthScale q D
  let S : ℝ := L + κ * b * D
  let f : ℝ := (C.systematicTernaryTests.failedTests w).card
  let d : ℝ := TauCeti.hammingDistInf w (Set.range C.systematicTernaryTests.encode)
  let g : ℝ := TauCeti.hammingDistInf y (Set.range C.code.encode)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : 0 < L := by dsimp [L, lengthScale]; positivity
  have hS : 0 < S := add_pos_of_pos_of_nonneg hL
    (mul_nonneg (mul_nonneg hκ.le hb) (Nat.cast_nonneg _))
  have hf : 0 ≤ f := Nat.cast_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hmDn : (m : ℝ) ≤ (D : ℝ) * n := by exact_mod_cast C.rows_card_le D hD
  have hm' : (Fintype.card C.Query : ℝ) ≤ a * m := by
    dsimp [a]
    exact_mod_cast C.query_card_le q hQ
  have hfail : ((C.rejectedRows y).card : ℝ) ≤ f := by
    have h := C.rejectedRows_card_le x
    rw [← C.failedTests_eq_failedQueries w] at h
    dsimp [y, f]
    exact_mod_cast h
  have hg : κ * m * g ≤ (n : ℝ) * f :=
    (hs y).trans (mul_le_mul_of_nonneg_left hfail (Nat.cast_nonneg _))
  have hd' : d ≤ b * f + L * g := by
    dsimp [d, b, L, f, g]
    exact_mod_cast C.distanceInf_le q D hQ hD w
  have hcombined : κ * m * d ≤ (n : ℝ) * S * f := by
    dsimp only [S]
    have h₁ := mul_le_mul_of_nonneg_left hd' (mul_nonneg hκ.le (Nat.cast_nonneg m))
    have h₂ := mul_le_mul_of_nonneg_right hg hL.le
    have h₃ := mul_le_mul_of_nonneg_right hmDn (mul_nonneg (mul_nonneg hκ.le hb) hf)
    linarith only [h₁, h₂, h₃]
  change (κ / (a * S)) * (Fintype.card C.Query : ℝ) * d ≤
    ((n + Fintype.card C.Auxiliary : ℕ) : ℝ) * f
  calc
    _ ≤ (κ / (a * S)) * (a * m) * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm'
        (div_nonneg hκ.le (mul_pos ha hS).le)) hd
    _ = (κ * m * d) / S := by field_simp [ha.ne', hS.ne']
    _ ≤ ((n : ℝ) * S * f) / S := div_le_div_of_nonneg_right hcombined hS.le
    _ = (n : ℝ) * f := by field_simp [hS.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast (Nat.le_add_right n (Fintype.card C.Auxiliary))) hf

/-- One bounded-degree systematic parity tester gives one systematic ternary tester with
the explicit parameter losses stated here. -/
theorem systematicParityFamilyAt_of_parityChecks (C : ParityCheckSystem n k m)
    (q D : ℕ) (hD₁ : 1 ≤ D) (hm : 0 < m)
    (hQ : ∀ i, (C.check i).card ≤ q) (hD : ∀ v, (C.incidentRows v).card ≤ D)
    {r δ κ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hκ : 0 < κ)
    (hR : r * (n : ℝ) ≤ k)
    (hDist : ∀ σ τ, σ ≠ τ → δ * n ≤ (hammingDist (C.code.encode σ) (C.code.encode τ) : ℝ))
    (hs : ∀ x, κ * m * (TauCeti.hammingDistInf x (Set.range C.code.encode) : ℝ) ≤
      (n : ℝ) * (C.rejectedRows x).card) :
    SystematicParityFamilyAt C.systematicTernaryTests
      (r / lengthScale q D) (δ / lengthScale q D) (ternarySoundness q D κ) ((q + 5) * D) := by
  have hL : (0 : ℝ) < lengthScale q D := by unfold lengthScale; positivity
  have hN : ((n + Fintype.card C.Auxiliary : ℕ) : ℝ) ≤ (lengthScale q D : ℝ) * n := by
    exact_mod_cast C.blockLength_le q D hQ hD
  have hscale (s : ℝ) (hs : 0 ≤ s) : s / lengthScale q D *
      ((n + Fintype.card C.Auxiliary : ℕ) : ℝ) ≤ s * n := by
    calc
      _ ≤ s / lengthScale q D * ((lengthScale q D : ℝ) * n) :=
        mul_le_mul_of_nonneg_left hN (div_nonneg hs hL.le)
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hL.ne']
  refine ⟨C.code.message_pos, (hscale r hr.le).trans hR, ?_,
    C.systematicTernaryTests_soundness q D hQ hD hκ hs, ?_, ?_⟩
  · intro σ τ hστ
    exact ((hscale δ hδ.le).trans (hDist σ τ hστ)).trans
      (by exact_mod_cast C.distance_le_expanded σ τ)
  · intro v
    rw [C.testsAt_eq_queriesAt]
    exact C.query_degree_le q D hQ hD hD₁ _
  · exact Fintype.card_pos_iff.mpr ⟨⟨⟨0, hm⟩, Sum.inr (Sum.inl ())⟩⟩

end ParityCheckSystem

open ParityCheckSystem

/-- A family of asymptotically good systematic codes with bounded-degree homogeneous parity
checks of bounded locality and a fixed detection constant. -/
@[expose] def HasBoundedParityCheckLTCFamily : Prop :=
  ∃ (r δ κ : ℝ) (q D : ℕ), 0 < r ∧ 0 < δ ∧ 0 < κ ∧ 1 ≤ D ∧
    ∀ N : ℕ, ∃ (n k m : ℕ) (C : ParityCheckSystem n k m), N ≤ n ∧ 0 < m ∧
      r * (n : ℝ) ≤ k ∧
      (∀ σ τ, σ ≠ τ → δ * n ≤ (hammingDist (C.code.encode σ) (C.code.encode τ) : ℝ)) ∧
      (∀ i, (C.check i).card ≤ q) ∧ (∀ v, (C.incidentRows v).card ≤ D) ∧
      ∀ x, κ * m * (TauCeti.hammingDistInf x (Set.range C.code.encode) : ℝ) ≤
        (n : ℝ) * (C.rejectedRows x).card

/-- The ternary conversion preserves an unbounded set of block lengths and uniform positive
parameters. -/
theorem hasSystematicParityLTCFamily_of_parityChecks (h : HasBoundedParityCheckLTCFamily) :
    HasSystematicParityLTCFamily := by
  obtain ⟨r, δ, κ, q, D, hr, hδ, hκ, hD, hF⟩ := h
  have hL : (0 : ℝ) < lengthScale q D := by unfold lengthScale; positivity
  refine ⟨r / lengthScale q D, δ / lengthScale q D, ternarySoundness q D κ, (q + 5) * D,
    div_pos hr hL, div_pos hδ hL, ?_, by nlinarith, ?_⟩
  · unfold ternarySoundness
    positivity
  · intro N
    obtain ⟨n, k, m, C, hN, hm, hR, hDist, hQ, hDeg, hs⟩ := hF N
    exact ⟨n + Fintype.card C.Auxiliary, k, Fintype.card C.Query, C.systematicTernaryTests,
      hN.trans (Nat.le_add_right _ _),
      C.systematicParityFamilyAt_of_parityChecks q D hD hm hQ hDeg hr hδ hκ hR hDist hs⟩

end

end Papers.arxiv_2609_32357
