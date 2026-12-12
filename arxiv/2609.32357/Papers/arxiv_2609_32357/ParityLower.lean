/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.ParityDecoding
public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditional parity lower bound

Proposition 4.11 of arXiv:2609.32357v1 follows from the systematic locally testable
code family used in its proof. The existence result cited as Lemma 4.14 is an explicit
hypothesis here. The valid block lengths can be restricted to a tail, as in the paper.
-/

namespace Papers.arxiv_2609_32357

public section

open scoped BigOperators

namespace SystematicParityTests

open BooleanFunction

variable {n k m : ℕ}

/-- The binary linear code cut out by the homogeneous ternary checks. -/
def checkCode (C : SystematicParityTests n k m) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {w | ∀ t, w (C.test t 0) + w (C.test t 1) + w (C.test t 2) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy t
    change (x (C.test t 0) + y (C.test t 0)) + (x (C.test t 1) + y (C.test t 1)) +
      (x (C.test t 2) + y (C.test t 2)) = 0
    calc
      _ = (x (C.test t 0) + x (C.test t 1) + x (C.test t 2)) +
          (y (C.test t 0) + y (C.test t 1) + y (C.test t 2)) := by ring
      _ = 0 := by rw [hx t, hy t, add_zero]
  smul_mem' := by
    intro a w hw t
    change a * w (C.test t 0) + a * w (C.test t 1) + a * w (C.test t 2) = 0
    rw [← mul_add, ← mul_add, hw t, mul_zero]

/-- Positive testing soundness makes the encoder image exactly the linear code
defined by the checks. -/
theorem mem_checkCode_iff {C : SystematicParityTests n k m} {κ : ℝ} (hκ : 0 < κ)
    (hm : 0 < m) (hsound : C.HasTestSoundness κ) (w : Fin n → Bool) :
    boolFunEquivZMod2 (Fin n) w ∈ C.checkCode ↔ w ∈ Set.range C.encode := by
  have hcheck (t : Fin m) :
      (boolFunEquivZMod2 (Fin n) w (C.test t 0) + boolFunEquivZMod2 (Fin n) w (C.test t 1) +
        boolFunEquivZMod2 (Fin n) w (C.test t 2) = 0) ↔
        (w (C.test t 0) ^^ w (C.test t 1) ^^ w (C.test t 2)) = false := by
    simp only [boolFunEquivZMod2_apply, ← boolEquivZMod2_xor]
    change boolEquivZMod2 _ = boolEquivZMod2 false ↔ _
    exact boolEquivZMod2.injective.eq_iff
  constructor
  · intro hw
    change ∀ t, _ at hw
    have hfailed : C.failedTests w = ∅ := by
      ext t
      simp [mem_failedTests, (hcheck t).mp (hw t)]
    have hs := hsound w
    rw [hfailed, Finset.card_empty, Nat.cast_zero, mul_zero, ← C.nearestMessage_spec] at hs
    have hmul : 0 < κ * (m : ℝ) := mul_pos hκ (Nat.cast_pos.mpr hm)
    have hd : hammingDist w (C.encode (C.nearestMessage w)) = 0 := by
      exact Nat.cast_nonpos.mp ((mul_le_mul_iff_right₀ hmul).mp (by simpa using hs))
    exact ⟨C.nearestMessage w, (hammingDist_eq_zero.mp hd).symm⟩
  · rintro ⟨σ, rfl⟩
    intro t
    exact (hcheck t).mpr (C.test_passes σ t)

end SystematicParityTests

/-- The parameters needed from the systematic parity-code family in Lemma 4.14. -/
structure SystematicParityFamilyAt {n k m : ℕ} (C : SystematicParityTests n k m)
    (r δ κ : ℝ) (D : ℕ) : Prop where
  /-- The code has positive message length. -/
  message_pos : 0 < k
  /-- The message length is at least `r` times the block length. -/
  rate : r * n ≤ k
  /-- Any two distinct codewords have relative distance at least `δ`. -/
  distance : ∀ σ τ, σ ≠ τ → δ * n ≤ (hammingDist (C.encode σ) (C.encode τ) : ℝ)
  /-- The tests detect distance to the code. -/
  soundness : C.HasTestSoundness κ
  /-- Every coordinate participates in at most `D` test occurrences. -/
  degree : ∀ i, (C.testsAt i).card ≤ D
  /-- The tester samples uniformly from a nonempty set of occurrences. -/
  tests_pos : 0 < m

private theorem SystematicParityFamilyAt.tests_le {n k m : ℕ} {r δ κ : ℝ} {D : ℕ}
    {C : SystematicParityTests n k m} (hC : SystematicParityFamilyAt C r δ κ D) :
    m ≤ D * n := by
  classical
  have h : (Finset.univ : Finset (Fin m)) ⊆ (Finset.univ : Finset (Fin n)).biUnion C.testsAt := by
    intro t _
    exact Finset.mem_biUnion.mpr
      ⟨C.test t 0, Finset.mem_univ _, (C.mem_testsAt _ t).mpr ⟨0, rfl⟩⟩
  calc
    m = (Finset.univ : Finset (Fin m)).card := by simp
    _ ≤ ((Finset.univ : Finset (Fin n)).biUnion C.testsAt).card := Finset.card_le_card h
    _ ≤ ∑ i : Fin n, (C.testsAt i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => hC.degree i
    _ = D * n := by simp [Nat.mul_comm]

private theorem SystematicParityFamilyAt.block_le {n k m : ℕ} {r δ κ : ℝ} {D : ℕ}
    {C : SystematicParityTests n k m} (hC : SystematicParityFamilyAt C r δ κ D)
    (hκ : 0 < κ) (hdistance : 1 < δ * (n : ℝ)) : n ≤ 3 * m := by
  classical
  have hused (i : Fin n) : (C.testsAt i).Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    let σ : Fin k → Bool := fun _ => false
    let w := C.encode σ
    let u := Function.update w i (!w i)
    have hfail : (C.failedTests u).card = 0 := C.card_failedTests_flip_of_untested σ i hempty
    have hs := hC.soundness u
    rw [hfail, Nat.cast_zero, mul_zero, ← C.nearestMessage_spec] at hs
    let τ := C.nearestMessage u
    have hκm : 0 < κ * (m : ℝ) := mul_pos hκ (Nat.cast_pos.mpr hC.tests_pos)
    have hzero : hammingDist u (C.encode τ) = 0 := by
      exact Nat.cast_nonpos.mp ((mul_le_mul_iff_right₀ hκm).mp (by simpa using hs))
    have hword := hammingDist_eq_zero.mp hzero
    have hστ : σ ≠ τ := by
      intro heq
      have hbit : u i = w i := by simpa [w, heq] using congrFun hword i
      have hne : (!w i) ≠ w i := by cases w i <;> decide
      exact hne (by simpa only [u, Function.update_self] using hbit)
    have hclose : hammingDist w u ≤ 1 := by
      unfold hammingDist
      have hsub : Finset.univ.filter (fun j => w j ≠ u j) ⊆ {i} := by
        intro j hj
        rw [Finset.mem_singleton]
        by_contra hjne
        simp [u, Function.update_of_ne hjne] at hj
      simpa using Finset.card_le_card hsub
    have hreal : (hammingDist w u : ℝ) ≤ 1 := by exact_mod_cast hclose
    apply (not_le_of_gt hdistance)
    exact (hC.distance σ τ hστ).trans (hword ▸ hreal)
  have hidx (i : Fin n) : ∃ p : Fin m × Fin 3, C.test p.1 p.2 = i := by
    obtain ⟨t, ht⟩ := hused i
    obtain ⟨j, hj⟩ := (C.mem_testsAt i t).mp ht
    exact ⟨(t, j), hj⟩
  let f := fun i => (hidx i).choose
  have hf (i : Fin n) : C.test (f i).1 (f i).2 = i := (hidx i).choose_spec
  have hfinj : Function.Injective f := by
    intro i j hij
    rw [← hf i, hij, hf j]
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective f hfinj

/-- The existence of a bounded-degree systematic parity LTC family of unbounded block size. -/
@[expose] def HasSystematicParityLTCFamily : Prop :=
  ∃ (r δ κ : ℝ) (D : ℕ), 0 < r ∧ 0 < δ ∧ 0 < κ ∧ 1 ≤ D ∧
    ∀ N : ℕ, ∃ (n k m : ℕ) (C : SystematicParityTests n k m),
      N ≤ n ∧ SystematicParityFamilyAt C r δ κ D

private theorem parity_lower_at {n k m : ℕ} {r δ κ θ ε : ℝ} {D : ℕ}
    {C : SystematicParityTests n k m} (hC : SystematicParityFamilyAt C r δ κ D)
    (hr : 0 < r) (hδ : 0 < δ) (hκ : 0 < κ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hθr : θ ≤ r / 16) (hθδ : θ ≤ δ / 16) (hεθ : 5 * (D : ℝ) * ε ≤ θ * κ)
    (hnδ : 8 ≤ δ * n) (A : Algorithm) (hA : Approximates A parityLanguage ε) :
    ∃ σ, r * δ / (4 * (2 * (D : ℝ) + 1) * (D + 2)) * (2 * (n : ℝ) + m) ≤
      averageSensitivity A (C.parityInstance σ) := by
  have hn : 0 < n := hC.message_pos.trans_le C.message_le
  have hm : 0 < m := hC.tests_pos
  have hblocks : n ≤ 3 * m := hC.block_le hκ (by linarith only [hnδ])
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ.le hn'.le
  have hE (σ : Fin k → Bool) :=
    C.expected_decodingError_le_of_approximation A σ κ ε hκ hε hm D hD hC.degree
      (C.message_le.trans hblocks) hC.soundness hA
  have hE' : 5 * (D : ℝ) * ε * n / κ ≤ θ * n := by
    apply (div_le_iff₀ hκ).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hεθ hn'.le
  obtain ⟨σ, hs⟩ := C.exists_sensitivity_of_decodingError_le A hC.message_pos
    (δ * n) (θ * n) hd hC.distance (fun σ => (hE σ).trans hE')
  let S := averageSensitivity A (C.parityInstance σ)
  let a : ℝ := 2 * (D : ℝ) + 1
  let b : ℝ := (D : ℝ) + 2
  have hS : 0 ≤ S := averageSensitivity_nonneg A (C.parityInstance σ)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hm' : (m : ℝ) ≤ (D : ℝ) * n := by exact_mod_cast hC.tests_le
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast C.message_le
  have hEδ : 2 * (θ * (n : ℝ)) ≤ δ * n / 8 := by
    linarith only [mul_le_mul_of_nonneg_right hθδ hn'.le]
  have hEr : 2 * (θ * (n : ℝ)) ≤ k / 8 := by
    linarith only [mul_le_mul_of_nonneg_right hθr hn'.le, hC.rate]
  have hgap : δ * (n : ℝ) / 2 ≤ δ * n - 1 - 2 * (θ * n) - δ * n / 8 := by
    linarith only [hnδ, hEδ]
  have hbit := mul_le_mul_of_nonneg_left hEr hd
  have hsep := mul_le_mul_of_nonneg_left hgap hk
  have hmain : (k : ℝ) * (δ * n / 2) ≤ 2 * (2 * (m : ℝ) + k) * S := by
    linarith only [hs, hbit, hsep]
  have hcard : (2 : ℝ) * m + k ≤ a * n := by dsimp [a]; linarith only [hm', hkn']
  have hscaled : (r * δ / 2) * n ≤ 2 * a * S := by
    apply (mul_le_mul_iff_left₀ hn').mp
    have hleft := mul_le_mul_of_nonneg_right hC.rate (show 0 ≤ δ * n / 2 by positivity)
    have hright := mul_le_mul_of_nonneg_right hcard hS
    linarith only [hmain, hleft, hright]
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let c := r * δ / (4 * a * b)
  have hc : 0 ≤ c := by positivity
  have hvars : (2 : ℝ) * n + m ≤ b * n := by dsimp [b]; linarith only [hm']
  refine ⟨σ, ?_⟩
  change c * (2 * n + m) ≤ S
  calc
    _ ≤ c * (b * n) := mul_le_mul_of_nonneg_left hvars hc
    _ = r * δ * n / (4 * a) := by
      dsimp [c]
      field_simp [ha.ne', hb.ne']
    _ ≤ S := by
      apply (div_le_iff₀ (show 0 < 4 * a by positivity)).mpr
      linarith only [hscaled]

/-- Proposition 4.11, given the systematic parity code family used in its proof. -/
theorem parity_approximability_lower_bound (hfamily : HasSystematicParityLTCFamily) :
    ∃ (ε c : ℝ) (D₀ : ℕ) (N : Set ℕ), 0 < ε ∧ ε < 1 ∧ 0 < c ∧ 1 ≤ D₀ ∧
      (∀ t : ℕ, ∃ s ∈ N, t ≤ s) ∧
      ∀ A : Algorithm, Approximates A parityLanguage ε → ∀ s ∈ N,
        ∃ (V : Type) (fV : Fintype V) (eV : DecidableEq V) (I : Instance V),
          @Fintype.card V fV = s ∧ I.card ≤ D₀ * s ∧ I.Over parityLanguage ∧
            I.Satisfiable ∧ c * s ≤ @averageSensitivity A V fV eV I := by
  obtain ⟨r, δ, κ, D, hr, hδ, hκ, hD, hcodes⟩ := hfamily
  let θ := min (r / 16) (δ / 16)
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hDen : 0 < 5 * (D : ℝ) := by exact_mod_cast (show 0 < 5 * D by omega)
  let ε := min (1 / 2 : ℝ) (θ * κ / (5 * (D : ℝ)))
  let c := r * δ / (4 * (2 * (D : ℝ) + 1) * (D + 2))
  let N : Set ℕ := {s | ∃ (n k m : ℕ) (C : SystematicParityTests n k m),
    8 ≤ δ * n ∧ SystematicParityFamilyAt C r δ κ D ∧ s = 2 * n + m}
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (mul_pos hθ hκ) hDen)
  refine ⟨ε, c, 5 * D, N, hε, (min_le_left _ _).trans_lt (by norm_num),
    by dsimp [c]; positivity, by omega, ?_, ?_⟩
  · intro t
    obtain ⟨B, hB⟩ := exists_nat_ge (8 / δ)
    obtain ⟨n, k, m, C, hn, hC⟩ := hcodes (max t B)
    have hBn : (B : ℝ) ≤ n := by exact_mod_cast (le_max_right t B).trans hn
    have hlarge := (div_le_iff₀ hδ).mp (hB.trans hBn)
    exact ⟨2 * n + m, ⟨n, k, m, C, by simpa [mul_comm] using hlarge, hC, rfl⟩,
      by have := (le_max_left t B).trans hn; omega⟩
  · intro A hA s hs
    obtain ⟨n, k, m, C, hlarge, hC, rfl⟩ := hs
    have hεθ : 5 * (D : ℝ) * ε ≤ θ * κ := by
      have hmin : ε ≤ θ * κ / (5 * (D : ℝ)) := min_le_right _ _
      rw [mul_comm (5 * (D : ℝ)) ε]
      exact (le_div_iff₀ hDen).mp hmin
    obtain ⟨σ, hσ⟩ := parity_lower_at hC hr hδ hκ hD hε.le
      (min_le_left _ _) (min_le_right _ _) hεθ hlarge A hA
    obtain ⟨hV, hI⟩ := C.parityInstance_sizes σ
    refine ⟨SystematicParityTests.Variable n m, inferInstance, inferInstance, C.parityInstance σ,
      hV, ?_, C.parityInstance_over σ, C.parityInstance_satisfiable σ, ?_⟩
    · rw [hI]
      have hk := C.message_le.trans (hC.block_le hκ (by linarith only [hlarge]))
      calc
        2 * m + k ≤ 5 * m := by omega
        _ ≤ 5 * (D * n) := Nat.mul_le_mul_left _ hC.tests_le
        _ ≤ 5 * D * (2 * n + m) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (by omega)
    · simpa only [c, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hσ

end

end Papers.arxiv_2609_32357
