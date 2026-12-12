/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.LTCReindex
public import Papers.arxiv_2609_32357.LinearTestNormalization
public import Papers.arxiv_2609_32357.TernaryLTCConversion
import Mathlib.Tactic.Positivity

/-!
# From binary linear local testers to systematic parity testers

A bounded-degree form of the constant-rate, constant-distance binary linear LTC
existence theorem is the external input. For example, the tester of Dinur, Evra,
Livne, Lubotzky and Mozes (Ann. of Math. 203, 2026, §4) samples a vertex uniformly
and tests its local view, with each square coordinate incident to four vertices.
The Lean reduction reorders the code coordinates, replaces each test by parity
checks, and expands these checks into ternary checks.
-/

namespace Papers.arxiv_2609_32357

public section

open scoped BigOperators

/-- A uniform bounded-query tester for a binary linear code. Occurrences are indexed
separately even when their scopes or acceptance predicates coincide. -/
structure UniformBinaryLinearTester {n : ℕ} (P : TauCeti.LinearCode (ZMod 2) (Fin n))
    (m q D : ℕ) (κ : ℝ) where
  /-- There is at least one occurrence to sample. -/
  tests_pos : 0 < m
  /-- Each occurrence reads a finite set of distinct coordinates. -/
  scope : Fin m → Finset (Fin n)
  /-- The local views accepted by each test. -/
  allowed : (i : Fin m) → Finset (↥(scope i) → ZMod 2)
  /-- The upper bound on queries in one occurrence. -/
  query_count : ∀ i, (scope i).card ≤ q
  /-- Each coordinate is read in at most `D` occurrences. -/
  degree : ∀ j, (Finset.univ.filter fun i => j ∈ scope i).card ≤ D
  /-- Every codeword passes every occurrence. -/
  completeness : ∀ (x : P) (i : Fin m), (fun j : ↥(scope i) => x.val j.val) ∈ allowed i
  /-- Rejection probability bounds the relative distance from the code. -/
  soundness : ∀ w : Fin n → ZMod 2,
    κ * (TauCeti.hammingDistInf w (P : Set (Fin n → ZMod 2)) : ℝ) / n ≤
      ((Finset.univ.filter fun i => (fun j : ↥(scope i) => w j.val) ∉ allowed i).card : ℝ) / m

/-- Existence of binary linear LTCs of unbounded lengths with constant positive rate,
relative distance and soundness, and bounded query count and coordinate degree. -/
@[expose] def HasGoodBoundedDegreeBinaryLTCFamily : Prop :=
  ∃ (r δ κ : ℝ) (q D : ℕ), 0 < r ∧ 0 < δ ∧ 0 < κ ∧ 0 < q ∧ 0 < D ∧
    ∀ N : ℕ, ∃ (n m : ℕ) (P : TauCeti.LinearCode (ZMod 2) (Fin n)),
      N ≤ n ∧ r * n ≤ Module.finrank (ZMod 2) P ∧
        (∀ x y : P, x ≠ y → δ * n ≤ (hammingDist x.val y.val : ℝ)) ∧
        Nonempty (UniformBinaryLinearTester P m q D κ)

private theorem exists_noncode_of_distance {n k : ℕ} {δ : ℝ}
    (B : BinaryCode n k) (hd : 1 < δ * (n : ℝ))
    (hsep : ∀ σ τ, σ ≠ τ → δ * n ≤ (hammingDist (B.encode σ) (B.encode τ) : ℝ)) :
    ∃ w, w ∉ Set.range B.encode := by
  by_contra! hall
  let i : Fin n := ⟨0, B.message_pos.trans_le B.message_le⟩
  let x : Fin n → Bool := fun _ => false
  let y : Fin n → Bool := fun j => decide (j = i)
  have hxy : x ≠ y := by
    intro h
    simpa [x, y] using congrFun h i
  have hdist : hammingDist x y = 1 := by
    unfold hammingDist
    have heq : Finset.univ.filter (fun j => x j ≠ y j) = {i} := by
      ext j
      simp [x, y]
    rw [heq, Finset.card_singleton]
  obtain ⟨σ, hσ⟩ := hall x
  obtain ⟨τ, hτ⟩ := hall y
  have hστ : σ ≠ τ := fun h => hxy (hσ.symm.trans ((congrArg B.encode h).trans hτ))
  have h := hsep σ τ hστ
  rw [hσ, hτ, hdist, Nat.cast_one] at h
  exact (not_le_of_gt hd) h

/-- This reindexes the family systematically and replaces its tests by homogeneous
bounded-support parity checks. -/
theorem exists_systematic_parityCheckFamily (hfamily : HasGoodBoundedDegreeBinaryLTCFamily) :
    HasBoundedParityCheckLTCFamily := by
  obtain ⟨r, δ, κ, q, D, hr, hδ, hκ, hq, hD, hsource⟩ := hfamily
  refine ⟨r, δ, κ / 2 ^ q, q, D * 2 ^ q, hr, hδ, by positivity,
    Nat.succ_le_of_lt (by positivity), ?_⟩
  intro N
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  obtain ⟨n, m, P, hN, hRate, hSep, ⟨T⟩⟩ := hsource (max N M)
  have hδn : 1 < δ * (n : ℝ) := by
    have hMn : (M : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N M).trans hN)
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp (hM.trans_le hMn)
  have hn : 0 < (n : ℝ) := pos_of_mul_pos_right (zero_lt_one.trans hδn) hδ.le
  have hdim : 0 < Module.finrank (ZMod 2) P := Nat.cast_pos.mp ((mul_pos hr hn).trans_le hRate)
  obtain ⟨L, hsys, hdist, P', hP'⟩ := exists_systematic_binaryLTC P T.scope T.allowed hdim
    T.tests_pos hq hD hκ T.query_count T.degree T.completeness T.soundness hSep
  obtain ⟨m', Q, hm', _, hQ, hDegree, hGood, hSound⟩ :=
    L.exists_parity_tester P' hP' (exists_noncode_of_distance L.code hδn hdist)
  let C : ParityCheckSystem n (Module.finrank (ZMod 2) P) m' :=
    ⟨L.code, hsys, Q, fun i => (hQ i).1, fun σ i => by
      simpa only [paritySum_eq_sum_indicator] using hGood σ i⟩
  refine ⟨n, _, m', C, (le_max_left N M).trans hN, hm', hRate, hdist, fun i => (hQ i).2,
    hDegree, ?_⟩
  intro w
  have h := (le_div_iff₀ (Nat.cast_pos.mpr hm')).mp (hSound w)
  rw [div_mul_eq_mul_div₀] at h
  have h' := (div_le_iff₀ hn).mp h
  simpa only [C, ParityCheckSystem.rejectedRows, paritySum_eq_sum_indicator,
    mul_comm (n : ℝ), mul_right_comm] using h'

/-- A family of good bounded-degree binary linear LTCs yields the systematic ternary parity
LTCs in Lemma 4.14, with uniform positive rate, relative distance, and soundness. -/
theorem hasSystematicParityLTCFamily_of_goodBoundedDegreeBinaryLTCFamily
    (h : HasGoodBoundedDegreeBinaryLTCFamily) : HasSystematicParityLTCFamily :=
  hasSystematicParityLTCFamily_of_parityChecks (exists_systematic_parityCheckFamily h)

end

end Papers.arxiv_2609_32357
