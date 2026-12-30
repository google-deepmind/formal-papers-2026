/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopHullScanSpec

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Closing the certificate and comparing the zero-width choice

We may compare the hull value with the greatest continuation over all
endpoints. If a continuation wins, its point mass is optimal and its
width must be zero. This gives the same comparison without storing a
separate sentinel for an absent zero-width endpoint.
-/

namespace QuantumLearning.StopHull

/-- Fields of `Solution` for closing the certificate and comparing the zero-width choice: `value`,
`mass`, `roots`. -/
structure Solution (K : Type*) where
  /-- `Solution.value` has type `K`. -/
  value : K
  /-- `Solution.mass` has type `ℕ → K`. -/
  mass : ℕ → K
  /-- `Solution.roots` has type `ℕ → K`. -/
  roots : ℕ → K

variable {K : Type*} [Field K] {A B : ℕ → K} {n j k : ℕ} {xs : List ℕ} {f : Fit K}

/-- `sure` is given by `⟨B k, point k, fun i => if i < k then 1 else 0⟩`. -/
def sure (B : ℕ → K) (k : ℕ) : Solution K :=
  ⟨B k, point k, fun i => if i < k then 1 else 0⟩

/-- `Fit.result` is given by `⟨f.value, law f.slope m, root f.slope m⟩`. -/
def Fit.result (f : Fit K) (m : ℕ) : Solution K :=
  ⟨f.value, law f.slope m, root f.slope m⟩

variable [LinearOrder K]

/-- `best` is given by `best B n if n = 0 ∨ B i < B (n + 1) then n + 1 else i`. -/
def best (B : ℕ → K) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let i := best B n
    if n = 0 ∨ B i < B (n + 1) then n + 1 else i

/-- `solve` in closing the certificate and comparing the zero-width choice. -/
def solve (A B : ℕ → K) (n : ℕ) : Solution K :=
  let k := best B n
  match hull A B n with
  | [] => sure B k
  | j :: xs =>
    let f := scan A B j 0 xs
    if f.value ≤ B k then sure B k else f.result j

/-- The three cases are an active hull, a competing point mass, and
a node with no positive cumulative width. -/
inductive Verified (n : ℕ) (A B : ℕ → K) : Solution K → Prop
  | active {m : ℕ} {f : Fit K} (h : Certificate n A B f.value f.slope m) :
      Verified n A B (f.result m)
  | alternative {k : ℕ} {s : ℕ → K} (hk : 0 < k) (hn : k ≤ n) (h : Dual n A B (B k) s) :
      Verified n A B (sure B k)
  | empty {k : ℕ} (hk : 0 < k) (hn : k ≤ n) (hz : ∀ i < n, width A i = 0)
      (hb : ∀ i, 0 < i → i ≤ n → B i ≤ B k) : Verified n A B (sure B k)

omit [Field K] in
theorem best_spec (B : ℕ → K) (hn : 0 < n) :
    0 < best B n ∧ best B n ≤ n ∧ ∀ i, 0 < i → i ≤ n → B i ≤ B (best B n) := by
  induction n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n ih =>
    rw [best]
    dsimp only
    by_cases he : n = 0
    · subst n
      simp only [true_or, ↓reduceIte]
      exact ⟨by omega,le_rfl,fun i hi hj => le_of_eq (congrArg B (by omega))⟩
    obtain ⟨hi,hj,hb⟩ := ih (Nat.pos_of_ne_zero he)
    split
    next h =>
      have hp := (h.resolve_left he).le
      refine ⟨hn,le_rfl,?_⟩
      intro i h₀ h₁
      rcases h₁.eq_or_lt with rfl | ht
      · exact le_rfl
      exact (hb i h₀ (Nat.le_of_lt_succ ht)).trans hp
    next h =>
      refine ⟨hi,Nat.le_succ_of_le hj,?_⟩
      intro i h₀ h₁
      rcases h₁.eq_or_lt with rfl | ht
      · exact not_lt.mp (fun ht => h (Or.inr ht))
      exact hb i h₀ (Nat.le_of_lt_succ ht)

variable [IsStrictOrderedRing K]

theorem Scanned.supports (h : Scanned A B j 0 xs f) (hh : Hull A B n (j :: xs))
    (ha : Monotone A) {i : ℕ} (hi : 0 < i) (hn : i ≤ n) (hp : 0 < A i) :
    B i + price A f.slope i ≤ f.value := by
  obtain ⟨k,hk,hm⟩ := hh.covers i hi hn hp (f.slope i)
  unfold line at hm
  linarith only [hm,h.below k hk,price_tangent ha h.ordered i k]

theorem Scanned.dual (h : Scanned A B j 0 xs f) (hh : Hull A B n (j :: xs))
    (h₀ : A 0 = 0) (ha : Monotone A) {x : K} (hx : f.value ≤ x)
    (hb : ∀ i, 0 < i → i ≤ n → B i ≤ x) :
    Dual n A B x f.slope := by
  have hn := (hh.indices j List.mem_cons_self).2
  refine ⟨h₀, ha, h.positive, ?_, ?_⟩
  · rw [charge_full ha hn hh.last,h.paid,sub_zero]
  · intro i hi hi'
    rcases (h₀.symm.trans_le (ha (Nat.zero_le i))).eq_or_lt with he | hp
    · rw [price_flat ha h₀ he.symm, add_zero]
      exact hb i hi hi'
    exact (h.supports hh ha hi hi' hp).trans hx

theorem solve_verified (h₀ : A 0 = 0) (ha : Monotone A) (B : ℕ → K) (hn : 0 < n) :
    Verified n A B (solve A B n) := by
  have hh := hull_spec h₀ ha B n
  obtain ⟨hk,hk',hb⟩ := best_spec B hn
  unfold solve
  cases he : hull A B n with
  | nil =>
    rw [he] at hh
    have hz : A 0 = A n := h₀.trans hh.last
    exact .empty hk hk' (fun i hi => width_zero ha hz (Nat.zero_le i) hi) hb
  | cons j xs =>
    rw [he] at hh
    have hc : Chain A B j xs := hh.proper
    have hs := scan_spec h₀ (H := 0) zero_lt_one hc
    dsimp only
    split
    next ht =>
      exact .alternative hk hk' (hs.dual hh h₀ ha ht hb)
    next ht =>
      have ht' := not_le.mp ht
      obtain ⟨hj,hj'⟩ := hh.indices _ List.mem_cons_self
      exact .active ⟨hs.dual hh h₀ ha le_rfl (fun i hi hi' => (hb i hi hi').trans ht'.le),
        hs.ordered,hj,hj',hh.last,hs.endpoint,hs.contact⟩


end QuantumLearning.StopHull

end Papers.quantum_learning_and_measurement
