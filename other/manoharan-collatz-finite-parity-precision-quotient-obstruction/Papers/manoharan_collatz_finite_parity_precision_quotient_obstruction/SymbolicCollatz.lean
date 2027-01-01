/-
Copyright 2026 Ilakkuvaselvi Manoharan.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

/- Source paper attribution (adapted work):
Ilakkuvaselvi Manoharan, Finite parity precision and a fixed-residue
quotient obstruction for shortcut Collatz, version 1 (CC BY 4.0).
https://sci-layer.vercel.app/articles/collatz-finite-parity-precision-quotient-obstruction
OpenAI Codex assisted with the Lean port.
-/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Finite parity precision and the fixed-residue obstruction

The finite precision assertion lowers the modulus at each step. The fixed-residue
obstruction instead keeps the input and output modulus equal. A separate strict-descent
implication retains its explicit descent premise.
-/

public section

namespace Papers.manoharan_collatz_finite_parity_precision_quotient_obstruction

open Function

/-- The shortcut Collatz step, including its combined odd step and halving. -/
def shortcutCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The parity bit of a state, with `true` recording odd parity. -/
def parityBit (n : ℕ) : Bool := decide (n % 2 ≠ 0)

/-- The first `k` parities, including the starting state's parity when `k > 0`. -/
def parityWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => parityBit n :: parityWord k (shortcutCollatz n)

private theorem parityBit_add_even (n q : ℕ) : parityBit (n + 2 * q) = parityBit n := by
  simp only [parityBit, show (n + 2 * q) % 2 = n % 2 by omega]

private theorem shortcut_add_even (n q : ℕ) :
    shortcutCollatz (n + 2 * q) =
      shortcutCollatz n + (if n % 2 = 0 then 1 else 3) * q := by
  have hmod : (n + 2 * q) % 2 = n % 2 := by omega
  by_cases he : n % 2 = 0 <;> simp [shortcutCollatz, hmod, he] <;> omega

private theorem residue_step {k n m : ℕ} (h : n ≡ m [MOD 2 ^ (k + 1)]) :
    parityBit n = parityBit m ∧ shortcutCollatz n ≡ shortcutCollatz m [MOD 2 ^ k] := by
  let d : ℕ := 2 ^ k
  let r := n % (d * 2)
  have h' : n % (d * 2) = m % (d * 2) := by
    change n % (2 ^ (k + 1)) = m % (2 ^ (k + 1)) at h
    simpa only [pow_succ, d] using h
  have hn : n = r + 2 * (d * (n / (d * 2))) := by
    change n = n % (d * 2) + 2 * (d * (n / (d * 2)))
    rw [← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mod_add_div]
  have hm : m = r + 2 * (d * (m / (d * 2))) := by
    change m = n % (d * 2) + 2 * (d * (m / (d * 2)))
    rw [h', ← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mod_add_div]
  rw [hn, hm]
  constructor
  · simp only [parityBit_add_even]
  · rw [shortcut_add_even, shortcut_add_even]
    have reduce (a b : ℕ) : (a + (if r % 2 = 0 then 1 else 3) * (d * b)) % d = a % d := by
      rw [Nat.mul_left_comm (if r % 2 = 0 then 1 else 3) d b]
      rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    exact (reduce _ _).trans (reduce _ _).symm

/-- Theorem 1. Equal starting residues fix the first parities and retain the indicated
residue precision at every prefix. -/
theorem finiteParityPrecision {k n m : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    parityWord k n = parityWord k m ∧
      ∀ j ≤ k, shortcutCollatz^[j] n ≡ shortcutCollatz^[j] m [MOD 2 ^ (k - j)] := by
  induction k generalizing n m with
  | zero =>
    refine ⟨rfl, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst j
    simpa using h
  | succ k ih =>
    obtain ⟨hpar, hstep⟩ := residue_step h
    obtain ⟨hwords, hres⟩ := ih hstep
    refine ⟨by simp only [parityWord, hpar, hwords], fun j hj => ?_⟩
    cases j with
    | zero => simpa using h
    | succ j =>
      simpa only [Nat.succ_sub_succ_eq_sub, iterate_succ_apply] using
        hres j (Nat.le_of_succ_le_succ hj)

/-- Theorem 2's positive witness. Two states in one residue class have distinct
one-step image residues at every positive exponent. -/
theorem fixedPowerTwoObstruction (k : ℕ) (hk : 0 < k) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n ≡ m [MOD 2 ^ k] ∧
      ¬ shortcutCollatz n ≡ shortcutCollatz m [MOD 2 ^ k] := by
  cases k with
  | zero => omega
  | succ k =>
    let p : ℕ := 2 ^ k
    have hp : 0 < p := Nat.pow_pos (by decide)
    have hmodulus : (2 : ℕ) ^ (k + 1) = p * 2 := pow_succ 2 k
    refine ⟨p * 2, (p * 2) * 2, by omega, by omega, ?_, ?_⟩
    · change (p * 2) % 2 ^ (k + 1) = (p * 2 * 2) % 2 ^ (k + 1)
      rw [hmodulus, Nat.mod_self, Nat.mul_mod_right]
    · have halving (x : ℕ) : shortcutCollatz (x * 2) = x := by
        unfold shortcutCollatz
        have he : (x * 2) % 2 = 0 := by omega
        rw [ite_eq_left he]
        omega
      change shortcutCollatz (p * 2) % 2 ^ (k + 1) ≠
        shortcutCollatz (p * 2 * 2) % 2 ^ (k + 1)
      rw [hmodulus, halving (p * 2), halving p, Nat.mod_self,
        Nat.mod_eq_of_lt (show p < p * 2 by omega)]
      omega

/-- Theorem 2. No endomorphism of residue labels can give an exact one-step quotient
for the shortcut map at a fixed positive exponent. -/
theorem noFixedPowerTwoFactor (k : ℕ) (hk : 0 < k) :
    ¬ ∃ G : ℕ → ℕ, Semiconj (fun n => n % 2 ^ k) shortcutCollatz G := by
  rintro ⟨G, h⟩
  obtain ⟨n, m, _, _, hnm, hsplit⟩ := fixedPowerTwoObstruction k hk
  apply hsplit
  calc
    shortcutCollatz n % 2 ^ k = G (n % 2 ^ k) := h n
    _ = G (m % 2 ^ k) := congrArg G hnm
    _ = shortcutCollatz m % 2 ^ k := (h m).symm

private theorem iterate_pos (F : ℕ → ℕ) (hpos : ∀ n, 0 < n → 0 < F n)
    (k n : ℕ) (hn : 0 < n) : 0 < (F^[k]) n := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [iterate_succ_apply']; exact hpos _ ih

/-- Theorem 3. A positive start reaches the target if every positive start outside it
admits a strict descent iterate and the map preserves positivity. -/
theorem reachesTargetOfStrictDescent (F : ℕ → ℕ) (target : Set ℕ)
    (stepPos : ∀ n : ℕ, 0 < n → 0 < F n)
    (descends : ∀ n : ℕ, 0 < n → n ∉ target → ∃ j : ℕ, 0 < j ∧ F^[j] n < n) :
    ∀ n : ℕ, 0 < n → ∃ t : ℕ, F^[t] n ∈ target := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases htarget : n ∈ target
    · exact ⟨0, htarget⟩
    · obtain ⟨j, _, hj⟩ := descends n hn htarget
      obtain ⟨t, ht⟩ := ih _ hj (iterate_pos F stepPos j n hn)
      exact ⟨t + j, by simpa only [iterate_add_apply] using ht⟩

private theorem shortcut_pos (n : ℕ) (hn : 0 < n) : 0 < shortcutCollatz n := by
  unfold shortcutCollatz
  split <;> omega

/-- Theorem 3 specialized to the shortcut Collatz map and the target `{1}`. -/
theorem shortcutReachesOneOfStrictDescent
    (descends : ∀ n : ℕ, 1 < n → ∃ j : ℕ, 0 < j ∧ shortcutCollatz^[j] n < n) :
    ∀ n : ℕ, 0 < n → ∃ t : ℕ, shortcutCollatz^[t] n = 1 := by
  have h := reachesTargetOfStrictDescent shortcutCollatz ({1} : Set ℕ) shortcut_pos
    (fun n hn h1 => descends n (by change n ≠ 1 at h1; omega))
  exact h

example : parityWord 3 3 = [true, true, false] ∧
    shortcutCollatz^[1] 3 ≡ shortcutCollatz^[1] 11 [MOD 4] := by decide

example : (2 : ℕ) ≡ 4 [MOD 2] ∧ ¬ shortcutCollatz 2 ≡ shortcutCollatz 4 [MOD 2] :=
  by decide

example : ∀ n : ℕ, 0 < n → ∃ t : ℕ, (fun x : ℕ => max 1 (x - 1))^[t] n = 1 := by
  exact reachesTargetOfStrictDescent (fun x : ℕ => max 1 (x - 1)) ({1} : Set ℕ)
    (by intro n _; omega) (by
      intro n hn hnt
      change n ≠ 1 at hnt
      refine ⟨1, by decide, ?_⟩
      simp only [iterate_one]
      omega)

end Papers.manoharan_collatz_finite_parity_precision_quotient_obstruction
