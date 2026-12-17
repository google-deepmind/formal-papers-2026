/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

/- Source paper attribution (adapted work):
Ilakkuvaselvi Manoharan, Synchronized Collatz Seeds with Exact First Hitting
Times, version 1 (CC BY 4.0).
https://sci-layer.vercel.app/articles/collatz-synchronized-seed-quotas
OpenAI Codex assisted with the original proof development and this Lean port.
-/

public import Init

public section

/-!
# A synchronized inverse family for Collatz

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
ORCID 0009-0008-8073-5416. OpenAI Codex assisted with proof development and
formalization. The two allowable inverse exponents modulo 9 are classical,
as in Crandall (1978), Lemma 5.2.
-/

namespace Papers.manoharan_collatz_synchronized_seed_quotas

/-- One shortcut Collatz step, combining the odd step with the next halving. -/
@[expose] def shortcut (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- One ordinary Collatz step. -/
@[expose] def ordinary (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iterate a natural-number map the specified number of times. -/
@[expose] def iterate (step : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | j + 1 => step (iterate step x j)

/-- Count the odd inputs in a shortcut prefix, starting at the given seed. -/
@[expose] def oddCount (x : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => oddCount x j + (if iterate shortcut x j % 2 = 0 then 0 else 1)

/-- The all-even choice and the choices of the smaller or larger odd inverse exponents. -/
inductive Digit where
  | even | left | right
  deriving DecidableEq

/-- Select an odd inverse exponent from the parent residue modulo nine. -/
@[expose] def exponent (x : Nat) (side : Bool) : Nat :=
  match x % 9 with
  | 1 => if side then 4 else 2
  | 2 => if side then 3 else 1
  | 4 => if side then 6 else 2
  | 5 => if side then 5 else 3
  | 7 => if side then 6 else 4
  | 8 => if side then 5 else 1
  | _ => 1

/-- The inverse seed padded with even steps to reach length six. -/
@[expose] def oddChild (x p : Nat) : Nat :=
  2 ^ (6 - p) * ((2 ^ p * x - 1) / 3)

/-- The six-shortcut inverse child specified by one code digit. -/
@[expose] def child (x : Nat) : Digit → Nat
  | .even => 64 * x
  | .left => oddChild x (exponent x false)
  | .right => oddChild x (exponent x true)

/-- The number of odd inputs in the inverse block for a digit. -/
@[expose] def cost : Digit → Nat
  | .even => 0
  | _ => 1

/-- The seed obtained from 5 by applying the coded inverse blocks. -/
@[expose] def seed : List Digit → Nat
  | [] => 5
  | d :: w => child (seed w) d

/-- The number of non-even digits in a code word. -/
@[expose] def weight : List Digit → Nat
  | [] => 0
  | d :: w => cost d + weight w

private theorem iterate_add (step : Nat → Nat) (x a b : Nat) :
    iterate step x (a + b) = iterate step (iterate step x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg step ih

private theorem oddCount_add (x a b : Nat) :
    oddCount x (a + b) = oddCount x a + oddCount (iterate shortcut x a) b := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    change oddCount x (a + b) +
        (if iterate shortcut x (a + b) % 2 = 0 then 0 else 1) =
      oddCount x a + (oddCount (iterate shortcut x a) b +
        (if iterate shortcut (iterate shortcut x a) b % 2 = 0 then 0 else 1))
    rw [ih, iterate_add, Nat.add_assoc]

private theorem ordinary_prefix (x j : Nat) :
    iterate ordinary x (j + oddCount x j) = iterate shortcut x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let y := iterate shortcut x j
    by_cases hy : y % 2 = 0
    · have ht : j + 1 + oddCount x (j + 1) = (j + oddCount x j) + 1 := by
        change j + 1 + (oddCount x j + (if y % 2 = 0 then 0 else 1)) = _
        rw [ite_eq_left hy]
        omega
      rw [ht, iterate_add, ih]
      change ordinary y = shortcut y
      simp [ordinary, shortcut, hy]
    · have he : (3 * y + 1) % 2 = 0 := by omega
      have ht : j + 1 + oddCount x (j + 1) = (j + oddCount x j) + 2 := by
        change j + 1 + (oddCount x j + (if y % 2 = 0 then 0 else 1)) = _
        rw [ite_eq_right hy]
        omega
      rw [ht, iterate_add, ih]
      change ordinary (ordinary y) = shortcut y
      have ho : ordinary y = 3 * y + 1 := by simp [ordinary, hy]
      rw [ho]
      simp [ordinary, shortcut, he, hy]

private theorem padding (x p : Nat) :
    iterate shortcut (2 ^ p * x) p = x ∧ oddCount (2 ^ p * x) p = 0 := by
  induction p with
  | zero => simp [iterate, oddCount]
  | succ p ih =>
    have hnum : 2 ^ (p + 1) * x = 2 * (2 ^ p * x) := by
      rw [Nat.pow_succ]; ac_rfl
    have hs : shortcut (2 * (2 ^ p * x)) = 2 ^ p * x := by
      unfold shortcut
      have he : 2 * (2 ^ p * x) % 2 = 0 := by omega
      rw [ite_eq_left he]
      omega
    have hlen : p + 1 = 1 + p := by omega
    constructor
    · rw [hnum, hlen, iterate_add]
      change iterate shortcut (shortcut (2 * (2 ^ p * x))) p = x
      rw [hs]
      exact ih.1
    · rw [hnum, hlen, oddCount_add]
      change oddCount (2 * (2 ^ p * x)) 1 +
        oddCount (shortcut (2 * (2 ^ p * x))) p = 0
      rw [hs, ih.2]
      have he : 2 * (2 ^ p * x) % 2 = 0 := by omega
      simp [oddCount, iterate, he]

private theorem exponent_valid {x : Nat} (hx : x % 3 ≠ 0) (side : Bool) :
    let p := exponent x side
    1 ≤ p ∧ p ≤ 6 ∧ (2 ^ p * x % 9 = 4 ∨ 2 ^ p * x % 9 = 7) := by
  have h := Nat.mod_add_div x 9
  have hr : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨
      x % 9 = 7 ∨ x % 9 = 8 := by omega
  cases side <;> rcases hr with he | he | he | he | he | he <;>
    simp [exponent, he] <;> omega

private theorem exponent_order {x : Nat} (hx : x % 3 ≠ 0) :
    exponent x false < exponent x true := by
  have h := Nat.mod_add_div x 9
  have hr : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨
      x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases hr with he | he | he | he | he | he <;> simp [exponent, he]

private theorem pow_le (p q : Nat) (h : p ≤ q) : 2 ^ p ≤ 2 ^ q := by
  induction q with
  | zero =>
    have hp : p = 0 := by omega
    simp [hp]
  | succ q ih =>
    by_cases ht : p = q + 1
    · simp [ht]
    · have hr := ih (by omega)
      rw [Nat.pow_succ]
      omega

private theorem pow_lt (p q : Nat) (h : p < q) : 2 ^ p < 2 ^ q := by
  have hm := pow_le (p + 1) q (by omega)
  have hp : 0 < 2 ^ p := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at hm
  omega

private theorem odd_child_spec {x p : Nat} (hx : 5 ≤ x)
    (hp : 1 ≤ p) (hp' : p ≤ 6) (hr : 2 ^ p * x % 9 = 4 ∨ 2 ^ p * x % 9 = 7) :
    16 * x ≤ oddChild x p ∧
    oddChild x p % 3 ≠ 0 ∧
    iterate shortcut (oddChild x p) 6 = x ∧
    oddCount (oddChild x p) 6 = 1 ∧
    3 * oddChild x p + 2 ^ (6-p) = 64 * x := by
  let z := (2 ^ p * x - 1) / 3
  let a := 6 - p
  let b := p - 1
  have hab : a + (1 + b) = 6 := by omega
  have hpb : p = b + 1 := by omega
  have ha2 : 2 ^ a ≤ 32 := by
    have h := pow_le a 5 (by omega)
    exact h
  have hn : 0 < 2 ^ p * x := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hm : 3 * z + 1 = 2 ^ p * x := by
    have h := Nat.mod_add_div (2 ^ p * x) 9
    dsimp [z]
    omega
  have hz3 : z % 3 ≠ 0 := by
    rw [← hm] at hr
    omega
  have hz2 : z % 2 ≠ 0 := by
    have hpow : 2 ^ p * x = 2 * (2 ^ b * x) := by
      rw [hpb, Nat.pow_succ]; ac_rfl
    rw [hpow] at hm
    omega
  have hstep : shortcut z = 2 ^ b * x := by
    rw [shortcut, ite_eq_right hz2, hm, hpb, Nat.pow_succ]
    have hmul : 2 ^ b * 2 * x = 2 * (2 ^ b * x) := by ac_rfl
    rw [hmul]
    omega
  have hweight : 3 * oddChild x p + 2 ^ a = 64 * x := by
    change 3 * (2 ^ a * z) + 2 ^ a = _
    calc
      _ = (3 * z) * 2 ^ a + 1 * 2 ^ a := by simp only [Nat.one_mul]; ac_rfl
      _ = (3 * z + 1) * 2 ^ a := (Nat.add_mul ..).symm
      _ = (2 ^ a * 2 ^ p) * x := by rw [hm]; ac_rfl
      _ = _ := by
        rw [← Nat.pow_add]
        have htotal : a + p = 6 := by omega
        rw [htotal]
  have hmod : oddChild x p % 3 ≠ 0 := by
    change (2 ^ a * z) % 3 ≠ 0
    rw [Nat.mul_mod]
    have ha : a ≤ 5 := by omega
    have cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases cases with h | h | h | h | h | h <;>
      rw [h] <;> simp (config := { decide := true }) <;> omega
  have hpad := padding z a
  have htail := padding x b
  have hiter : iterate shortcut (oddChild x p) 6 = x := by
    change iterate shortcut (2 ^ a * z) 6 = x
    rw [← hab, iterate_add, hpad.1, iterate_add]
    change iterate shortcut (shortcut z) b = x
    rw [hstep]
    exact htail.1
  have hcount : oddCount (oddChild x p) 6 = 1 := by
    change oddCount (2 ^ a * z) 6 = 1
    rw [← hab, oddCount_add, hpad.1, hpad.2, oddCount_add]
    change 0 + (oddCount z 1 + oddCount (shortcut z) b) = 1
    rw [hstep, htail.2]
    simp [oddCount, iterate, hz2]
  exact ⟨by omega, hmod, hiter, hcount, hweight⟩

private theorem child_spec {x : Nat} (hx : 5 ≤ x) (hu : x % 3 ≠ 0) (d : Digit) :
    16 * x ≤ child x d ∧ child x d % 3 ≠ 0 ∧
    iterate shortcut (child x d) 6 = x ∧ oddCount (child x d) 6 = cost d ∧
    3 ^ cost d * child x d ≤ 64 * x := by
  cases d with
  | even =>
    have h := padding x 6
    exact ⟨by simp [child]; omega, by simp [child]; omega,
      h.1, h.2, by simp [child, cost]⟩
  | left =>
    obtain ⟨h1, h2, hr⟩ := exponent_valid hu false
    obtain ⟨hl, hm, hs, ho, hb⟩ := odd_child_spec hx h1 h2 hr
    refine ⟨hl, hm, hs, ho, ?_⟩
    change 3 * oddChild x (exponent x false) ≤ _
    rw [← hb]
    exact Nat.le_add_right _ _
  | right =>
    obtain ⟨h1, h2, hr⟩ := exponent_valid hu true
    obtain ⟨hl, hm, hs, ho, hb⟩ := odd_child_spec hx h1 h2 hr
    refine ⟨hl, hm, hs, ho, ?_⟩
    change 3 * oddChild x (exponent x true) ≤ _
    rw [← hb]
    exact Nat.le_add_right _ _

private theorem child_injective {x : Nat} (hx : 5 ≤ x) (hu : x % 3 ≠ 0) :
    ∀ {a b : Digit}, child x a = child x b → a = b := by
  obtain ⟨h1, h2, hr⟩ := exponent_valid hu false
  obtain ⟨i1, i2, ir⟩ := exponent_valid hu true
  have hA := (odd_child_spec hx h1 h2 hr).2.2.2.2
  have hB := (odd_child_spec hx i1 i2 ir).2.2.2.2
  have hlt := exponent_order hu
  have hp := pow_lt (6 - exponent x true) (6 - exponent x false) (by omega)
  have neLeft : child x .even ≠ child x .left := by
    intro h
    have hEven := (child_spec hx hu .even).2.2.2.1
    have hLeft := (child_spec hx hu .left).2.2.2.1
    rw [h, hLeft] at hEven
    contradiction
  have neRight : child x .even ≠ child x .right := by
    intro h
    have hEven := (child_spec hx hu .even).2.2.2.1
    have hRight := (child_spec hx hu .right).2.2.2.1
    rw [h, hRight] at hEven
    contradiction
  intro a b hab
  cases a <;> cases b
  all_goals
    first
    | rfl
    | exact False.elim (neLeft hab)
    | exact False.elim (neLeft hab.symm)
    | exact False.elim (neRight hab)
    | exact False.elim (neRight hab.symm)
    | exfalso
      simp only [child] at hab
      omega

private theorem seed_valid (w : List Digit) : 5 ≤ seed w ∧ seed w % 3 ≠ 0 := by
  induction w with
  | nil => decide
  | cons d w ih =>
    obtain ⟨hl, hm, _⟩ := child_spec ih.1 ih.2 d
    exact ⟨by change 5 ≤ child (seed w) d; omega, hm⟩

/-- The complete encoded prefix reaches the fixed root, with one odd input per nonzero digit. -/
theorem shortcut_clock (w : List Digit) :
    iterate shortcut (seed w) (6 * w.length) = 5 ∧
    oddCount (seed w) (6 * w.length) = weight w := by
  induction w with
  | nil => decide
  | cons d w ih =>
    obtain ⟨_, _, hi, ho, _⟩ := child_spec (seed_valid w).1 (seed_valid w).2 d
    have hn : 6 * (d :: w).length = 6 + 6 * w.length := by
      simp only [List.length_cons]; omega
    rw [hn, iterate_add, oddCount_add]
    change (iterate shortcut (iterate shortcut (child (seed w) d) 6) (6 * w.length) = 5) ∧
      (oddCount (child (seed w) d) 6 +
        oddCount (iterate shortcut (child (seed w) d) 6) (6 * w.length) = cost d + weight w)
    rw [hi, ho, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- Every six-aligned window from an encoded seed satisfies the half-odd bound. -/
theorem six_step_quota (w : List Digit) (k : Nat) : oddCount (seed w) (6 * k) ≤ 3 * k := by
  have atOne : ∀ n, oddCount 1 (6 * n) = 3 * n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have h : 6 * (n + 1) = 6 + 6 * n := by omega
      have hone : iterate shortcut 1 6 = 1 := by decide
      have hcount : oddCount 1 6 = 3 := by decide
      rw [h, oddCount_add, hone, hcount, ih]
      omega
  induction w generalizing k with
  | nil =>
    change oddCount 5 (6 * k) ≤ 3 * k
    cases k with
    | zero => decide
    | succ k =>
      have h : 6 * (k + 1) = 6 + 6 * k := by omega
      have hhit : iterate shortcut 5 6 = 1 := by decide
      have hcount : oddCount 5 6 = 2 := by decide
      rw [h, oddCount_add, hhit, hcount, atOne k]
      omega
  | cons d w ih =>
    cases k with
    | zero => simp [oddCount]
    | succ k =>
      obtain ⟨_, _, hi, ho, _⟩ := child_spec (seed_valid w).1 (seed_valid w).2 d
      have h : 6 * (k + 1) = 6 + 6 * k := by omega
      rw [h, oddCount_add]
      change oddCount (child (seed w) d) 6 +
        oddCount (iterate shortcut (child (seed w) d) 6) (6 * k) ≤ 3 * (k + 1)
      rw [hi, ho]
      have hw : cost d ≤ 1 := by cases d <;> decide
      have hq := ih k
      omega

/-- Every window in the previously proposed quota holds unconditionally on the encoded seeds. -/
theorem odd_step_quota (w : List Digit) (k : Nat) :
    oddCount (seed w) (1200 * k) ≤ 600 * k := by
  have h := six_step_quota w (200 * k)
  have hLen : 6 * (200 * k) = 1200 * k := by omega
  rw [hLen] at h
  omega

private theorem cycle_closed (x n : Nat) (h : x = 1 ∨ x = 2 ∨ x = 4) :
    iterate ordinary x n = 1 ∨ iterate ordinary x n = 2 ∨ iterate ordinary x n = 4 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change ordinary (iterate ordinary x n) = 1 ∨
      ordinary (iterate ordinary x n) = 2 ∨ ordinary (iterate ordinary x n) = 4
    rcases ih with hi | hi | hi <;> rw [hi] <;> decide

/-- The ordinary first hit of 1 takes six steps per digit, one step per odd input,
and five final steps. -/
theorem exact_stopping_time (w : List Digit) :
    iterate ordinary (seed w) (6 * w.length + weight w + 5) = 1 ∧
    ∀ t < 6 * w.length + weight w + 5, iterate ordinary (seed w) t ≠ 1 := by
  let n := 6 * w.length + weight w
  have hroot : iterate ordinary (seed w) n = 5 := by
    change iterate ordinary (seed w) (6 * w.length + weight w) = 5
    rw [← (shortcut_clock w).2, ordinary_prefix, (shortcut_clock w).1]
  constructor
  · change iterate ordinary (seed w) (n + 5) = _
    rw [iterate_add, hroot]
    decide
  · intro t ht hhit
    change t < n + 5 at ht
    by_cases hle : t ≤ n
    · have hh : t + (n - t) = n := by omega
      have hc := cycle_closed 1 (n - t) (Or.inl rfl)
      rw [← hhit, ← iterate_add, hh, hroot] at hc
      omega
    · have hh : n + (t - n) = t := by omega
      rw [← hh, iterate_add, hroot] at hhit
      have hr : t - n = 1 ∨ t - n = 2 ∨ t - n = 3 ∨ t - n = 4 := by omega
      rcases hr with h | h | h | h <;> rw [h] at hhit <;> contradiction

/-- The code is injective at each depth. -/
theorem seeds_distinct {u v : List Digit} (hl : u.length = v.length)
    (hs : seed u = seed v) : u = v := by
  induction u generalizing v with
  | nil => simpa using hl.symm
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have hlen : u.length = v.length := by simpa using hl
      have ha := (child_spec (seed_valid u).1 (seed_valid u).2 a).2.2.1
      have hb := (child_spec (seed_valid v).1 (seed_valid v).2 b).2.2.1
      change child (seed u) a = child (seed v) b at hs
      have ht : seed u = seed v := by rw [← ha, ← hb, hs]
      have he := ih hlen ht
      subst v
      have hd := child_injective (seed_valid u).1 (seed_valid u).2 hs
      subst b
      rfl

/-- The upper size bound tracks both code depth and the number of odd steps. -/
theorem weighted_size (w : List Digit) :
    3 ^ weight w * seed w ≤ 5 * 64 ^ w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have h := (child_spec (seed_valid w).1 (seed_valid w).2 d).2.2.2.2
    change 3 ^ (cost d + weight w) * child (seed w) d ≤ 5 * 64 ^ (w.length + 1)
    rw [Nat.pow_add, Nat.pow_succ]
    calc
      _ = 3 ^ weight w * (3 ^ cost d * child (seed w) d) := by ac_rfl
      _ ≤ 3 ^ weight w * (64 * seed w) := Nat.mul_le_mul_left _ h
      _ = (3 ^ weight w * seed w) * 64 := by ac_rfl
      _ ≤ (5 * 64 ^ w.length) * 64 := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

/-- A seed at depth `d` is at least `5 * 16^d`. -/
theorem lower_size (w : List Digit) : 5 * 16 ^ w.length ≤ seed w := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have h := (child_spec (seed_valid w).1 (seed_valid w).2 d).1
    change 5 * 16 ^ (w.length + 1) ≤ child (seed w) d
    rw [Nat.pow_succ]
    calc
      _ = 16 * (5 * 16 ^ w.length) := by ac_rfl
      _ ≤ 16 * seed w := Nat.mul_le_mul_left _ ih
      _ ≤ _ := h

/-- Every depth-`d` seed reaches `1` within `7 * d + 5` ordinary Collatz steps. -/
theorem stopping_time_bound (w : List Digit) :
    ∃ t ≤ 7 * w.length + 5, iterate ordinary (seed w) t = 1 := by
  have hw : weight w ≤ w.length := by
    induction w with
    | nil => decide
    | cons d w ih =>
      have hd : cost d ≤ 1 := by cases d <;> decide
      change cost d + weight w ≤ w.length + 1
      omega
  exact ⟨6 * w.length + weight w + 5, by omega, (exact_stopping_time w).1⟩


/-- The three choices at parent 5 give this concrete first layer. -/
example : seed [.even] = 320 ∧ seed [.left] = 104 ∧ seed [.right] = 106 := by
  decide

/-- The odd inverse choices at depth one have their first ordinary hit at time 12. -/
example : iterate ordinary (seed [.left]) 12 = 1 ∧
    ∀ t < 12, iterate ordinary (seed [.left]) t ≠ 1 := by
  exact exact_stopping_time [.left]

end Papers.manoharan_collatz_synchronized_seed_quotas
