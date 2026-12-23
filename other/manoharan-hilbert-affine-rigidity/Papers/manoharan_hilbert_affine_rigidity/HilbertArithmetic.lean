/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Supporting arithmetic for the Hilbert Collatz-type map

Source: Ilakkuvaselvi Manoharan, Affine Rigidity and Survivor Exclusions
for the Hilbert Collatz-Type Map (CC BY 4.0).
https://sci-layer.vercel.app/articles/hilbert-affine-rigidity
OpenAI Codex assisted the original formalization and this port.
-/

public section

namespace Papers.manoharan_hilbert_affine_rigidity

theorem hilbert_six_growth_constant :
    (5 : ℚ)^6 / 4^6 * (523 / 500) / 4 = 8171875 / 8192000 ∧
      (8171875 : ℚ) / 8192000 < 1 := by
  norm_num

theorem hilbert_survival_density_constant :
    (3 : ℚ) / 2 / 2^6 = 3 / 128 := by
  norm_num

/-- The four-branch Hilbert residue-affine step. -/
def hilbertStep (n : ℕ) : ℕ :=
  match n % 4 with
  | 0 => n / 4
  | 1 => 5 * (n / 4) + 3
  | 2 => 4 * (n / 4) + 4
  | _ => 4 * (n / 4) + 4

/-- Whether the finite orbit prefix drops below its start. -/
def hilbertDrops (start current : ℕ) : ℕ → Bool
  | 0 => decide (current < start)
  | steps + 1 => decide (current < start) || hilbertDrops start (hilbertStep current) steps

theorem hilbert_small_starts_divisible_after_shift :
    (List.range 63).all
      (fun q => let n := (q + 1) * 4^7 - 7; hilbertDrops n n 24) = true := by
  decide

theorem hilbert_cycle_power_comparisons :
    (5 : ℕ)^497 * (4^10)^80 < 4^497 * (4^11 - 23)^80 ∧
      (4 : ℕ)^(127 + 789) < 5^789 := by
  decide +kernel

theorem hilbert_cycle_length_from_counts (blocks growing : ℕ)
    (lower : 497 * blocks < 80 * growing)
    (upper : 127 * growing < 789 * blocks) :
    207 ≤ blocks ∧ 1286 ≤ growing ∧ 1493 ≤ blocks + growing := by
  have h₁ : 497 * blocks + 1 ≤ 80 * growing := by omega
  have h₂ : 127 * growing + 1 ≤ 789 * blocks := by omega
  have h₃ : 127 * (497 * blocks + 1) ≤ 127 * (80 * growing) :=
    Nat.mul_le_mul_left 127 h₁
  have h₄ : 80 * (127 * growing + 1) ≤ 80 * (789 * blocks) :=
    Nat.mul_le_mul_left 80 h₂
  omega

theorem hilbert_residue_class_spacing (m r q₁ q₂ : ℕ) (hne : q₁ ≠ q₂) :
    m ≤ (m * q₁ + r) - (m * q₂ + r) + ((m * q₂ + r) - (m * q₁ + r)) := by
  have horder : q₁ < q₂ ∨ q₂ < q₁ := by omega
  rcases horder with h | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show q₁ + 1 ≤ q₂ by omega)
    rw [hk, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show q₂ + 1 ≤ q₁ by omega)
    rw [hk, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

theorem hilbert_binary_exit_lifts_distinct (y slope q₂ q₃ : ℕ)
    (exit₂ : (y + slope * q₂) % 4 ^ 8 = 2 * 4 ^ 7)
    (exit₃ : (y + slope * q₃) % 4 ^ 8 = 3 * 4 ^ 7) :
    q₂ ≠ q₃ := by
  intro equal
  rw [equal] at exit₂
  norm_num at exit₂ exit₃
  omega

theorem hilbert_larger_child_exceeds_modulus (m r q₂ q₃ : ℕ)
    (positive : 0 < r) (distinct : q₂ ≠ q₃) :
    m < m * q₂ + r ∨ m < m * q₃ + r := by
  have spacing := hilbert_residue_class_spacing m r q₂ q₃ distinct
  omega

theorem hilbert_lift_positive_seed_obstruction (m r digit x : ℕ)
    (positive : 0 < r) (lift : 0 < digit)
    (compatible : m * digit + r ≤ x) :
    m < x := by
  have h : m * 1 ≤ m * digit := Nat.mul_le_mul_left m lift
  omega

theorem hilbert_seven_step_growth_constants :
    (4 : ℕ)^8 < 5^7 ∧ 23 * 4^8 < 120 * (5^7 - 4^8) := by
  decide

theorem hilbert_distinct_tags_block_aligned_match {Tag : Type} (tag : ℕ → Tag)
    (injective : Function.Injective tag) {i j a b : ℕ}
    (positions : i + a = j + b) (sameTag : tag a = tag b) : i = j := by
  have aligned := injective sameTag
  omega

/-- Enumerated finite offsets for the fixed-seven return. -/
def hilbertSevenOffsets : ℕ → List ℕ
  | 0 => [0]
  | b + 1 => (hilbertSevenOffsets b).flatMap fun c =>
      [21, 22, 23].map fun d => 78125 * c + 65536^b * d

theorem hilbert_seven_prefix_offset (u d : ℕ → ℕ) (b : ℕ)
    (step : ∀ i < b, 65536 * u (i + 1) = 78125 * u i + d i)
    (digits : ∀ i < b, 21 ≤ d i ∧ d i ≤ 23) :
    ∃ c ∈ hilbertSevenOffsets b, 65536^b * u b = 78125^b * u 0 + c := by
  induction b with
  | zero =>
      exact ⟨0, by simp [hilbertSevenOffsets], by simp⟩
  | succ b ih =>
      obtain ⟨c, hc, eq⟩ := ih
        (fun i hi => step i (Nat.lt_succ_of_lt hi))
        (fun i hi => digits i (Nat.lt_succ_of_lt hi))
      have digit := digits b (Nat.lt_succ_self b)
      have hcases : d b = 21 ∨ d b = 22 ∨ d b = 23 := by omega
      refine ⟨78125 * c + 65536^b * d b, ?_, ?_⟩
      · rw [hilbertSevenOffsets, List.mem_flatMap]
        refine ⟨c, hc, List.mem_map.mpr ⟨d b, ?_, rfl⟩⟩
        rcases hcases with h | h | h <;> simp [h]
      · calc
          65536^(b + 1) * u (b + 1) = 65536^b * (65536 * u (b + 1)) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
          _ = 78125 * (65536^b * u b) + 65536^b * d b := by
            rw [step b (Nat.lt_succ_self b), Nat.mul_add]
            ac_rfl
          _ = 78125^(b + 1) * u 0 + (78125 * c + 65536^b * d b) := by
            rw [eq, Nat.mul_add, Nat.pow_succ]
            ac_rfl

/-- Modular inverse certificate for seven transitions. -/
def hilbertSevenInverse : ℕ := 2590163480601456067600454736950925

/-- Minimum positive normalized start from the finite certificate. -/
def hilbertSevenMinimum : ℕ := 5555832804030618800882513097847

theorem hilbert_seven_inverse :
    hilbertSevenInverse * 78125^7 ≡ 1 [MOD 65536^7] := by
  decide +kernel

-- Kernel evaluation enumerates the finite seven-transition offset certificate.
theorem hilbert_seven_offset_certificate :
    (hilbertSevenOffsets 7).all
      (fun c => decide ((hilbertSevenInverse * c) % 65536^7 ≤
        65536^7 - hilbertSevenMinimum)) = true := by
  decide +kernel

theorem hilbert_seven_consecutive_prefix_lower_bound (u d : ℕ → ℕ)
    (positive : 0 < u 0)
    (step : ∀ i < 7, 65536 * u (i + 1) = 78125 * u i + d i)
    (digits : ∀ i < 7, 21 ≤ d i ∧ d i ≤ 23) :
    hilbertSevenMinimum ≤ u 0 := by
  obtain ⟨c, hc, eq⟩ := hilbert_seven_prefix_offset u d 7 step digits
  have hcert := List.all_eq_true.mp hilbert_seven_offset_certificate c hc
  have hoffset : (hilbertSevenInverse * c) % 65536^7 ≤
      65536^7 - hilbertSevenMinimum := of_decide_eq_true hcert
  have h₁ : 78125^7 * u 0 + c ≡ 0 [MOD 65536^7] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨u 7, eq.symm⟩
  have h₂ : u 0 + hilbertSevenInverse * c ≡ 0 [MOD 65536^7] := by
    have hProduct := hilbert_seven_inverse.mul_right (u 0)
    have hBoth := hProduct.add_right (hilbertSevenInverse * c)
    have hScaled : hilbertSevenInverse * 78125^7 * u 0 +
        hilbertSevenInverse * c ≡ 0 [MOD 65536^7] := by
      simpa only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_zero] using
        h₁.mul_left hilbertSevenInverse
    simpa only [Nat.one_mul] using hBoth.symm.trans hScaled
  by_contra! small
  have hstrict : hilbertSevenMinimum < 65536^7 := by decide +kernel
  have hsum : u 0 + (hilbertSevenInverse * c) % 65536^7 < 65536^7 := by
    omega
  change (u 0 + hilbertSevenInverse * c) % 65536^7 = 0 % 65536^7 at h₂
  rw [Nat.add_mod, Nat.mod_eq_of_lt (lt_trans small hstrict),
    Nat.mod_eq_of_lt hsum, Nat.zero_mod] at h₂
  omega

theorem hilbert_seven_complexity_power_gap :
    (78125 : ℕ)^63 < 65536^64 := by
  decide +kernel

theorem hilbert_seven_offset_tracks_residue (u w d : ℕ)
    (hd : 21 ≤ d ∧ d ≤ 23) (step : 65536 * w = 78125 * u + d) :
    u % 4 ≠ 0 ∧ d = 24 - u % 4 := by
  have hu := Nat.mod_add_div u 4
  have hr := Nat.mod_lt u (by decide : 0 < 4)
  have h : (78125 * u + d) % 4 = 0 := by
    rw [← step, Nat.mul_mod]
    simp
  rw [Nat.add_mod, Nat.mul_mod] at h
  norm_num at h
  omega

theorem hilbert_seven_floor_equivalence (u w d : ℕ) (hd : 21 ≤ d ∧ d ≤ 23) :
    (65536 * w = 78125 * u + d) ↔
      w + 1 = (78125 * (u + 1)) / 65536 ∧
        (78125 * (u + 1)) % 65536 = 12589 - d := by
  have h := Nat.mod_add_div (78125 * (u + 1)) 65536
  have hr := Nat.mod_lt (78125 * (u + 1)) (by decide : 0 < 65536)
  omega

theorem hilbert_seven_restricted_floor (u w : ℕ) :
    (u % 4 ≠ 0 ∧ 65536 * w = 78125 * u + (24 - u % 4)) ↔
      w + 1 = (78125 * (u + 1)) / 65536 ∧
        12566 ≤ (78125 * (u + 1)) % 65536 ∧
        (78125 * (u + 1)) % 65536 ≤ 12568 := by
  constructor
  · rintro ⟨nonzero, step⟩
    have hr := Nat.mod_lt u (by decide : 0 < 4)
    have hd : 21 ≤ 24 - u % 4 ∧ 24 - u % 4 ≤ 23 := by omega
    obtain ⟨quotient, remainder⟩ := (hilbert_seven_floor_equivalence u w _ hd).mp step
    exact ⟨quotient, by omega, by omega⟩
  · rintro ⟨quotient, lo, hi⟩
    let d := 12589 - (78125 * (u + 1)) % 65536
    have hd : 21 ≤ d ∧ d ≤ 23 := by dsimp [d]; omega
    have reverseRemainder : (78125 * (u + 1)) % 65536 = 12589 - d := by
      dsimp [d]
      omega
    have step := (hilbert_seven_floor_equivalence u w d hd).mpr ⟨quotient, reverseRemainder⟩
    obtain ⟨nonzero, eq⟩ := hilbert_seven_offset_tracks_residue u w d hd step
    exact ⟨nonzero, by simpa only [eq] using step⟩

theorem hilbert_seven_original_seed_lower_bound (n : ℕ) (u d : ℕ → ℕ)
    (shift : n + 7 = 4 ^ 7 * u 0) (positive : 0 < u 0)
    (step : ∀ i < 7, 65536 * u (i + 1) = 78125 * u i + d i)
    (digits : ∀ i < 7, 21 ≤ d i ∧ d i ≤ 23) :
    91026764661237658433659094595125241 ≤ n := by
  have h := hilbert_seven_consecutive_prefix_lower_bound u d positive step digits
  norm_num [hilbertSevenMinimum] at shift h
  omega

theorem hilbert_seven_filter_zero_propagates (next error : ℤ)
    (step : 65536 * next = error) (low : -60000 ≤ error)
    (high : error ≤ 60000) : next = 0 := by
  omega

theorem hilbert_seven_filter_constants :
    (78125 : ℚ) / 65536 < 6 / 5 ∧
      ((3 : ℚ) / 5)^5 < 1 / 10 ∧
      (60000 : ℕ) * 60001 < 10^10 := by
  norm_num

theorem hilbert_seven_four_seed_step (a b c e a' b' c' e' da db dc de : ℤ)
    (ap₁ : a + c = 2 * b) (ap₂ : b + e = 2 * c)
    (ha : 65536 * a' = 78125 * a + da)
    (hb : 65536 * b' = 78125 * b + db)
    (hc : 65536 * c' = 78125 * c + dc)
    (he : 65536 * e' = 78125 * e + de)
    (ra : 21 ≤ da ∧ da ≤ 23) (rb : 21 ≤ db ∧ db ≤ 23)
    (rc : 21 ≤ dc ∧ dc ≤ 23) (re : 21 ≤ de ∧ de ≤ 23) :
    a' + c' = 2 * b' ∧ b' + e' = 2 * c' ∧
      da = db ∧ db = dc ∧ dc = de := by
  have eq₁ : 65536 * (a' + c' - 2 * b') = da + dc - 2 * db := by omega
  have eq₂ : 65536 * (b' + e' - 2 * c') = db + de - 2 * dc := by omega
  have zero₁ := hilbert_seven_filter_zero_propagates _ _ eq₁ (by omega) (by omega)
  have zero₂ := hilbert_seven_filter_zero_propagates _ _ eq₂ (by omega) (by omega)
  rw [zero₁, mul_zero] at eq₁
  rw [zero₂, mul_zero] at eq₂
  clear ap₁ ap₂ ha hb hc he
  omega

-- The induction tracks three gap invariants and uses nonlinear arithmetic normalization.
theorem hilbert_seven_four_seed_gap (u d : Fin 4 → ℕ → ℤ) (T : ℕ)
    (ap₁ : u 0 0 + u 2 0 = 2 * u 1 0) (ap₂ : u 1 0 + u 3 0 = 2 * u 2 0)
    (step : ∀ a i, i < T → 65536 * u a (i + 1) = 78125 * u a i + d a i)
    (digits : ∀ a i, i < T → 21 ≤ d a i ∧ d a i ≤ 23) :
    (65536 : ℤ)^T ∣ u 1 0 - u 0 0 := by
  have invariant : ∀ i ≤ T, u 0 i + u 2 i = 2 * u 1 i ∧
      u 1 i + u 3 i = 2 * u 2 i ∧
      (65536 : ℤ)^i * (u 1 i - u 0 i) = (78125 : ℤ)^i * (u 1 0 - u 0 0) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨ap₁, ap₂, by simp⟩
    | succ i ih =>
        intro bound
        have hlt : i < T := by omega
        obtain ⟨prev₁, prev₂, prevGap⟩ := ih (by omega)
        obtain ⟨next₁, next₂, same, _⟩ := hilbert_seven_four_seed_step
          (u 0 i) (u 1 i) (u 2 i) (u 3 i)
          (u 0 (i + 1)) (u 1 (i + 1)) (u 2 (i + 1)) (u 3 (i + 1))
          (d 0 i) (d 1 i) (d 2 i) (d 3 i) prev₁ prev₂
          (step 0 i hlt) (step 1 i hlt) (step 2 i hlt) (step 3 i hlt)
          (digits 0 i hlt) (digits 1 i hlt) (digits 2 i hlt) (digits 3 i hlt)
        refine ⟨next₁, next₂, ?_⟩
        have gap : 65536 * (u 1 (i + 1) - u 0 (i + 1)) = 78125 * (u 1 i - u 0 i) := by
          have h₀ := step 0 i hlt
          have h₁ := step 1 i hlt
          omega
        calc
          (65536 : ℤ)^(i + 1) * (u 1 (i + 1) - u 0 (i + 1)) =
              65536^i * (65536 * (u 1 (i + 1) - u 0 (i + 1))) := by
            rw [pow_succ, mul_assoc]
          _ = 78125 * (65536^i * (u 1 i - u 0 i)) := by rw [gap]; ac_rfl
          _ = 78125^(i + 1) * (u 1 0 - u 0 0) := by rw [prevGap, pow_succ]; ac_rfl
  have coprime : IsCoprime (65536 : ℤ) (78125 : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  have powers : IsCoprime ((65536 : ℤ)^T) ((78125 : ℤ)^T) :=
    coprime.pow_left.pow_right
  exact powers.dvd_of_dvd_mul_left ⟨u 1 T - u 0 T, (invariant T le_rfl).2.2.symm⟩

theorem hilbert_seven_translated_digit (u w d j : ℤ)
    (step : 65536 * w = 78125 * u + d)
    (digit : 21 ≤ d ∧ d ≤ 23) (index : 0 ≤ j ∧ j ≤ 6) :
    65536 * (w - j) = 78125 * (u - j) + (d + 12589 * j) ∧
      0 ≤ d + 12589 * j ∧ d + 12589 * j < 78125 := by
  omega

theorem hilbert_seven_pair_gap (u v u' v' d e : ℤ)
    (first : 65536 * u' = 78125 * u + d)
    (second : 65536 * v' = 78125 * v + e)
    (hd : 21 ≤ d ∧ d ≤ 23) (he : 21 ≤ e ∧ e ≤ 23) (order : u < v) :
    65536 * (v' - u') = 78125 * (v - u) + (e - d) ∧
      -2 ≤ e - d ∧ e - d ≤ 2 ∧ v - u < v' - u' ∧
      65536 * (v' - u' + 1) ≤ 78125 * (v - u + 1) := by
  have gap : 65536 * (v' - u') = 78125 * (v - u) + (e - d) := by omega
  clear first second
  omega

theorem hilbert_seven_pair_subset_constant : (30000 : ℕ) * 30001 < 10^9 := by
  decide

theorem hilbert_seven_constant_digit_forces_gap (u : ℕ → ℤ) (d : ℤ) (B : ℕ)
    (step : ∀ i < B, 65536 * u (i + 1) = 78125 * u i + d)
    (digit : 21 ≤ d ∧ d ≤ 23) : (65536 : ℤ)^B ∣ 12589 * u 0 + d := by
  let z (i : ℕ) : ℤ := 12589 * u i + d
  let w (j : Fin 4) (i : ℕ) : ℤ := u i + (j.val : ℤ) * z i
  have homogeneous (i : ℕ) (hi : i < B) : 65536 * z (i + 1) = 78125 * z i := by
    calc
      65536 * z (i + 1) = 12589 * (65536 * u (i + 1)) + 65536 * d := by
        dsimp [z]
        ring
      _ = 78125 * z i := by rw [step i hi]; dsimp [z]; ring
  have affineStep (j : Fin 4) (i : ℕ) (hi : i < B) :
      65536 * w j (i + 1) = 78125 * w j i + d := by
    calc
      65536 * w j (i + 1) = 65536 * u (i + 1) + (j.val : ℤ) * (65536 * z (i + 1)) := by
        dsimp [w]
        ring
      _ = 78125 * w j i + d := by rw [step i hi, homogeneous i hi]; dsimp [w]; ring
  have ap₁ : w 0 0 + w 2 0 = 2 * w 1 0 := by
    norm_num [w]; ring
  have ap₂ : w 1 0 + w 3 0 = 2 * w 2 0 := by
    norm_num [w]; ring
  have gap : w 1 0 - w 0 0 = 12589 * u 0 + d := by
    norm_num [w, z]
  rw [← gap]
  exact hilbert_seven_four_seed_gap w (fun _ _ => d) B ap₁ ap₂ affineStep
    (fun _ _ _ => digit)

theorem hilbert_seven_midpoint_step (a b c a' b' c' da db dc : ℤ)
    (midpoint : a + c = 2 * b)
    (ha : 65536 * a' = 78125 * a + da)
    (hb : 65536 * b' = 78125 * b + db)
    (hc : 65536 * c' = 78125 * c + dc)
    (ra : 21 ≤ da ∧ da ≤ 23) (rb : 21 ≤ db ∧ db ≤ 23)
    (rc : 21 ≤ dc ∧ dc ≤ 23) : a' + c' = 2 * b' := by
  have step : 65536 * (a' + c' - 2 * b') = da + dc - 2 * db := by omega
  have zero := hilbert_seven_filter_zero_propagates _ _ step (by omega) (by omega)
  omega

theorem hilbert_seven_three_shift_coefficient (j k : ℕ) (ordered : j < k) :
    (65536 : ℤ)^k + 78125^k - 2 * 78125^j * 65536^(k-j) ≠ 0 := by
  intro zero
  have divPow (n : ℕ) (positive : 0 < n) : (65536 : ℤ) ∣ (65536 : ℤ)^n := by
    cases n with
    | zero => omega
    | succ n => exact ⟨65536^n, by rw [pow_succ']⟩
  have first := divPow k (by omega)
  obtain ⟨s, hs⟩ := divPow (k-j) (by omega)
  have rest : (65536 : ℤ) ∣ 2 * (78125 : ℤ)^j * (65536 : ℤ)^(k-j) :=
    ⟨2 * 78125^j * s, by rw [hs]; ac_rfl⟩
  have sumDiv : (65536 : ℤ) ∣ (65536 : ℤ)^k + (78125 : ℤ)^k := by
    have equation : (65536 : ℤ)^k + 78125^k = 2 * 78125^j * 65536^(k-j) := by
      omega
    rw [equation]
    exact rest
  have last : (65536 : ℤ) ∣ (78125 : ℤ)^k := by
    simpa using dvd_sub sumDiv first
  have coprime : IsCoprime (65536 : ℤ) (78125 : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  have one : (65536 : ℤ) ∣ (1 : ℤ) :=
    (coprime.pow_right (n := k)).dvd_of_dvd_mul_left (by simpa using last)
  exact (by decide : ¬ (65536 : ℤ) ∣ (1 : ℤ)) one

theorem hilbert_seven_affine_digit_relation (a m b u v u' v' d e : ℤ)
    (first : 65536 * u' = 78125 * u + d)
    (second : 65536 * v' = 78125 * v + e)
    (affine : m * v = a * u + b) (affine' : m * v' = a * u' + b) :
    m * e = a * d - 12589 * b := by
  have hu : 65536 * u' - 78125 * u = d := by omega
  have hv : 65536 * v' - 78125 * v = e := by omega
  calc
    m * e = m * (65536 * v' - 78125 * v) := by rw [hv]
    _ = 65536 * (m * v') - 78125 * (m * v) := by ring
    _ = 65536 * (a * u' + b) - 78125 * (a * u + b) := by rw [affine, affine']
    _ = a * (65536 * u' - 78125 * u) - 12589 * b := by ring
    _ = a * d - 12589 * b := by rw [hu]

theorem hilbert_seven_affine_slope (a m r s : ℤ)
    (ha : 0 < a) (hm : 0 < m)
    (hr : -2 ≤ r ∧ r ≤ 2 ∧ r ≠ 0) (hs : -2 ≤ s ∧ s ≤ 2)
    (relation : a * r = m * s) : 2 * a = m ∨ a = m ∨ a = 2 * m := by
  have rcases' : r = -2 ∨ r = -1 ∨ r = 1 ∨ r = 2 := by omega
  have scases' : s = -2 ∨ s = -1 ∨ s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases rcases' with er | er | er | er <;>
    rcases scases' with es | es | es | es | es <;>
    subst r <;> subst s <;> omega

private theorem hilbert_seven_affine_reduce (k p q b u v d e : ℤ)
    (hk : 0 < k)
    (state : q * k * v = p * k * u + b)
    (correction : q * k * e = p * k * d - 12589 * b) :
    ∃ c : ℤ, b = k * c ∧ q * e = p * d - 12589 * c := by
  let c := q * v - p * u
  have hb : b = k * c := by
    calc
      b = q * k * v - p * k * u := by rw [state]; ring
      _ = k * c := by dsimp [c]; ring
  have equation : k * (q * e - p * d + 12589 * c) = 0 := by
    calc
      k * (q * e - p * d + 12589 * c) = q * k * e - (p * k * d - 12589 * b) := by
        rw [hb]
        ring
      _ = 0 := by rw [correction]; ring
  have zero := (mul_eq_zero.mp equation).resolve_left (ne_of_gt hk)
  exact ⟨c, hb, by omega⟩

private theorem hilbert_seven_small_intercept (c : ℤ)
    (bound : -25 ≤ 12589 * c ∧ 12589 * c ≤ 25) : c = 0 := by
  by_cases positive : 0 < c
  · omega
  · by_cases negative : c < 0 <;> omega

theorem hilbert_seven_affine_rigidity (a m b u v d e f g : ℤ)
    (ha : 0 < a) (hm : 0 < m)
    (state : m * v = a * u + b)
    (first : m * e = a * d - 12589 * b)
    (second : m * g = a * f - 12589 * b)
    (hd : 21 ≤ d ∧ d ≤ 23) (he : 21 ≤ e ∧ e ≤ 23)
    (hf : 21 ≤ f ∧ f ≤ 23) (hg : 21 ≤ g ∧ g ≤ 23) (distinct : d ≠ f) :
    a = m ∧ b = 0 := by
  have relation : a * (d - f) = m * (e - g) := by
    rw [mul_sub, mul_sub, first, second]
    ring
  rcases hilbert_seven_affine_slope a m (d - f) (e - g) ha hm
    (by omega) (by omega) relation with slope | slope | slope
  · subst m
    obtain ⟨c, _, equation⟩ := hilbert_seven_affine_reduce a 1 2 b u v d e ha
      (by simpa only [one_mul] using state) (by simpa only [one_mul] using first)
    norm_num at equation
    have zero := hilbert_seven_small_intercept c (by omega)
    rw [zero, mul_zero, sub_zero] at equation
    omega
  · subst a
    obtain ⟨c, hb, equation⟩ := hilbert_seven_affine_reduce m 1 1 b u v d e hm
      (by simpa only [one_mul] using state) (by simpa only [one_mul] using first)
    norm_num at equation
    have zero := hilbert_seven_small_intercept c (by omega)
    exact ⟨rfl, by simp [hb, zero]⟩
  · subst a
    obtain ⟨c, _, equation⟩ := hilbert_seven_affine_reduce m 2 1 b u v d e hm
      (by simpa only [one_mul] using state) (by simpa only [one_mul] using first)
    norm_num at equation
    have zero := hilbert_seven_small_intercept c (by omega)
    rw [zero, mul_zero, sub_zero] at equation
    omega

end Papers.manoharan_hilbert_affine_rigidity
