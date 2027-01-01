/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

/- Source paper attribution (adapted work):
Ilakkuvaselvi Manoharan, Arithmetic Progression Rigidity for Four Expanding
Collatz Blocks, version 1 (CC BY 4.0).
https://sci-layer.vercel.app/articles/collatz-four-block-progression-rigidity
OpenAI Codex assisted with development, the original Lean proof, and this port.
-/

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Arithmetic progressions in aligned expanding Collatz blocks

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA
ORCID: 0009-0008-8073-5416
-/

public section

namespace Papers.manoharan_collatz_four_block_progression_rigidity

/-- One shortcut Collatz step with the halving included on odd inputs. -/
def shortcut (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The four allowed first-five-step residue classes from the paper. -/
def allowed (n : ℕ) : Prop :=
  n % 32 = 7 ∨ n % 32 = 9 ∨ n % 32 = 15 ∨ n % 32 = 27

/-- Five consecutive shortcut Collatz steps. -/
def block (n : ℕ) : ℕ := shortcut^[5] n

/-- Whether each of the stated number of aligned blocks is allowed. -/
def survives : ℕ → ℕ → Prop
  | 0, _ => True
  | k + 1, n => allowed n ∧ survives k (block n)

private def multiplier : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => multiplier k (shortcut n) * (if n % 2 = 0 then 1 else 3)

private theorem shortcut_lift (n q : ℕ) :
    shortcut (n + 2 * q) = shortcut n + (if n % 2 = 0 then 1 else 3) * q := by
  unfold shortcut
  rw [show (n + 2 * q) % 2 = n % 2 by omega]
  split <;> omega


/-- List the shortcut parities from the starting state in chronological order. -/
def parityWord (n : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => decide (n % 2 = 1) :: parityWord (shortcut n) k

private theorem parityWord_lift (k n q : ℕ) :
    parityWord (n + 2 ^ k * q) k = parityWord n k := by
  induction k generalizing n q with
  | zero => rfl
  | succ k ih =>
    rw [show 2 ^ (k + 1) * q = 2 * (2 ^ k * q) by rw [pow_succ]; ac_rfl]
    simp only [parityWord]
    rw [show (n + 2 * (2 ^ k * q)) % 2 = n % 2 by omega, shortcut_lift,
      Nat.mul_left_comm (if n % 2 = 0 then 1 else 3), ih]

/-- The allowed residues are exactly the starts with one of the four specified parity words. -/
theorem allowed_iff_parityWord (n : ℕ) :
    allowed n ↔ parityWord n 5 ∈
      [[true, true, true, true, false], [true, true, true, false, true],
       [true, true, false, true, true], [true, false, true, true, true]] := by
  have hn : n = n % 32 + 2 ^ 5 * (n / 32) := by omega
  have hword := parityWord_lift 5 (n % 32) (n / 32)
  rw [← hn] at hword
  have htable : ∀ r : Fin 32,
      ((r : ℕ) = 7 ∨ (r : ℕ) = 9 ∨ (r : ℕ) = 15 ∨ (r : ℕ) = 27) ↔
        parityWord (r : ℕ) 5 ∈
          [[true, true, true, true, false], [true, true, true, false, true],
           [true, true, false, true, true], [true, false, true, true, true]] := by
    decide
  rw [hword]
  exact htable ⟨n % 32, Nat.mod_lt _ (by decide)⟩

private theorem iterate_lift (k n q : ℕ) :
    shortcut^[k] (n + 2 ^ k * q) = shortcut^[k] n + multiplier k n * q := by
  induction k generalizing n q with
  | zero => simp [multiplier]
  | succ k ih =>
    rw [show 2 ^ (k + 1) * q = 2 * (2 ^ k * q) by rw [pow_succ]; ac_rfl]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, shortcut_lift,
      Nat.mul_left_comm (if n % 2 = 0 then 1 else 3), ih]
    simp only [multiplier, Nat.mul_assoc]

private theorem block_formula (n : ℕ) (h : allowed n) :
    block n = 81 * (n / 32) + block (n % 32) := by
  have hn : n = n % 32 + 2 ^ 5 * (n / 32) := by omega
  have hm : multiplier 5 (n % 32) = 81 := by
    rcases h with h | h | h | h <;> rw [h] <;> decide
  conv_lhs => rw [hn]
  rw [block, iterate_lift, hm, Nat.add_comm]
  rfl

private theorem block_values :
    block 7 = 20 ∧ block 9 = 26 ∧ block 15 = 40 ∧ block 27 = 71 := by decide

private theorem allowed_odd (n : ℕ) (h : allowed n) : n % 2 = 1 := by
  unfold allowed at h
  omega

private theorem lifted_residues (n : ℕ) (h : allowed n) (hnext : (block n) % 2 = 1) :
    n % 64 = 27 ∨ n % 64 = 39 ∨ n % 64 = 41 ∨ n % 64 = 47 := by
  have hf := block_formula n h
  rcases block_values with ⟨h7, h9, h15, h27⟩
  rcases h with h | h | h | h <;> simp only [h, h7, h9, h15, h27] at hf <;> omega

private theorem final_gap (a d : ℕ) (ha : allowed a) (hb : allowed (a + d))
    (hc : allowed (a + 2 * d)) : 4 ∣ d := by
  unfold allowed at *
  omega


/-- Surviving a second block forces all three starts in the progression
to have the same residue modulo 64. -/
theorem midpoint_residues_mod_64 (a d : ℕ) (ha : survives 2 a)
    (hb : survives 2 (a + d)) (hc : survives 2 (a + 2 * d)) :
    (a + d) % 64 = a % 64 ∧ (a + 2 * d) % 64 = a % 64 := by
  have ha64 := lifted_residues a ha.1 (allowed_odd _ ha.2.1)
  have hb64 := lifted_residues _ hb.1 (allowed_odd _ hb.2.1)
  have hc64 := lifted_residues _ hc.1 (allowed_odd _ hc.2.1)
  omega

/-- After one block, the progression gap 32 times q becomes 81 times q. -/
theorem midpoint_propagates (a d : ℕ) (ha : survives 2 a)
    (hb : survives 2 (a + d)) (hc : survives 2 (a + 2 * d)) :
    ∃ q : ℕ, d = 32 * q ∧
      block (a + d) = block a + 81 * q ∧
      block (a + 2 * d) = block a + 2 * (81 * q) := by
  have ⟨hab64, hac64⟩ := midpoint_residues_mod_64 a d ha hb hc
  have hd : d % 32 = 0 := by omega
  have hab : (a + d) % 32 = a % 32 := by omega
  have hac : (a + 2 * d) % 32 = a % 32 := by omega
  have hfa := block_formula a ha.1
  have hfb := block_formula (a + d) hb.1
  have hfc := block_formula (a + 2 * d) hc.1
  rw [hab] at hfb
  rw [hac] at hfc
  exact ⟨d / 32, by omega, by omega, by omega⟩


/-- With b + 1 surviving blocks, the gap is 32 to the power b times a
factor whose residue modulo 32 is 0, 12, or 20. -/
theorem surviving_progression_normalized_gap (b a d : ℕ) (ha : survives (b + 1) a)
    (hb : survives (b + 1) (a + d)) (hc : survives (b + 1) (a + 2 * d)) :
    ∃ q : ℕ, d = 32 ^ b * q ∧ (q % 32 = 0 ∨ q % 32 = 12 ∨ q % 32 = 20) := by
  induction b generalizing a d with
  | zero =>
    refine ⟨d, by simp, ?_⟩
    have ha0 := ha.1
    have hb0 := hb.1
    have hc0 := hc.1
    unfold allowed at ha0 hb0 hc0
    omega
  | succ b ih =>
    obtain ⟨q, hq, hmiddle, hright⟩ := midpoint_propagates a d
      ⟨ha.1, ha.2.1, trivial⟩ ⟨hb.1, hb.2.1, trivial⟩ ⟨hc.1, hc.2.1, trivial⟩
    obtain ⟨j, hj, hjResidue⟩ := ih (block a) (81 * q) ha.2
      (hmiddle ▸ hb.2) (hright ▸ hc.2)
    have hcop : Nat.Coprime (32 ^ b) 81 := (by decide : Nat.Coprime 32 81).pow_left b
    have hdvd : 32 ^ b ∣ 81 * q := ⟨j, hj⟩
    obtain ⟨r, hr⟩ := hcop.dvd_of_dvd_mul_left hdvd
    have hmul : 32 ^ b * (81 * r) = 32 ^ b * j := by
      calc
        32 ^ b * (81 * r) = 81 * q := by rw [hr]; ac_rfl
        _ = 32 ^ b * j := hj
    have hfactor : 81 * r = j :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 32)) hmul
    refine ⟨r, ?_, ?_⟩
    · rw [hq, hr, pow_succ]
      ac_rfl
    · rw [← hfactor] at hjResidue
      omega

/-- In the paper's normalization, the quotient of the gap by 32 to the power b
has one of the three exact residue classes. -/
theorem surviving_progression_gap_quotient (b a d : ℕ) (ha : survives (b + 1) a)
    (hb : survives (b + 1) (a + d)) (hc : survives (b + 1) (a + 2 * d)) :
    32 ^ b ∣ d ∧ (d / 32 ^ b % 32 = 0 ∨ d / 32 ^ b % 32 = 12 ∨ d / 32 ^ b % 32 = 20) := by
  obtain ⟨q, hq, hclasses⟩ := surviving_progression_normalized_gap b a d ha hb hc
  refine ⟨⟨q, hq⟩, ?_⟩
  rw [hq, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 32))]
  exact hclasses

/-- The three starting points force divisibility of the gap by 4 times 32 to
the power of the number of blocks before the final block. -/
theorem surviving_progression_gap (b a d : ℕ) (ha : survives (b + 1) a)
    (hb : survives (b + 1) (a + d)) (hc : survives (b + 1) (a + 2 * d)) :
    4 * 32 ^ b ∣ d := by
  induction b generalizing a d with
  | zero => simpa using final_gap a d ha.1 hb.1 hc.1
  | succ b ih =>
    obtain ⟨q, hq, hmiddle, hright⟩ := midpoint_propagates a d
      ⟨ha.1, ha.2.1, trivial⟩ ⟨hb.1, hb.2.1, trivial⟩ ⟨hc.1, hc.2.1, trivial⟩
    have hgap : 4 * 32 ^ b ∣ 81 * q :=
      ih (block a) (81 * q) ha.2 (hmiddle ▸ hb.2) (hright ▸ hc.2)
    have hcop : Nat.Coprime (4 * 32 ^ b) 81 :=
      (by decide : Nat.Coprime 4 81).mul_left
        ((by decide : Nat.Coprime 32 81).pow_left b)
    obtain ⟨z, hz⟩ := hcop.dvd_of_dvd_mul_left hgap
    refine ⟨z, ?_⟩
    rw [hq, hz, pow_succ]
    ac_rfl

/-- Three equally spaced starts with a positive gap cannot survive every depth. -/
theorem no_infinite_surviving_progression (a d : ℕ) (hd : 0 < d)
    (ha : ∀ b, survives b a) (hb : ∀ b, survives b (a + d))
    (hc : ∀ b, survives b (a + 2 * d)) : False := by
  have hpow : ∀ b : ℕ, b + 1 ≤ 32 ^ b := by
    intro b
    induction b with
    | zero => decide
    | succ b ih => rw [pow_succ]; omega
  have hdiv := surviving_progression_gap d a d (ha (d + 1)) (hb (d + 1)) (hc (d + 1))
  have hle := Nat.le_of_dvd hd hdiv
  have hbound := hpow d
  omega



/-- The paper's all-depth corollary in its equality form. -/
theorem infinite_surviving_progression_gap_zero (a d : ℕ)
    (ha : ∀ b, survives b a) (hb : ∀ b, survives b (a + d))
    (hc : ∀ b, survives b (a + 2 * d)) : d = 0 := by
  by_cases h : d = 0
  · exact h
  · exact (no_infinite_surviving_progression a d (by omega) ha hb hc).elim

/-- At the base depth the two nonconstant gap classes are witnessed. -/
example : (survives 1 15 ∧ survives 1 27 ∧ survives 1 39) ∧
    (survives 1 7 ∧ survives 1 27 ∧ survives 1 47) := by
  simp [survives, allowed]

end Papers.manoharan_collatz_four_block_progression_rigidity
