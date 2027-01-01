/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

/- Source paper attribution (adapted work):
Ilakkuvaselvi Manoharan, A Shorter Lean Proof of Syracuse Inverse-Word Source
Injection, version 1 (CC BY 4.0).
https://sci-layer.vercel.app/articles/syracuse-inverse-word-source-injection
@Twalways supplied the registered target and the original complete H2 proof.
https://github.com/lefttosolve2/open-math-agents/pull/145708
GitHub records @1-13rm0d as the opener of the PR that accepted that proof.
https://github.com/lefttosolve2/open-math-agents/pull/265230
Ilakkuvaselvi Manoharan authored the shorter proof.
https://github.com/lefttosolve2/open-math-agents/pull/291789
OpenAI Codex assisted with proof organization and this Lean port.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-!
# Finite Syracuse inverse-source injection

The affine word equation certifies an odd-to-odd chain. Nonperiodicity
ensures unique words per source, allowing exact transfer of finite weight.
-/

public section

open scoped BigOperators

namespace Papers.manoharan_syracuse_inverse_word_source_injection

/-- The integer offset of an affine Syracuse word in forward order. -/
def offset (w : List ℕ) : ℕ :=
  (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2

private lemma coeff (w : List ℕ) :
    (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).1 =
      3 ^ w.length := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ', ih]

private lemma offset_cons (e : ℕ) (w : List ℕ) :
    offset (e :: w) = 3 ^ w.length + 2 ^ e * offset w := by
  unfold offset
  rw [List.foldr_cons]
  simp only [coeff]

/-- An odd-to-odd Syracuse chain with the specified successive step labels. -/
def Chain : List ℕ → ℕ → ℕ → Prop
  | [], x, M => x = M
  | e :: w, x, M =>
    ∃ y, 1 ≤ e ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ 3 * x + 1 = 2 ^ e * y ∧ Chain w y M

private lemma normalized (e : ℕ) (w : List ℕ) (x M : ℕ) :
    (3 ^ (e :: w).length * x + offset (e :: w) = 2 ^ (e :: w).sum * M) ↔
      (3 ^ w.length * (3 * x + 1) + 2 ^ e * offset w = 2 ^ e * (2 ^ w.sum * M)) := by
  rw [offset_cons, List.length_cons, pow_succ', List.sum_cons, pow_add, mul_assoc]
  constructor <;> intro h <;> nlinarith only [h]

/-- An affine endpoint identity for an odd destination certifies the corresponding chain. -/
lemma equation_to_chain {M : ℕ} (hM : M % 2 = 1) :
    ∀ (w : List ℕ) (x : ℕ), (∀ e ∈ w, 1 ≤ e) →
      3 ^ w.length * x + offset w = 2 ^ w.sum * M →
      x % 2 = 1 ∧ Chain w x M := by
  intro w
  induction w with
  | nil =>
    intro x _ h
    have hEq : x = M := by simpa [offset] using h
    subst x
    exact ⟨hM, rfl⟩
  | cons e w ih =>
    intro x hw h
    have he : 1 ≤ e := hw e (by simp)
    have hEq := (normalized e w x M).mp h
    have hd : 2 ^ e ∣ 3 ^ w.length * (3 * x + 1) := by
      have hsub :
          3 ^ w.length * (3 * x + 1) =
            2 ^ e * (2 ^ w.sum * M) - 2 ^ e * offset w := by omega
      rw [hsub]
      exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    have hp : Nat.Coprime (2 ^ e) (3 ^ w.length) :=
      (show Nat.Coprime 2 3 by decide).pow e w.length
    have hDiv : 2 ^ e ∣ 3 * x + 1 := hp.dvd_of_dvd_mul_left hd
    obtain ⟨y, hy⟩ := hDiv
    have hx : x % 2 = 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
      rw [pow_succ] at hy
      have hEven : (3 * x + 1) % 2 = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        refine ⟨2 ^ k * y, ?_⟩
        rw [hy]
        ring
      omega
    have hTailEq : 3 ^ w.length * y + offset w = 2 ^ w.sum * M := by
      have hmul :
          2 ^ e * (3 ^ w.length * y + offset w) = 2 ^ e * (2 ^ w.sum * M) := by
        rw [hy] at hEq
        convert hEq using 1
        ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    obtain ⟨hyodd, hc⟩ := ih y (fun a ha => hw a (by simp [ha])) hTailEq
    exact ⟨hx, y, he, hx, hyodd, hy, hc⟩

/-- A valid labelled chain has the corresponding affine endpoint identity. -/
lemma chain_to_equation {M : ℕ} :
    ∀ (w : List ℕ) (x : ℕ), Chain w x M →
      (∀ e ∈ w, 1 ≤ e) ∧ 3 ^ w.length * x + offset w = 2 ^ w.sum * M := by
  intro w
  induction w with
  | nil =>
    intro x h
    change x = M at h
    subst x
    simp [offset]
  | cons e w ih =>
    intro x h
    obtain ⟨y, he, _, _, hxy, htail⟩ := h
    obtain ⟨hpos, heq⟩ := ih y htail
    refine ⟨?_, (normalized e w x M).mpr ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact he
      · exact hpos a ha
    · rw [hxy, ← heq]
      ring

/-- The positive halving label of a step to an odd quotient is unique. -/
lemma label_unique {e f y z : ℕ}
    (heq : 2 ^ e * y = 2 ^ f * z) (hy : y % 2 = 1) (hz : z % 2 = 1) : e = f := by
  wlog hle : e ≤ f generalizing e f y z
  · exact (this heq.symm hz hy (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, mul_assoc] at heq
  have hq : y = 2 ^ k * z := Nat.eq_of_mul_eq_mul_left (by positivity) heq
  cases k with
  | zero => omega
  | succ k =>
    have hEven : y % 2 = 0 := by
      rw [hq, pow_succ']
      apply Nat.mod_eq_zero_of_dvd
      exact ⟨2 ^ k * z, by ring⟩
    omega

/-- Two chains from a common source to a nonperiodic target have the same word. -/
lemma chain_unique {M : ℕ}
    (hNonperiod : ∀ w : List ℕ, w ≠ [] → (∀ e ∈ w, 1 ≤ e) →
      3 ^ w.length * M + offset w ≠ 2 ^ w.sum * M) :
    ∀ (w v : List ℕ) (x : ℕ), Chain w x M → Chain v x M → w = v := by
  have hnil : ∀ w, Chain w M M → w = [] := by
    intro w hw
    by_contra hne
    obtain ⟨hpos, heq⟩ := chain_to_equation w M hw
    exact hNonperiod w hne hpos heq
  intro w
  induction w with
  | nil =>
    intro v x h1 h2
    change x = M at h1
    subst x
    exact (hnil v h2).symm
  | cons e w ih =>
    intro v x h1 h2
    cases v with
    | nil =>
      change x = M at h2
      subst x
      exact hnil (e :: w) h1
    | cons f v =>
      obtain ⟨y, _, _, hy, hxy, ht⟩ := h1
      obtain ⟨z, _, _, hz, hxz, ht'⟩ := h2
      have he : e = f := label_unique (hxy.symm.trans hxz) hy hz
      subst f
      have hz' : y = z := Nat.eq_of_mul_eq_mul_left (by positivity) (hxy.symm.trans hxz)
      subst z
      simp only [List.cons.injEq, true_and]
      exact ih v y ht ht'

/-- One registered replay step, with a flag recording success. -/
def replay (acc : ℕ × Bool) (e : ℕ) : ℕ × Bool :=
  if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
  then ((3 * acc.1 + 1) / 2 ^ e, true)
  else (0, false)

/-- A valid labelled chain succeeds under the registered replay rule. -/
lemma chain_replay {M : ℕ} : ∀ (w : List ℕ) (x : ℕ),
    Chain w x M → w.foldl replay (x, true) = (M, true) := by
  intro w
  induction w with
  | nil =>
    intro x h
    change x = M at h
    subst x
    rfl
  | cons e w ih =>
    intro x h
    obtain ⟨y, he, hx, _, hxy, htail⟩ := h
    have hd : 2 ^ e ∣ 3 * x + 1 := ⟨y, hxy⟩
    have hquot : (3 * x + 1) / 2 ^ e = y := by
      rw [hxy, Nat.mul_comm]
      exact Nat.mul_div_cancel y (by positivity)
    simpa [replay, hx, he, hd, hquot] using ih y htail

/-- The rational weight of a word, three to its length divided by two to its exponent sum. -/
def weight (w : List ℕ) : ℚ :=
  ((3 ^ w.length : ℕ) : ℚ) / ((2 ^ w.sum : ℕ) : ℚ)

/-- Admissible finite words have distinct replayable sources in the window,
with exact rational weight preservation under the inverse word assignment. -/
theorem admissibleSourceFamily (M j W : ℕ) (F : Finset (List ℕ)) (hM : M % 2 = 1)
    (hN : ∀ u : List ℕ, u ≠ [] → (∀ e ∈ u, 1 ≤ e) →
      3 ^ u.length * M + offset u ≠ 2 ^ u.sum * M)
    (hp : ∀ w ∈ F, (∀ e ∈ w, 1 ≤ e) ∧
      3 ^ w.length * 2 ^ (j - W) + offset w ≤ 2 ^ w.sum * M ∧
      2 ^ w.sum * M < 3 ^ w.length * 2 ^ j + offset w ∧
      3 ^ w.length ∣ (2 ^ w.sum * M - offset w)) :
    ∃ (S : Finset ℕ) (w : ℕ → List ℕ),
      (∀ m ∈ S, 2 ^ (j - W) ≤ m ∧ m < 2 ^ j ∧
        (w m).foldl replay (m, true) = (M, true)) ∧
      (∑ m ∈ S, weight (w m)) = ∑ v ∈ F, weight v := by
  classical
  let source := fun w : List ℕ => (2 ^ w.sum * M - offset w) / 3 ^ w.length
  have cert : ∀ w ∈ F,
      2 ^ (j - W) ≤ source w ∧ source w < 2 ^ j ∧ Chain w (source w) M := by
    intro w hw
    obtain ⟨hpos, hLo, hHi, hDiv⟩ := hp w hw
    change 3 ^ w.length * 2 ^ (j - W) + offset w ≤ 2 ^ w.sum * M at hLo
    change 2 ^ w.sum * M < 3 ^ w.length * 2 ^ j + offset w at hHi
    change 3 ^ w.length ∣ (2 ^ w.sum * M - offset w) at hDiv
    have hSourceEq : 3 ^ w.length * source w + offset w = 2 ^ w.sum * M := by
      dsimp [source]
      rw [Nat.mul_div_cancel' hDiv, Nat.sub_add_cancel (by omega)]
    have hPow : 0 < (3 : ℕ) ^ w.length := by positivity
    refine ⟨?_, ?_, (equation_to_chain hM w (source w) hpos hSourceEq).2⟩
    · by_contra! hb
      have := Nat.mul_lt_mul_of_pos_left hb hPow
      omega
    · by_contra! hb
      have := Nat.mul_le_mul_left ((3 : ℕ) ^ w.length) hb
      omega
  have hInjective : Set.InjOn source (↑F : Set (List ℕ)) := by
    intro w hw v hv he
    have hvChain := (cert v hv).2.2
    rw [← he] at hvChain
    exact chain_unique hN w v (source w) (cert w hw).2.2 hvChain
  let witness := fun m : ℕ =>
    if h : ∃ w ∈ F, source w = m then Classical.choose h else []
  have witness_spec : ∀ w ∈ F, witness (source w) = w := by
    intro w hw
    have hex : ∃ v ∈ F, source v = source w := ⟨w, hw, rfl⟩
    simp only [witness, dite_eq_left hex]
    obtain ⟨hmem, hSource⟩ := Classical.choose_spec hex
    exact hInjective hmem hw hSource
  refine ⟨F.image source, witness, ?_, ?_⟩
  · intro m hm
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    have hc := cert w hw
    rw [witness_spec w hw]
    exact ⟨hc.1, hc.2.1, chain_replay w (source w) hc.2.2⟩
  · rw [Finset.sum_image (fun w hw v hv h => hInjective hw hv h)]
    apply Finset.sum_congr rfl
    intro w hw
    rw [witness_spec w hw]

/-- The exact registered Syracuse inverse-source injection hypothesis from Left to Solve. -/
@[expose] def SourceInjection : Prop :=
  ∀ (M j W c : ℕ) (F : Finset (List ℕ)),
    0 < M → M % 2 = 1 → 1 ≤ W → W ≤ j → 0 < c →
    (∀ u : List ℕ, u ≠ [] → (∀ e ∈ u, 1 ≤ e) →
      3 ^ u.length * M +
        (u.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2 ≠
        2 ^ u.sum * M) →
    (∀ w ∈ F, (∀ e ∈ w, 1 ≤ e) ∧
      3 ^ w.length * 2 ^ (j - W) +
        (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2 ≤
      2 ^ w.sum * M ∧
      2 ^ w.sum * M < 3 ^ w.length * 2 ^ j +
        (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2 ∧
      3 ^ w.length ∣
        (2 ^ w.sum * M -
          (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2)) →
    (1 : ℚ) ≤ (c : ℚ) *
      ∑ w ∈ F, ((3 ^ w.length : ℕ) : ℚ) / ((2 ^ w.sum : ℕ) : ℚ) →
    ∃ (S : Finset ℕ) (w : ℕ → List ℕ),
      (∀ m ∈ S, 2 ^ (j - W) ≤ m ∧ m < 2 ^ j ∧
        (w m).foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
          if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
          then ((3 * acc.1 + 1) / 2 ^ e, true)
          else (0, false)) (m, true) = (M, true)) ∧
      (1 : ℚ) ≤ (c : ℚ) *
        ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)

/-- The shorter proof of the registered implication, including its rational weight threshold. -/
theorem exactH2 : SourceInjection := by
  intro M j W c F _ hM _ _ _ hN hp hW
  obtain ⟨S, w, hReplay, hSum⟩ := admissibleSourceFamily M j W F hM hN hp
  refine ⟨S, w, hReplay, ?_⟩
  change (1 : ℚ) ≤ (c : ℚ) * ∑ m ∈ S, weight (w m)
  rw [hSum]
  exact hW

/-- Two different exponents replay from distinct predecessors to the same destination. -/
example : [3].foldl replay (13, true) = (5, true) ∧
    [5].foldl replay (53, true) = (5, true) := by
  decide

end Papers.manoharan_syracuse_inverse_word_source_injection
