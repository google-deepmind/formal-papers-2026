/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsFlow
public import Papers.arxiv_2608_30945.RAM.Bridge.Instances
public import Papers.arxiv_2608_30945.RAM.Bridge.SplitCostCore
public import Papers.arxiv_2608_30945.RAM.Lib.NumDefs
public import Papers.arxiv_2608_30945.Statement.AlmostLinearFlow

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_30945.RAM.Call.Oracle
import Papers.arxiv_2608_30945.Statement.RunningTime

/-!
# Bit-length, encoding-size, and flow-size bounds for `splitCostFlowInstance`

Building on `RAM/Bridge/SplitCostCore.lean` and `RAM/Bridge/AsymptoticsFlow.lean`, this file
proves the general bit-length, limb-width, encoding-size, word-size, and `SplitCostFlowSize`
bounds for `splitCostFlowInstance`:

* `splitCostFlowSize_of_netValid`: `SplitCostFlowSize` witness under `SplitCostNetValid`.
* `splitCostFlowInstance_bitLength_ge`, `lt_two_pow_limbWidth_splitCost`: every cost `≤ n` fits in
  a single base-`2 ^ I.limbWidth` limb (`numDigits I.limbWidth c ≤ 1`).
* `splitCostFlowInstance_bitLength_le`, `splitCostFlowInstance_encode_length_le`,
  `splitCostFlowInstance_encode_length_le_numBits`: explicit bit-length and encoding-length bounds
  showing `I.encode.length = O((I.m + n + 1) * numBits W)`.
* `instance_encode_length_le_bitLength`, `instance_encode_foldr_max_le`,
  `instance_encode_size_le`, `instance_wordSize_le`: general `MinCostFlow.Instance` encoding and
  word-size bounds in terms of `I.bitLength`.

Specializations to `SplitCostInput` and `Algorithm.GLWState` live in
`Papers.arxiv_2608_30945.RAM.SplitCost.InputMath`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open MinCostFlow Lib Finset

/-! ## General arithmetic and list helpers -/

/-- Monotonicity of `numBits`. -/
theorem numBits_mono {a b : ℕ} (h : a ≤ b) : numBits a ≤ numBits b := by
  unfold numBits
  have := Nat.log_mono_right (b := 2) h
  omega

/-- `numBits` is always at least `1`. -/
theorem one_le_numBits (a : ℕ) : 1 ≤ numBits a := by
  unfold numBits
  omega

/-- `intBits` is always at least `2`. -/
theorem two_le_intBits (z : ℤ) : 2 ≤ intBits z := by
  unfold intBits
  omega

/-- Monotonicity of `intBits` in the absolute value. -/
theorem intBits_mono {z₁ z₂ : ℤ} (h : z₁.natAbs ≤ z₂.natAbs) : intBits z₁ ≤ intBits z₂ := by
  unfold intBits
  have := Nat.log_mono_right (b := 2) h
  omega

/-- `numBits` of a product is at most the sum of `numBits` of the factors. -/
theorem numBits_mul_le (a b : ℕ) : numBits (a * b) ≤ numBits a + numBits b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_mul, numBits, Nat.log_zero_right]; omega
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [mul_zero, numBits, Nat.log_zero_right]; omega
  have ha_lt : a < 2 ^ numBits a := Nat.lt_pow_succ_log_self (by decide) a
  have hb_lt : b < 2 ^ numBits b := Nat.lt_pow_succ_log_self (by decide) b
  have hmul : a * b < 2 ^ (numBits a + numBits b) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt
  have hlog : Nat.log 2 (a * b) < numBits a + numBits b :=
    Nat.log_lt_of_lt_pow (Nat.mul_ne_zero ha hb) hmul
  unfold numBits at hlog ⊢
  omega

/-- A number with `x < 2 ^ ℓ` has at most one base-`2 ^ ℓ` digit. -/
theorem numDigits_le_one_of_lt_two_pow {ℓ x : ℕ} (h : x < 2 ^ ℓ) : numDigits ℓ x ≤ 1 := by
  have h1 : x < (2 ^ ℓ) ^ 1 := by simpa only [pow_one] using h
  exact numDigits_le_of_lt_pow h1

/-- For `1 ≤ ℓ`, `numDigits ℓ x ≤ numBits x`. -/
theorem numDigits_le_numBits {ℓ x : ℕ} (hℓ : 1 ≤ ℓ) : numDigits ℓ x ≤ numBits x := by
  have hlt : x < 2 ^ numBits x := Nat.lt_pow_succ_log_self (by decide) x
  have hpow : 2 ^ numBits x ≤ (2 ^ ℓ) ^ numBits x := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hℓ)
  exact numDigits_le_of_lt_pow (hlt.trans_le hpow)

/-- For `1 ≤ ℓ`, `numBits x ≤ ℓ * (encodeNum ℓ x).length`. -/
theorem numBits_le_mul_encodeNum_length {ℓ x : ℕ} (hℓ : 1 ≤ ℓ) :
    numBits x ≤ ℓ * (encodeNum ℓ x).length := by
  rw [encodeNum_length]
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [numBits, Nat.log_zero_right, numDigits_zero, add_zero]
    have hmul : 1 * 2 ≤ ℓ * 2 := Nat.mul_le_mul_right 2 hℓ
    omega
  · have hlt : x < (2 ^ ℓ) ^ numDigits ℓ x := lt_base_pow_numDigits hℓ
    rw [← Nat.pow_mul] at hlt
    have hlog : Nat.log 2 x < ℓ * numDigits ℓ x := Nat.log_lt_of_lt_pow hx hlt
    unfold numBits
    rw [Nat.mul_add]
    omega

/-- Every element of a list of natural numbers is at most `l.foldr max 0`. -/
theorem mem_le_foldr_max {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

/-- Summing a function bounded by `B` over a list `l` yields at most `l.length * B`. -/
theorem sum_map_le_mul {α : Type*} (f : α → ℕ) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, zero_mul, le_refl]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

/-- Lower-bounding a mapped sum by `c * l.length`. -/
theorem mul_le_sum_map {α : Type*} (f : α → ℕ) (l : List α) (c : ℕ)
    (h : ∀ a ∈ l, c ≤ f a) : c * l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp only [List.length_nil, mul_zero, List.map_nil, List.sum_nil, le_refl]
  | cons a t ih =>
    simp only [List.length_cons, Nat.mul_add, mul_one, List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

/-- Bounding a mapped sum by `C * (l.flatMap g).length`. -/
theorem sum_map_le_mul_length_flatMap {α β : Type*} (f : α → ℕ) (g : α → List β) (C : ℕ)
    (l : List α) (h : ∀ a ∈ l, f a ≤ C * (g a).length) :
    (l.map f).sum ≤ C * (l.flatMap g).length := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.flatMap_nil, List.length_nil, mul_zero, le_refl]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Nat.mul_add]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

/-- Sum of `ls.map (fun l => (l.map f).sum)` equals `(ls.flatten.map f).sum`. -/
theorem sum_map_sum_eq_sum_flatten {α : Type*} (f : α → ℕ) (ls : List (List α)) :
    (ls.map fun l => (l.map f).sum).sum = (ls.flatten.map f).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append, ih]

/-- Helper: `(t + 1) ^ 2 ≤ 2 ^ t` for `6 ≤ t`. -/
private theorem sq_succ_le_two_pow {t : ℕ} (ht : 6 ≤ t) : (t + 1) ^ 2 ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk : 6 ≤ k
    · have hih := ih hk
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      nlinarith
    · have hk5 : k = 5 := by omega
      subst hk5
      decide

/-- Self-referential log bound: if `a ≤ (Nat.log 2 a + 1) * L` and `3 ≤ L`, then `a ≤ 2 * L ^ 2`. -/
theorem le_two_mul_sq_of_le_log_mul {a L : ℕ} (hL : 3 ≤ L) (ha : a ≤ (Nat.log 2 a + 1) * L) :
    a ≤ 2 * L ^ 2 := by
  set t := Nat.log 2 a with ht_def
  by_cases ht : 6 ≤ t
  · have hsq : (t + 1) ^ 2 ≤ 2 ^ t := sq_succ_le_two_pow ht
    have ha_ne : a ≠ 0 := by
      intro h0
      have ht0 : t = 0 := by rw [ht_def, h0, Nat.log_zero_right]
      omega
    have hpow : 2 ^ t ≤ a := Nat.pow_log_le_self 2 ha_ne
    have htl : t + 1 ≤ L := by nlinarith
    nlinarith
  · nlinarith

/-- Helper: length of a duplicate-free subset of a list is at most the list's length. -/
private theorem length_le_of_nodup_subset {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  have hfin : l₁.toFinset ⊆ l₂.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  calc l₁.length = l₁.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ l₂.toFinset.card := Finset.card_le_card hfin
    _ ≤ l₂.length := List.toFinset_card_le l₂

/-- Length of a duplicate-free list with elements `< n` is at most `n`. -/
theorem length_le_of_nodup_lt {l : List ℕ} {n : ℕ} (hnd : l.Nodup)
    (hlt : ∀ x ∈ l, x < n) : l.length ≤ n := by
  have hfin : l.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hfin
    _ = n := Finset.card_range n

/-! ## `SplitCostFlowSize`, bit-length, and encoding bounds for `splitCostFlowInstance` -/

/-- `SplitCostFlowSize` witness for any `splitCostFlowInstance` meeting `SplitCostNetValid`,
with weights bounded by `wMax` and costs on essential pairs bounded by `n`. -/
theorem splitCostFlowSize_of_netValid {n wMax : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    (hv : SplitCostNetValid n ps ts caps ess)
    (hw : ∀ v ∈ ps, weight v ≤ wMax)
    (hcrt : ∀ v ∈ ps, ∀ t ∈ ess v, crt v t ≤ n) :
    SplitCostFlowSize (splitCostFlowInstance n ps ts caps weight crt ess) n ts.length wMax where
  n_le := le_rfl
  m_le := by
    rw [splitCostFlowInstance_m hv.caps_length]
    have hps_le : ps.length ≤ n := length_le_of_nodup_lt hv.ps_nodup hv.ps_lt
    have hess_le : (ps.map fun v => (ess v).length).sum ≤ ps.length * ts.length :=
      sum_map_le_mul (fun v => (ess v).length) ps ts.length fun v hvp =>
        length_le_of_nodup_subset (hv.ess_nodup v hvp) (hv.ess_subset v hvp)
    have hmul : ps.length * ts.length ≤ n * ts.length := Nat.mul_le_mul_right _ hps_le
    omega
  cap_le := by
    have hps_le : ps.length ≤ n := length_le_of_nodup_lt hv.ps_nodup hv.ps_lt
    have h1 : (splitCostFlowInstance n ps ts caps weight crt ess).maxCapacity ≤
        (ps.map weight).sum := splitCostFlowInstance_maxCapacity_le
    have h2 : (ps.map weight).sum ≤ ps.length * wMax := sum_map_le_mul weight ps wMax hw
    exact h1.trans (h2.trans (Nat.mul_le_mul_right wMax hps_le))
  cost_le := splitCostFlowInstance_maxCost_le hcrt

/-- Lower bound `2 * (n + 2) + 4 ≤ I.bitLength` for `I = splitCostFlowInstance ...`. -/
theorem splitCostFlowInstance_bitLength_ge (n : ℕ) (ps ts caps : List ℕ) (weight : ℕ → ℕ)
    (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) :
    2 * (n + 2) + 4 ≤ (splitCostFlowInstance n ps ts caps weight crt ess).bitLength := by
  unfold MinCostFlow.Instance.bitLength
  have h1 := two_le_intBits (splitCostFlowInstance n ps ts caps weight crt ess).n
  have h2 := two_le_intBits (splitCostFlowInstance n ps ts caps weight crt ess).m
  have hd : 2 * (splitCostFlowInstance n ps ts caps weight crt ess).demand.length ≤
      ((splitCostFlowInstance n ps ts caps weight crt ess).demand.map intBits).sum :=
    mul_le_sum_map intBits _ 2 fun z _ => two_le_intBits z
  have hdl : (splitCostFlowInstance n ps ts caps weight crt ess).demand.length = n + 2 := by
    simp only [splitCostFlowInstance, List.length_map, List.length_range]
  rw [hdl] at hd
  omega

/-- For `I = splitCostFlowInstance ...`, `n < 2 ^ I.limbWidth`, so every natural number `≤ n`
(in particular every cost `crt v t ≤ n`) fits in a single limb. -/
theorem lt_two_pow_limbWidth_splitCost (n : ℕ) (ps ts caps : List ℕ) (weight : ℕ → ℕ)
    (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) :
    n < 2 ^ (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth := by
  have hge := splitCostFlowInstance_bitLength_ge n ps ts caps weight crt ess
  have hlt : (splitCostFlowInstance n ps ts caps weight crt ess).bitLength <
      2 ^ (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth :=
    Nat.lt_pow_succ_log_self (by decide) _
  omega

/-- Helper: sum of `intBits` over the demand list of `splitCostFlowInstance`. -/
private theorem splitCost_demand_bits_sum (n : ℕ) (ps ts caps : List ℕ) (weight : ℕ → ℕ)
    (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) :
    ((splitCostFlowInstance n ps ts caps weight crt ess).demand.map intBits).sum =
      2 * n + 2 * intBits ((ps.map weight).sum : ℤ) := by
  have hrange : List.range (n + 2) = List.range n ++ [n, n + 1] := by
    rw [List.range_succ, List.range_succ, List.append_assoc, List.singleton_append]
  have hzero : ((List.range n).map fun x =>
      intBits (if x = n then ((ps.map weight).sum : ℤ)
        else if x = n + 1 then -((ps.map weight).sum : ℤ) else 0)).sum = 2 * n := by
    have hconst : (List.range n).map (fun x =>
        intBits (if x = n then ((ps.map weight).sum : ℤ)
          else if x = n + 1 then -((ps.map weight).sum : ℤ) else 0)) =
        List.replicate n 2 := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_range,
        List.length_replicate]) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
        ite_eq_right (by omega : i ≠ n), ite_eq_right (by omega : i ≠ n + 1),
        intBits, Int.natAbs_zero, Nat.log_zero_right]
    rw [hconst, List.sum_replicate, smul_eq_mul, mul_comm]
  unfold splitCostFlowInstance
  dsimp only
  rw [List.map_map, hrange, List.map_append, List.sum_append]
  simp only [Function.comp_def]
  rw [hzero]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ↓reduceIte, show n + 1 ≠ n by omega, intBits, Int.natAbs_neg, Int.natAbs_natCast]
  omega

/-- Helper: `Edge.bits` bound for any edge in `splitCostFlowInstance`. -/
private theorem splitCost_edge_bits_le {n C : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    (hval : (splitCostFlowInstance n ps ts caps weight crt ess).IsValid)
    (hcrt : ∀ v ∈ ps, ∀ t ∈ ess v, crt v t ≤ C)
    {e : Edge} (he : e ∈ (splitCostFlowInstance n ps ts caps weight crt ess).edges) :
    Edge.bits e ≤ 2 * intBits (n + 2) + 2 + intBits ((ps.map weight).sum : ℤ) + intBits C := by
  have hends := hval.left e he
  have htail : intBits e.tail ≤ intBits (n + 2) :=
    intBits_mono (by simp only [Int.natAbs_natCast]; exact hends.left.le)
  have hhead : intBits e.head ≤ intBits (n + 2) :=
    intBits_mono (by simp only [Int.natAbs_natCast]; exact hends.right.le)
  have hW : (splitCostFlowInstance n ps ts caps weight crt ess).maxCapacity ≤
      (ps.map weight).sum := splitCostFlowInstance_maxCapacity_le
  have hC : (splitCostFlowInstance n ps ts caps weight crt ess).maxCost ≤ C :=
    splitCostFlowInstance_maxCost_le hcrt
  have hlow_zero : e.lower = 0 := by
    unfold splitCostFlowInstance at he; dsimp only at he
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he
    rcases he with (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
  have hup_le : e.upper.natAbs ≤ (ps.map weight).sum := by
    have hmem : max e.lower.natAbs e.upper.natAbs ∈
        ((splitCostFlowInstance n ps ts caps weight crt ess).edges.map
          fun e' => max e'.lower.natAbs e'.upper.natAbs) ++
          (splitCostFlowInstance n ps ts caps weight crt ess).demand.map Int.natAbs :=
      List.mem_append_left _ (List.mem_map_of_mem he)
    exact (le_max_right _ _).trans ((mem_le_foldr_max hmem).trans hW)
  have hcost_le : e.cost.natAbs ≤ C :=
    (mem_le_foldr_max (List.mem_map_of_mem (f := fun e' : Edge => e'.cost.natAbs) he)).trans hC
  have hlow : intBits e.lower = 2 := by
    rw [hlow_zero]; simp only [intBits, Int.natAbs_zero, Nat.log_zero_right]
  have hup : intBits e.upper ≤ intBits ((ps.map weight).sum : ℤ) :=
    intBits_mono (by simpa only [Int.natAbs_natCast] using hup_le)
  have hc : intBits e.cost ≤ intBits C :=
    intBits_mono (by simpa only [Int.natAbs_natCast] using hcost_le)
  unfold Edge.bits
  omega

/-- Explicit upper bound on `bitLength` of `splitCostFlowInstance`. -/
theorem splitCostFlowInstance_bitLength_le {n C : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    (hval : (splitCostFlowInstance n ps ts caps weight crt ess).IsValid)
    (hcrt : ∀ v ∈ ps, ∀ t ∈ ess v, crt v t ≤ C) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    let W := (ps.map weight).sum
    I.bitLength ≤ intBits ((n : ℤ) + 2) + intBits I.m +
      I.m * (2 * intBits ((n : ℤ) + 2) + 2 + intBits (W : ℤ) + intBits C) +
      2 * n + 2 * intBits (W : ℤ) := by
  intro I W
  have hedges : (I.edges.map Edge.bits).sum ≤
      I.m * (2 * intBits ((n : ℤ) + 2) + 2 + intBits (W : ℤ) + intBits C) :=
    sum_map_le_mul Edge.bits I.edges _ fun e he => splitCost_edge_bits_le hval hcrt he
  have hdem := splitCost_demand_bits_sum n ps ts caps weight crt ess
  unfold MinCostFlow.Instance.bitLength
  have hn : I.n = n + 2 := rfl
  rw [hn, hdem]
  dsimp only [W] at hedges ⊢
  have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
  rw [hcast]
  omega

/-- Helper: length of the encoded demands of `splitCostFlowInstance`. -/
private theorem splitCost_demand_encode_length (n : ℕ) (ps ts caps : List ℕ) (weight : ℕ → ℕ)
    (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    (I.demand.flatMap (encodeInt I.limbWidth)).length =
      2 * (n + 2) + 2 * numDigits I.limbWidth (ps.map weight).sum := by
  intro I
  set W := (ps.map weight).sum
  set k := I.limbWidth
  have hrange : List.range (n + 2) = List.range n ++ [n, n + 1] := by
    rw [List.range_succ, List.range_succ, List.append_assoc, List.singleton_append]
  have hzero : (((List.range n).map fun x =>
      if x = n then (W : ℤ) else if x = n + 1 then -(W : ℤ) else 0).flatMap
      (encodeInt k)).length = 2 * n := by
    have hconst : ((List.range n).map fun x =>
        if x = n then (W : ℤ) else if x = n + 1 then -(W : ℤ) else 0) =
        List.replicate n 0 := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_range,
        List.length_replicate]) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
        ite_eq_right (by omega : i ≠ n), ite_eq_right (by omega : i ≠ n + 1)]
    rw [hconst, List.length_flatMap]
    have hmap : (List.replicate n (0 : ℤ)).map (fun z => (encodeInt k z).length) =
        List.replicate n 2 := by
      rw [List.map_replicate, encodeInt_length, intDigits_zero]
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  have hdem : I.demand = (List.range n ++ [n, n + 1]).map fun x =>
      if x = n then (W : ℤ) else if x = n + 1 then -(W : ℤ) else 0 := by
    rw [← hrange]; rfl
  rw [hdem, List.map_append, List.flatMap_append, List.length_append, hzero]
  simp only [List.map_cons, List.map_nil, ↓reduceIte, show n + 1 ≠ n by omega,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, encodeInt_length,
    intDigits, Int.natAbs_natCast, Int.natAbs_neg, numDigits]
  omega

/-- Tight upper bound on `I.encode.length` for `I = splitCostFlowInstance ...` when all costs on
listed essential pairs satisfy `crt v t ≤ n`: every cost fits in one limb (`≤ 1` digit), so
`I.encode.length ≤ 7 + 2 * n + 9 * I.m + (I.m + 2) * numDigits I.limbWidth W`. -/
theorem splitCostFlowInstance_encode_length_le {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    (hcrt : ∀ v ∈ ps, ∀ t ∈ ess v, crt v t ≤ n) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    let W := (ps.map weight).sum
    I.encode.length ≤ 7 + 2 * n + 9 * I.m + (I.m + 2) * numDigits I.limbWidth W := by
  intro I W
  have hℓ : 1 ≤ I.limbWidth := by have := RAM.two_le_limbWidth I; omega
  have hlt_n : n < 2 ^ I.limbWidth := lt_two_pow_limbWidth_splitCost n ps ts caps weight crt ess
  have hedges : (I.edges.flatMap (Edge.encode I.limbWidth)).length ≤
      I.m * (9 + numDigits I.limbWidth W) := by
    rw [List.length_flatMap]
    refine sum_map_le_mul (fun e => (Edge.encode I.limbWidth e).length) I.edges _ fun e he => ?_
    have he' : e ∈ (splitCostFlowInstance n ps ts caps weight crt ess).edges := he
    unfold splitCostFlowInstance at he'
    dsimp only at he'
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he'
    simp only [Edge.encode, List.length_cons, List.length_append, encodeInt_length]
    rcases he' with (⟨v, hv, rfl⟩ | ⟨v, hv, t, ht, rfl⟩) | ⟨tc, _, rfl⟩
    · simp only [arc, intDigits_zero, intDigits_natCast]
      have hdv := numDigits_le_of_le hℓ (List.le_sum_of_mem (List.mem_map_of_mem (f := weight) hv))
      dsimp only [W]; omega
    · simp only [arc, intDigits_zero, intDigits_natCast]
      have hdv := numDigits_le_of_le hℓ (List.le_sum_of_mem (List.mem_map_of_mem (f := weight) hv))
      have hdc : numDigits I.limbWidth (crt v t) ≤ 1 :=
        numDigits_le_one_of_lt_two_pow ((hcrt v hv t ht).trans_lt hlt_n)
      dsimp only [W]; omega
    · simp only [arc, intDigits_zero, intDigits_natCast]
      have hdm := numDigits_le_of_le hℓ (Nat.min_le_right tc.2 (ps.map weight).sum)
      dsimp only [W]; omega
  have hdem := splitCost_demand_encode_length n ps ts caps weight crt ess
  simp only [MinCostFlow.Instance.encode, List.length_cons, List.length_append]
  rw [hdem]
  nlinarith

/-- Corollary bounding `I.encode.length` using `numBits W` instead of `numDigits`. -/
theorem splitCostFlowInstance_encode_length_le_numBits {n : ℕ} {ps ts caps : List ℕ}
    {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    (hcrt : ∀ v ∈ ps, ∀ t ∈ ess v, crt v t ≤ n) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    let W := (ps.map weight).sum
    I.encode.length ≤ 7 + 2 * n + 9 * I.m + (I.m + 2) * numBits W := by
  intro I W
  have hℓ : 1 ≤ I.limbWidth := by have := RAM.two_le_limbWidth I; omega
  have h1 := splitCostFlowInstance_encode_length_le (n := n) (ts := ts) (caps := caps)
    (weight := weight) hcrt
  have h2 : numDigits I.limbWidth W ≤ numBits W := numDigits_le_numBits hℓ
  nlinarith

/-! ## General `MinCostFlow.Instance.encode` and `wordSize` bounds from `bitLength` -/

/-- Helper: length of `encodeInt k z` is at most `2 * intBits z` when `1 ≤ k`. -/
private theorem encodeInt_length_le_two_intBits {k : ℕ} (hk : 1 ≤ k) (z : ℤ) :
    (encodeInt k z).length ≤ 2 * intBits z := by
  rw [encodeInt_length, intDigits]
  have hd : numDigits k z.natAbs ≤ numBits z.natAbs := numDigits_le_numBits hk
  have hb := intBits_eq_numBits_succ z
  have h2 := two_le_intBits z
  dsimp only [numDigits] at hd
  omega

/-- For any `I : MinCostFlow.Instance`, `I.encode.length ≤ 3 + 2 * I.bitLength`. -/
theorem instance_encode_length_le_bitLength (I : MinCostFlow.Instance) :
    I.encode.length ≤ 3 + 2 * I.bitLength := by
  have hk : 1 ≤ I.limbWidth := by have := RAM.two_le_limbWidth I; omega
  have hedge_le : ∀ e : Edge, (Edge.encode I.limbWidth e).length ≤ 2 * Edge.bits e := by
    intro e
    have hl := encodeInt_length_le_two_intBits hk e.lower
    have hu := encodeInt_length_le_two_intBits hk e.upper
    have hc := encodeInt_length_le_two_intBits hk e.cost
    have ht := two_le_intBits e.tail
    have hh := two_le_intBits e.head
    simp only [Edge.encode, Edge.bits, List.length_cons, List.length_append]
    omega
  have hedges : (I.edges.flatMap (Edge.encode I.limbWidth)).length ≤
      2 * (I.edges.map Edge.bits).sum := by
    rw [List.length_flatMap]
    induction I.edges with
    | nil => simp only [List.map_nil, List.sum_nil, mul_zero, le_refl]
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      have he := hedge_le e
      omega
  have hdem : (I.demand.flatMap (encodeInt I.limbWidth)).length ≤
      2 * (I.demand.map intBits).sum := by
    rw [List.length_flatMap]
    induction I.demand with
    | nil => simp only [List.map_nil, List.sum_nil, mul_zero, le_refl]
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      have hd := encodeInt_length_le_two_intBits hk d
      omega
  simp only [MinCostFlow.Instance.encode, MinCostFlow.Instance.bitLength, List.length_cons,
    List.length_append]
  omega

/-- Helper: every entry of `encodeInt k z` is at most `max (intBits z) (2 ^ k)`. -/
private theorem encodeInt_mem_le {k : ℕ} (hk : 1 ≤ k) {z : ℤ} {v : ℕ} (hv : v ∈ encodeInt k z) :
    v ≤ max (intBits z) (2 ^ k) := by
  simp only [encodeInt, List.mem_cons] at hv
  rcases hv with rfl | rfl | hd
  · split_ifs <;> have h := two_le_intBits z <;> omega
  · have h := numDigits_le_numBits (x := z.natAbs) hk
    have hb := intBits_eq_numBits_succ z
    dsimp only [numDigits] at h
    omega
  · have hlt := Nat.digits_lt_base (one_lt_two_pow_of_pos hk) hd
    omega

/-- Helper: every word of `Edge.encode I.limbWidth e` is at most `2 * I.bitLength`. -/
private theorem edge_encode_mem_le {I : MinCostFlow.Instance} (hI : I.IsValid)
    (hn : I.n ≤ I.bitLength) (h2k : 2 ^ I.limbWidth ≤ 2 * I.bitLength)
    {e : Edge} (he : e ∈ I.edges) {v : ℕ} (hv : v ∈ Edge.encode I.limbWidth e) :
    v ≤ 2 * I.bitLength := by
  have hk : 1 ≤ I.limbWidth := by have := RAM.two_le_limbWidth I; omega
  have he_bits : Edge.bits e ≤ I.bitLength := by
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := Edge.bits) he)
    unfold MinCostFlow.Instance.bitLength; omega
  have hlt := hI.left e he
  simp only [Edge.encode, List.mem_cons, List.mem_append] at hv
  rcases hv with rfl | rfl | ((h | h) | h)
  · omega
  · omega
  · have := encodeInt_mem_le hk h; unfold Edge.bits at he_bits; omega
  · have := encodeInt_mem_le hk h; unfold Edge.bits at he_bits; omega
  · have := encodeInt_mem_le hk h; unfold Edge.bits at he_bits; omega

/-- For any valid `I : MinCostFlow.Instance`, every word of `I.encode` is at most
`2 * I.bitLength`. -/
theorem instance_encode_foldr_max_le {I : MinCostFlow.Instance} (hI : I.IsValid) :
    I.encode.foldr max 0 ≤ 2 * I.bitLength := by
  have hk : 1 ≤ I.limbWidth := by have := RAM.two_le_limbWidth I; omega
  have h4 : 4 ≤ I.bitLength := by
    unfold MinCostFlow.Instance.bitLength
    have h1 := two_le_intBits I.n; have h2 := two_le_intBits I.m; omega
  have h2k : 2 ^ I.limbWidth ≤ 2 * I.bitLength := by
    unfold MinCostFlow.Instance.limbWidth
    rw [Nat.pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : I.bitLength ≠ 0)
    omega
  have hn : I.n ≤ I.bitLength := by
    have hd : 2 * I.demand.length ≤ (I.demand.map intBits).sum :=
      mul_le_sum_map intBits _ 2 fun z _ => two_le_intBits z
    rw [hI.right] at hd; unfold MinCostFlow.Instance.bitLength; omega
  have hm : I.m ≤ I.bitLength := by
    have he : 2 * I.edges.length ≤ (I.edges.map Edge.bits).sum :=
      mul_le_sum_map Edge.bits _ 2 fun e _ => by
        unfold Edge.bits; have := two_le_intBits e.tail; omega
    unfold MinCostFlow.Instance.m MinCostFlow.Instance.bitLength; omega
  refine RAM.foldr_max_le_of_forall fun v hv => ?_
  simp only [MinCostFlow.Instance.encode, List.mem_cons, List.mem_append, List.mem_flatMap] at hv
  rcases hv with rfl | rfl | rfl | ⟨e, he, hve⟩ | ⟨d, hd, hvd⟩
  · have hlt := Nat.log_lt_self 2 (by omega : I.bitLength ≠ 0)
    unfold MinCostFlow.Instance.limbWidth; omega
  · omega
  · omega
  · exact edge_encode_mem_le hI hn h2k he hve
  · have hd_bits : intBits d ≤ I.bitLength := by
      have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := intBits) hd)
      unfold MinCostFlow.Instance.bitLength; omega
    have := encodeInt_mem_le hk hvd
    omega

/-- For any valid `I : MinCostFlow.Instance`, `I.encode.length + I.encode.foldr max 0 + 2` is at
most `4 * I.bitLength + 5`. -/
theorem instance_encode_size_le {I : MinCostFlow.Instance} (hI : I.IsValid) :
    I.encode.length + I.encode.foldr max 0 + 2 ≤ 4 * I.bitLength + 5 := by
  have h1 := instance_encode_length_le_bitLength I
  have h2 := instance_encode_foldr_max_le hI
  omega

/-- Upper bound on `wordSize c I.encode` directly in terms of `I.bitLength`. -/
theorem instance_wordSize_le {c : ℕ} {I : MinCostFlow.Instance} (hI : I.IsValid) :
    wordSize c I.encode ≤ c * (Nat.log 2 (4 * I.bitLength + 5) + 1) := by
  unfold wordSize
  exact Nat.mul_le_mul_left c
    (Nat.add_le_add_right (Nat.log_mono_right (instance_encode_size_le hI)) 1)

end Papers.arxiv_2608_30945.RAM.SplitCost

end
