module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.unconditional_subexp_factoring.FourierCarryGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Fourier-Carry Factoring BTN Predicates, Exact Parsimony, and Unconditional Schedules

Continuation of `FourierCarryGraph`: defines the strictly local vertex predicates
(`predFCFwd1`, `predFCMerged`, `fourierCarryFactorBTN`), proves the exact parsimonious
bijection (`fourierCarryFactor_parsimonious`), and constructs the unconditional
`6.00 d + 4 d^(2/3)` and low-degree parameter schedules (`fcOptimalParams`, `fcLowDegParams`).
-/

public section

namespace Papers.unconditional_subexp_factoring.FourierCarryBTN

open scoped BigOperators
open Papers.unconditional_subexp_factoring.BaileyFFT
open Papers.unconditional_subexp_factoring.MergedBailey
open Papers.unconditional_subexp_factoring.BaileyFFT.MergedBaileyParams

/-! ### 5. Spec-Honest Strictly Local Vertex Predicates and Parsimonious BTN -/

/-- Strictly local Color-0 predicate `Fwd1(st, i)`:
1. Enforces canonical `< P.mod` binary encodings on all `L1` incident `w`-bit wires.
2. Applies `fcInvFwd1` locally to recover the `L1` time-domain limbs `ell = i + L2 * u`.
3. Enforces exact bit-length bounds (`2^j <= a < 2^(j+1)`, `b < 2^(d - j)`,
   `0 <= K < bCarry`, `K_{L-1} = 0`) and exact multi-limb MSB prefix `(prefLen, prefVal)`. -/
def predFCFwd1 (P : FourierCarryParams) (prefLen prefVal : ℕ) (st : FCStream) (i : Fin P.L2)
    (f : incidentSet (fcSrc P) (fcDst P) (.fwd1 st i) → Bool) : Bool :=
  let word (t : Fin P.L1) : ℕ :=
    bitsToNat (fun b : Fin P.w => f ⟨⟨st, i, t, b⟩, mem_incident_src rfl⟩)
  let recLimb (u : Fin P.L1) : ℕ :=
    (P.fcInvFwd1 (fun t => (word t : ZMod P.mod)) i u).val
  decide (∀ t : Fin P.L1, word t < P.mod) &&
  match st with
  | .A =>
    (if i.val = 0 then
      decide (∀ pos : Fin P.d, P.j < pos.val → P.d - prefLen ≤ pos.val →
        prefVal.testBit (pos.val - (P.d - prefLen)) = false)
     else true) &&
    decide (∀ u : Fin P.L1,
      let ell := i.val + P.L2 * u.val
      let v := recLimb u
      if ell < P.La then
        v < 2 ^ P.k ∧
        (∀ b : Fin P.k,
          let pos := ell * P.k + b.val
          (pos = P.j → v.testBit b.val = true) ∧
          (P.j < pos → v.testBit b.val = false) ∧
          (pos ≤ P.j → P.d - prefLen ≤ pos →
            v.testBit b.val = prefVal.testBit (pos - (P.d - prefLen))))
      else v = 0)
  | .B =>
    decide (∀ u : Fin P.L1,
      let ell := i.val + P.L2 * u.val
      let v := recLimb u
      if ell < P.Lb then
        v < 2 ^ P.k ∧ (∀ b : Fin P.k, P.d - P.j ≤ ell * P.k + b.val → v.testBit b.val = false)
      else v = 0)
  | .K =>
    decide (∀ u : Fin P.L1,
      let ell := i.val + P.L2 * u.val
      let v := recLimb u
      if ell + 1 < P.L then v < P.bCarry else v = 0)

/-- Strictly local Color-1 predicate `M_t`: computes `fcFwd2` on streams `(A, B, K)` and
checks the exact Fourier-Carry identity `aHat * bHat =
  NHat + (2^k - omega^r) * KHat (mod 2^m + 1)`. -/
def predFCMerged (P : FourierCarryParams) (N : ℕ) (t : Fin P.L1)
    (f : incidentSet (fcSrc P) (fcDst P) (.merged t) → Bool) : Bool :=
  let col (st : FCStream) (i : Fin P.L2) : ZMod P.mod :=
    (bitsToNat (fun b : Fin P.w => f ⟨⟨st, i, t, b⟩, mem_incident_dst rfl⟩) : ZMod P.mod)
  decide (∀ s : Fin P.L2,
    let r := P.idxOut s t
    P.fcFwd2 (col .A) s * P.fcFwd2 (col .B) s =
      dft P.L P.ω (P.limbVec N) r +
        ((2 : ZMod P.mod) ^ P.k - P.ω ^ r.val) * P.fcFwd2 (col .K) s)

/-- Combined strictly local vertex predicate on `FCVertex`. -/
def fcVertexPred (P : FourierCarryParams) (N prefLen prefVal : ℕ) :
    ∀ v : FCVertex P, (incidentSet (fcSrc P) (fcDst P) v → Bool) → Bool
  | .fwd1 st i, f => predFCFwd1 P prefLen prefVal st i f
  | .merged t, f => predFCMerged P N t f

/-- Pure 2-layer `6.00 d` Fourier-Carry Factoring BTN for slice `j`
and prefix `(prefLen, prefVal)`. -/
@[expose] def fourierCarryFactorBTN (P : FourierCarryParams) (N prefLen prefVal : ℕ) : BTN where
  V := FCVertex P
  E := FCEdge P
  src := fcSrc P
  dst := fcDst P
  bipartite := fcColor P
  vertexPred := fcVertexPred P N prefLen prefVal

theorem fc_isProperTwoColoring (P : FourierCarryParams) (N prefLen prefVal : ℕ) :
    (fourierCarryFactorBTN P N prefLen prefVal).IsProperTwoColoring :=
  fc_color_ne P

theorem fc_edgeCount_eq (P : FourierCarryParams) (N prefLen prefVal : ℕ) :
    (fourierCarryFactorBTN P N prefLen prefVal).edgeCount = 3 * P.L * P.w :=
  card_FCEdge P

theorem fc_maxDeg_eq (P : FourierCarryParams) (N prefLen prefVal : ℕ) :
    (fourierCarryFactorBTN P N prefLen prefVal).maxDeg = 3 * P.L2 * P.w := by
  apply le_antisymm
  · refine Finset.sup_le (fun v _ => ?_)
    cases v with
    | fwd1 st i =>
      change (incidentSet (fcSrc P) (fcDst P) (.fwd1 st i)).card ≤ 3 * P.L2 * P.w
      rw [card_incident_fwd1]
      have h1 := P.L1_le_two_mul_L2
      nlinarith
    | merged t =>
      change (incidentSet (fcSrc P) (fcDst P) (.merged t)).card ≤ 3 * P.L2 * P.w
      rw [card_incident_merged]
  · let t0 : Fin P.L1 := ⟨0, P.L1_pos⟩
    have hmem : (FCVertex.merged t0 : FCVertex P) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.le_sup (f := (fourierCarryFactorBTN P N prefLen prefVal).deg) hmem
    change 3 * P.L2 * P.w ≤ (fourierCarryFactorBTN P N prefLen prefVal).maxDeg
    have hdeg : (fourierCarryFactorBTN P N prefLen prefVal).deg (.merged t0) = 3 * P.L2 * P.w :=
      card_incident_merged P t0
    exact le_trans (le_of_eq hdeg.symm) hle

/-! ### 6. Exact Parsimonious Bijection (`Z(G_j)` and Sum over `j`) -/

/-- Canonical bit assignment of `fourierCarryFactorBTN` uniquely determined by a divisor `p`. -/
def fcCanonicalAssign (P : FourierCarryParams) (N p : ℕ) : FCEdge P → Bool :=
  fun e =>
    let b := N / p
    let col : Fin P.L1 → ZMod P.mod :=
      match e.st with
      | .A => fun u => (limbVal P.k p (P.idxIn e.i u).val : ZMod P.mod)
      | .B => fun u => (limbVal P.k b (P.idxIn e.i u).val : ZMod P.mod)
      | .K => fun u => (P.fcCarrySeq p b ((P.idxIn e.i u).val + 1) : ZMod P.mod)
    (P.fcFwd1 col e.i e.t).val.testBit e.b.val

/-- Helper: characterizing `p / 2^(d - prefLen) = prefVal` via individual bits. -/
private lemma div_two_pow_eq_iff_testBit {d prefLen prefVal p : ℕ}
    (hpref : prefLen ≤ d) (hpv : prefVal < 2 ^ prefLen) (hp : p < 2 ^ d) :
    p / 2 ^ (d - prefLen) = prefVal ↔
      ∀ pos < d, d - prefLen ≤ pos → p.testBit pos = prefVal.testBit (pos - (d - prefLen)) := by
  constructor
  · intro h pos hpos hge
    rw [← h, Nat.testBit_div_two_pow, show pos - (d - prefLen) + (d - prefLen) = pos by omega]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow]
    by_cases hi : i < prefLen
    · have h1 := h (i + (d - prefLen)) (by omega) (by omega)
      simpa [Nat.add_sub_cancel] using h1
    · have hge_d : d ≤ i + (d - prefLen) := by omega
      have hge_p : prefLen ≤ i := not_lt.mp hi
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) hge_d)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hpv (Nat.pow_le_pow_right (by norm_num) hge_p))]

/-- **Headline Theorem 1 (Exact Parsimony of the Pure 2-Layer `6.00 d` Fourier-Carry BTN):**
For EVERY `P : FourierCarryParams`, EVERY `N < 2^d`, and EVERY MSB prefix `(prefLen, prefVal)`
(`prefLen <= d`, `prefVal < 2^prefLen`), the exact partition function
`Z(fourierCarryFactorBTN P N prefLen prefVal)` equals the exact number of divisors `p` of `N`
in `[2^j, 2^(j+1))` whose top `prefLen` bits equal `prefVal`! -/
theorem fourierCarryFactor_parsimonious (P : FourierCarryParams) (N prefLen prefVal : ℕ)
    (hN_hi : N < 2 ^ P.d)
    (hpref : prefLen ≤ P.d) (hpv : prefVal < 2 ^ prefLen) :
    (fourierCarryFactorBTN P N prefLen prefVal).Z =
      ((Finset.Ico (2 ^ P.j) (2 ^ (P.j + 1))).filter
        (fun p => p ∣ N ∧ p / 2 ^ (P.d - prefLen) = prefVal)).card := by
  let G := fourierCarryFactorBTN P N prefLen prefVal
  let targetSet := (Finset.Ico (2 ^ P.j) (2 ^ (P.j + 1))).filter
    (fun p => p ∣ N ∧ p / 2 ^ (P.d - prefLen) = prefVal)
  -- Helper: from any valid assignment `x`, extract the integer `p` encoded in stream A
  let decodeA (x : FCEdge P → Bool) : ℕ :=
    ∑ ell ∈ Finset.range P.La,
      (if hell : ell < P.L then
        let i : Fin P.L2 := ⟨ell % P.L2, Nat.mod_lt _ P.L2_pos⟩
        let u : Fin P.L1 := ⟨ell / P.L2, Nat.div_lt_of_lt_mul (P.L2_mul_L1.symm ▸ hell)⟩
        (P.fcInvFwd1 (fun t =>
          (bitsToNat (fun b : Fin P.w => x ⟨.A, i, t, b⟩) : ZMod P.mod)) i u).val
       else 0) * 2 ^ (ell * P.k)
  -- Forward map: `p in targetSet |-> fcCanonicalAssign P N p` is a valid assignment!
  have hcanon_valid : ∀ p ∈ targetSet, G.validAssign (fcCanonicalAssign P N p) := by
    intro p hp
    simp only [targetSet, Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨hp_lo, hp_hi⟩, hdvd, hpref_eq⟩ := hp
    set b := N / p
    have hmul : p * b = N := Nat.mul_div_cancel' hdvd
    have hb_hi : b < 2 ^ (P.d - P.j) := by
      have h1 : 2 ^ P.j * b < 2 ^ P.j * 2 ^ (P.d - P.j) := by
        rw [← pow_add, show P.j + (P.d - P.j) = P.d by have := P.hjd; have := P.hd; omega]
        calc 2 ^ P.j * b ≤ p * b := Nat.mul_le_mul_right b hp_lo
          _ = N := hmul
          _ < 2 ^ P.d := hN_hi
      exact Nat.lt_of_mul_lt_mul_left h1
    have hp_lt_d : p < 2 ^ P.d :=
      lt_of_lt_of_le hp_hi
        (Nat.pow_le_pow_right (by norm_num) (by have := P.hjd; have := P.hd; omega))
    have hbits_pref := (div_two_pow_eq_iff_testBit hpref hpv hp_lt_d).mp hpref_eq
    have hcarry := P.fcCarrySeq_exact_of_mul hp_hi hb_hi hN_hi hmul
    -- Helper: reading canonical bits on wire `(st, i, t)` recovers `fcFwd1` exactly!
    have hword_eq : ∀ (st : FCStream) (i : Fin P.L2) (t : Fin P.L1),
        let col : Fin P.L1 → ZMod P.mod :=
          match st with
          | .A => fun u => (limbVal P.k p (P.idxIn i u).val : ZMod P.mod)
          | .B => fun u => (limbVal P.k b (P.idxIn i u).val : ZMod P.mod)
          | .K => fun u => (P.fcCarrySeq p b ((P.idxIn i u).val + 1) : ZMod P.mod)
        bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t, bit⟩) =
          (P.fcFwd1 col i t).val := by
      intro st i t col
      have hbits : (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t, bit⟩) =
          natToBits P.w (P.fcFwd1 col i t).val := by
        funext bit; cases st <;> rfl
      rw [hbits]
      exact bitsToNat_natToBits (lt_of_lt_of_le (P.fcFwd1 col i t).val_lt P.mod_le_two_pow_w)
    intro v
    cases v with
    | fwd1 st i =>
      change predFCFwd1 P prefLen prefVal st i _ = true
      unfold predFCFwd1
      let col : Fin P.L1 → ZMod P.mod :=
        match st with
        | .A => fun u => (limbVal P.k p (P.idxIn i u).val : ZMod P.mod)
        | .B => fun u => (limbVal P.k b (P.idxIn i u).val : ZMod P.mod)
        | .K => fun u => (P.fcCarrySeq p b ((P.idxIn i u).val + 1) : ZMod P.mod)
      have hw : ∀ t : Fin P.L1,
          bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t, bit⟩) =
            (P.fcFwd1 col i t).val := fun t => hword_eq st i t
      have hrec : ∀ u : Fin P.L1,
          P.fcInvFwd1 (fun t =>
            (bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t,
              bit⟩) : ZMod P.mod)) i u =
            col u := by
        intro u
        have hf : (fun t => (bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t,
          bit⟩) : ZMod P.mod)) =
            P.fcFwd1 col i := by
          funext t; rw [hw t, ZMod.natCast_zmod_val]
        rw [hf, P.fcInvFwd1_fcFwd1]
      have hcan_lt : ∀ t : Fin P.L1,
          bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t, bit⟩) < P.mod := by
        intro t; rw [hw t]; exact (P.fcFwd1 col i t).val_lt
      cases st with
      | A =>
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hcan_lt, ⟨?_, ?_⟩⟩
        · split_ifs
          · simp only [decide_eq_true_eq]
            intro pos hgt hge
            have hbit := hbits_pref pos.val pos.isLt hge
            have hp0 : p.testBit pos.val = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hp_hi (Nat.pow_le_pow_right (by norm_num) hgt))
            rw [← hbit, hp0]
          · rfl
        · intro u
          have hru : (P.fcInvFwd1 (fun t =>
              (bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨.A, i, t,
                bit⟩) : ZMod P.mod)) i u).val =
              limbVal P.k p (i.val + P.L2 * u.val) := by
            rw [hrec u]
            exact ZMod.val_natCast_of_lt (lt_trans (limbVal_lt _ _ _) P.two_pow_k_lt_mod)
          dsimp only [BTN.restrict]
          rw [hru]
          split_ifs with hlt
          · refine ⟨limbVal_lt _ _ _, fun bit => ?_⟩
            rw [limbVal_testBit P.k p (i.val + P.L2 * u.val) bit.isLt]
            refine ⟨fun heq => ?_, fun hgt => ?_, fun hle hge => ?_⟩
            · rw [heq]
              have hdiv : p / 2 ^ P.j = 1 := by
                have h1 : 1 ≤ p / 2 ^ P.j := Nat.div_pos hp_lo (Nat.two_pow_pos P.j)
                have h2 : p / 2 ^ P.j < 2 := by
                  rw [pow_succ] at hp_hi
                  exact Nat.div_lt_of_lt_mul (by linarith)
                omega
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
            · exact Nat.testBit_lt_two_pow
                (lt_of_lt_of_le hp_hi (Nat.pow_le_pow_right (by norm_num) hgt))
            · exact hbits_pref _ (by have := P.hjd; have := P.hd; omega) hge
          · apply limbVal_eq_zero_of_lt
            have hge : P.j + 1 ≤ (i.val + P.L2 * u.val) * P.k :=
              le_trans P.j_lt_La_mul_k (Nat.mul_le_mul_right P.k (not_lt.mp hlt))
            exact lt_of_lt_of_le hp_hi (Nat.pow_le_pow_right (by norm_num) hge)
      | B =>
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hcan_lt, fun u => ?_⟩
        have hru : (P.fcInvFwd1 (fun t =>
            (bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨.B, i, t,
              bit⟩) : ZMod P.mod)) i u).val =
            limbVal P.k b (i.val + P.L2 * u.val) := by
          rw [hrec u]
          exact ZMod.val_natCast_of_lt (lt_trans (limbVal_lt _ _ _) P.two_pow_k_lt_mod)
        dsimp only [BTN.restrict]
        rw [hru]
        split_ifs with hlt
        · refine ⟨limbVal_lt _ _ _, fun bit hge => ?_⟩
          rw [limbVal_testBit P.k b (i.val + P.L2 * u.val) bit.isLt]
          exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hb_hi (Nat.pow_le_pow_right (by norm_num) hge))
        · apply limbVal_eq_zero_of_lt
          have hge : P.d - P.j ≤ (i.val + P.L2 * u.val) * P.k :=
            le_trans P.d_sub_j_le_Lb_mul_k (Nat.mul_le_mul_right P.k (not_lt.mp hlt))
          exact lt_of_lt_of_le hb_hi (Nat.pow_le_pow_right (by norm_num) hge)
      | K =>
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hcan_lt, fun u => ?_⟩
        have hru : (P.fcInvFwd1 (fun t =>
            (bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨.K, i, t,
              bit⟩) : ZMod P.mod)) i u).val =
            P.fcCarrySeq p b (i.val + P.L2 * u.val + 1) := by
          rw [hrec u]
          exact ZMod.val_natCast_of_lt (lt_trans (P.fcCarrySeq_lt p b _) P.B_carry_lt_mod)
        dsimp only [BTN.restrict]
        rw [hru]
        split_ifs with hlt
        · exact P.fcCarrySeq_lt p b _
        · have heq : i.val + P.L2 * u.val + 1 = P.L := by
            have : i.val + P.L2 * u.val < P.L := (P.idxIn i u).isLt; omega
          rw [heq]; exact hcarry.1
    | merged t =>
      change predFCMerged P N t _ = true
      unfold predFCMerged
      simp only [decide_eq_true_eq]
      intro s
      dsimp only [BTN.restrict]
      let aV : Fin P.L → ZMod P.mod := P.limbVec p
      let bV : Fin P.L → ZMod P.mod := P.limbVec b
      let KV : Fin P.L → ZMod P.mod := fun ell => (P.fcCarrySeq p b (ell.val + 1) : ZMod P.mod)
      have hA : P.fcFwd2 (fun i => (bitsToNat (fun bit : Fin P.w =>
          fcCanonicalAssign P N p ⟨.A, i, t, bit⟩) : ZMod P.mod)) s =
            dft P.L P.ω aV (P.idxOut s t) := by
        rw [← P.fcFwd2_fcFwd1_eq_dft aV s t]
        congr 1; funext i; rw [hword_eq .A i t, ZMod.natCast_zmod_val]; rfl
      have hB : P.fcFwd2 (fun i => (bitsToNat (fun bit : Fin P.w =>
          fcCanonicalAssign P N p ⟨.B, i, t, bit⟩) : ZMod P.mod)) s =
            dft P.L P.ω bV (P.idxOut s t) := by
        rw [← P.fcFwd2_fcFwd1_eq_dft bV s t]
        congr 1; funext i; rw [hword_eq .B i t, ZMod.natCast_zmod_val]; rfl
      have hK : P.fcFwd2 (fun i => (bitsToNat (fun bit : Fin P.w =>
          fcCanonicalAssign P N p ⟨.K, i, t, bit⟩) : ZMod P.mod)) s =
            dft P.L P.ω KV (P.idxOut s t) := by
        rw [← P.fcFwd2_fcFwd1_eq_dft KV s t]
        congr 1; funext i; rw [hword_eq .K i t, ZMod.natCast_zmod_val]
      rw [hA, hB, hK, ← P.dft_cyclicConv]
      -- Show `cyclicConv aV bV + shiftRight KV = limbVec N + 2^k * KV`, then take DFT!
      have htime : ∀ ell : Fin P.L,
          cyclicConv P.L aV bV ell + P.shiftRight KV ell =
            P.limbVec N ell + (2 : ZMod P.mod) ^ P.k * KV ell := by
        intro ell
        have ha0 : ∀ e : Fin P.L, P.La ≤ e.val → limbVal P.k p e.val = 0 := fun e he =>
          limbVal_eq_zero_of_lt (lt_of_lt_of_le hp_hi
            (Nat.pow_le_pow_right (by norm_num)
              (le_trans P.j_lt_La_mul_k (Nat.mul_le_mul_right P.k he))))
        have hb0 : ∀ e : Fin P.L, P.Lb ≤ e.val → limbVal P.k b e.val = 0 := fun e he =>
          limbVal_eq_zero_of_lt (lt_of_lt_of_le hb_hi
            (Nat.pow_le_pow_right (by norm_num)
              (le_trans P.d_sub_j_le_Lb_mul_k (Nat.mul_le_mul_right P.k he))))
        have hcc := P.cyclicConv_eq_natLinConvOf (fun e => limbVal P.k p e.val)
          (fun e => limbVal P.k b e.val) ha0 hb0 ell
        have hconv_eq : P.natLinConvOf (fun e => if h : e < P.L then limbVal P.k p e else 0)
            (fun e => if h : e < P.L then limbVal P.k b e else 0) ell.val =
              P.natLinConv p b ell.val := by
          unfold FourierCarryParams.natLinConv FourierCarryParams.natLinConvOf
          refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => ?_))
          rw [Finset.mem_range] at hx hy
          simp only [lt_of_lt_of_le hx P.La_le_L, lt_of_lt_of_le hy P.Lb_le_L, ↓reduceDIte]
        have hshift_eq : P.shiftRight KV ell = (P.fcCarrySeq p b ell.val : ZMod P.mod) := by
          unfold FourierCarryParams.shiftRight KV
          by_cases h0 : ell.val = 0
          · have hidx : (ell.val + P.L - 1) % P.L = P.L - 1 := by
              rw [h0, zero_add, Nat.mod_eq_of_lt (by have := P.L_pos; omega)]
            change (P.fcCarrySeq p b ((ell.val + P.L - 1) % P.L + 1) : ZMod P.mod) =
              (P.fcCarrySeq p b ell.val : ZMod P.mod)
            rw [hidx, show P.L - 1 + 1 = P.L by have := P.L_pos; omega, hcarry.1, h0]
            rfl
          · have hidx : (ell.val + P.L - 1) % P.L = ell.val - 1 := by
              rw [show ell.val + P.L - 1 = (ell.val - 1) + P.L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by have := ell.isLt; omega)]
            simp only [hidx, show ell.val - 1 + 1 = ell.val by omega]
        change cyclicConv P.L (fun e => (limbVal P.k p e.val : ZMod P.mod))
            (fun e => (limbVal P.k b e.val : ZMod P.mod)) ell + P.shiftRight KV ell = _
        rw [hcc, hconv_eq, hshift_eq]
        have hnat := congrArg (Nat.cast : ℕ → ZMod P.mod) (hcarry.2 ell.val ell.isLt)
        unfold FourierCarryParams.limbVec KV
        push_cast at hnat ⊢
        exact hnat
      have hdft_time : dft P.L P.ω (fun ell => cyclicConv P.L aV bV ell +
        P.shiftRight KV ell) (P.idxOut s t) =
          dft P.L P.ω (fun ell => P.limbVec N ell +
            (2 : ZMod P.mod) ^ P.k * KV ell) (P.idxOut s t) := by
        congr 1; funext ell; exact htime ell
      have h1 : dft P.L P.ω (fun ell => cyclicConv P.L aV bV ell +
        P.shiftRight KV ell) (P.idxOut s t) =
          dft P.L P.ω (cyclicConv P.L aV bV) (P.idxOut s t) +
          P.ω ^ (P.idxOut s t).val * dft P.L P.ω KV (P.idxOut s t) := by
        rw [← P.dft_shiftRight]
        unfold dft; simp_rw [add_mul]; exact Finset.sum_add_distrib
      have h2 : dft P.L P.ω (fun ell => P.limbVec N ell +
        (2 : ZMod P.mod) ^ P.k * KV ell) (P.idxOut s t) =
          dft P.L P.ω (P.limbVec N) (P.idxOut s t) +
          (2 : ZMod P.mod) ^ P.k * dft P.L P.ω KV (P.idxOut s t) := by
        unfold dft; simp_rw [add_mul, mul_assoc]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, h2] at hdft_time
      have hsub := eq_sub_of_add_eq hdft_time
      rw [hsub]; ring
  -- Converse: ANY valid assignment `x` decodes to a unique `p in targetSet` with `x =
  -- fcCanonicalAssign P N p`!
  have hvalid_unique : ∀ x : FCEdge P → Bool, G.validAssign x →
      decodeA x ∈ targetSet ∧ x = fcCanonicalAssign P N (decodeA x) := by
    intro x hx
    let word (st : FCStream) (i : Fin P.L2) (t : Fin P.L1) : ℕ :=
      bitsToNat (fun b : Fin P.w => x ⟨st, i, t, b⟩)
    let recZ (st : FCStream) (ell : Fin P.L) : ZMod P.mod :=
      let p := P.equivIn.symm ell
      P.fcInvFwd1 (fun t => (word st p.1 t : ZMod P.mod)) p.1 p.2
    let aL (ell : Fin P.L) : ℕ := (recZ .A ell).val
    let bL (ell : Fin P.L) : ℕ := (recZ .B ell).val
    let KL (ell : Fin P.L) : ℕ := (recZ .K ell).val
    -- Unpack all Color-0 (`Fwd1`) constraints
    have hword_lt : ∀ st i t, word st i t < P.mod := by
      intro st i t
      have hv := hx (.fwd1 st i)
      change predFCFwd1 P prefLen prefVal st i _ = true at hv
      unfold predFCFwd1 at hv
      have h1 := (Bool.and_eq_true _ _ |>.mp hv).1
      rw [decide_eq_true_eq] at h1
      exact h1 t
    have hrec_idx : ∀ st (i : Fin P.L2) (u : Fin P.L1),
        recZ st (P.idxIn i u) = P.fcInvFwd1 (fun t => (word st i t : ZMod P.mod)) i u := by
      intro st i u
      have hsymm : P.equivIn.symm (P.idxIn i u) = (i, u) := P.equivIn.symm_apply_apply (i, u)
      unfold recZ
      rw [hsymm]
    have hA_cond : ∀ (i : Fin P.L2) (u : Fin P.L1),
        let ell := P.idxIn i u
        if ell.val < P.La then
          aL ell < 2 ^ P.k ∧
          (∀ b : Fin P.k,
            let pos := ell.val * P.k + b.val
            (pos = P.j → (aL ell).testBit b.val = true) ∧
            (P.j < pos → (aL ell).testBit b.val = false) ∧
            (pos ≤ P.j → P.d - prefLen ≤ pos →
              (aL ell).testBit b.val = prefVal.testBit (pos - (P.d - prefLen))))
        else aL ell = 0 := by
      intro i u
      have hv := hx (.fwd1 .A i)
      change predFCFwd1 P prefLen prefVal .A i _ = true at hv
      unfold predFCFwd1 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have h2 := hv.2.2 u
      dsimp only [BTN.restrict] at h2
      change if (P.idxIn i u).val < P.La then _ else _
      have heq : aL (P.idxIn i u) =
        (P.fcInvFwd1 (fun t => (word .A i t : ZMod P.mod)) i u).val := by
        unfold aL; rw [hrec_idx]
      rw [heq]; exact h2
    have hA_hi_pref : ∀ pos : Fin P.d, P.j < pos.val → P.d - prefLen ≤ pos.val →
        prefVal.testBit (pos.val - (P.d - prefLen)) = false := by
      have hv := hx (.fwd1 .A ⟨0, P.L2_pos⟩)
      change predFCFwd1 P prefLen prefVal .A ⟨0, P.L2_pos⟩ _ = true at hv
      unfold predFCFwd1 at hv
      simp only [Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq] at hv
      exact hv.2.1
    have hB_cond : ∀ (i : Fin P.L2) (u : Fin P.L1),
        let ell := P.idxIn i u
        if ell.val < P.Lb then
          bL ell < 2 ^ P.k ∧ (∀ b : Fin P.k, P.d - P.j ≤ ell.val * P.k + b.val →
            (bL ell).testBit b.val = false)
        else bL ell = 0 := by
      intro i u
      have hv := hx (.fwd1 .B i)
      change predFCFwd1 P prefLen prefVal .B i _ = true at hv
      unfold predFCFwd1 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have h2 := hv.2 u
      dsimp only [BTN.restrict] at h2
      have heq : bL (P.idxIn i u) =
        (P.fcInvFwd1 (fun t => (word .B i t : ZMod P.mod)) i u).val := by
        unfold bL; rw [hrec_idx]
      change if (P.idxIn i u).val < P.Lb then _ else _
      rw [heq]; exact h2
    have hK_cond : ∀ (i : Fin P.L2) (u : Fin P.L1),
        let ell := P.idxIn i u
        if ell.val + 1 < P.L then KL ell < P.bCarry else KL ell = 0 := by
      intro i u
      have hv := hx (.fwd1 .K i)
      change predFCFwd1 P prefLen prefVal .K i _ = true at hv
      unfold predFCFwd1 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have h2 := hv.2 u
      dsimp only [BTN.restrict] at h2
      have heq : KL (P.idxIn i u) =
        (P.fcInvFwd1 (fun t => (word .K i t : ZMod P.mod)) i u).val := by
        unfold KL; rw [hrec_idx]
      change if (P.idxIn i u).val + 1 < P.L then _ else _
      rw [heq]; exact h2
    have ha0 : ∀ ell : Fin P.L, P.La ≤ ell.val → aL ell = 0 := by
      intro ell hell
      have h := hA_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell :=
        P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      simp only [not_lt.mpr hell, ↓reduceIte] at h
      exact h
    have ha_lt : ∀ ell : Fin P.L, aL ell < 2 ^ P.k := by
      intro ell
      have h := hA_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell :=
        P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      by_cases hlt : ell.val < P.La
      · simp only [hlt, ↓reduceIte] at h; exact h.1
      · simp only [hlt, ↓reduceIte] at h; rw [h]; exact Nat.two_pow_pos P.k
    have hb0 : ∀ ell : Fin P.L, P.Lb ≤ ell.val → bL ell = 0 := by
      intro ell hell
      have h := hB_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell :=
        P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      simp only [not_lt.mpr hell, ↓reduceIte] at h
      exact h
    have hb_lt : ∀ ell : Fin P.L, bL ell < 2 ^ P.k := by
      intro ell
      have h := hB_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell :=
        P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      by_cases hlt : ell.val < P.Lb
      · simp only [hlt, ↓reduceIte] at h; exact h.1
      · simp only [hlt, ↓reduceIte] at h; rw [h]; exact Nat.two_pow_pos P.k
    have hKlast : KL ⟨P.L - 1, by have := P.L_pos; omega⟩ = 0 := by
      let ell : Fin P.L := ⟨P.L - 1, by have := P.L_pos; omega⟩
      have h := hK_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell :=
        P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      have hnot : ¬ (ell.val + 1 < P.L) := by dsimp only [ell]; have := P.L_pos; omega
      simp only [hnot, ↓reduceIte] at h; exact h
    have hK_lt : ∀ ell : Fin P.L, KL ell < P.bCarry := by
      intro ell
      have h := hK_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell :=
        P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      by_cases hlt : ell.val + 1 < P.L
      · simp only [hlt, ↓reduceIte] at h; exact h
      · simp only [hlt, ↓reduceIte] at h; rw [h]; exact P.B_carry_pos
    -- Unpack Color-1 (`M_t`) Fourier-Carry equations using `fcFwd1_fcInvFwd1` and
    -- `fcFwd2_fcFwd1_eq_dft`
    have hword_from_rec : ∀ st (i : Fin P.L2) (t : Fin P.L1),
        (word st i t : ZMod P.mod) = P.fcFwd1 (fun u => recZ st (P.idxIn i u)) i t := by
      intro st i t
      have hfun : (fun u => recZ st (P.idxIn i u)) =
        P.fcInvFwd1 (fun t' => (word st i t' : ZMod P.mod)) i := by
        funext u; exact hrec_idx st i u
      rw [hfun, P.fcFwd1_fcInvFwd1]
    have hFC : ∀ r : Fin P.L,
        dft P.L P.ω (fun ell => (aL ell : ZMod P.mod)) r *
        dft P.L P.ω (fun ell => (bL ell : ZMod P.mod)) r =
          dft P.L P.ω (P.limbVec N) r +
          ((2 : ZMod P.mod) ^ P.k - P.ω ^ r.val) *
            dft P.L P.ω (fun ell => (KL ell : ZMod P.mod)) r := by
      intro r
      let stPair := P.equivOut.symm r
      have hr_eq : P.idxOut stPair.1 stPair.2 = r := P.equivOut.apply_symm_apply r
      have hv := hx (.merged stPair.2)
      change predFCMerged P N stPair.2 _ = true at hv
      unfold predFCMerged at hv
      rw [decide_eq_true_eq] at hv
      have hs := hv stPair.1
      dsimp only [BTN.restrict] at hs
      have hcast_stream : ∀ st,
          P.fcFwd2 (fun i => (word st i stPair.2 : ZMod P.mod)) stPair.1 =
            dft P.L P.ω (fun ell => ((recZ st ell).val : ZMod P.mod)) (P.idxOut stPair.1 stPair.2)
              := by
        intro st
        have h1 : (fun i => (word st i stPair.2 : ZMod P.mod)) =
            (fun i => P.fcFwd1 (fun u => recZ st (P.idxIn i u)) i stPair.2) := by
          funext i; exact hword_from_rec st i stPair.2
        rw [h1, P.fcFwd2_fcFwd1_eq_dft]
        congr 1; funext ell; exact (ZMod.natCast_zmod_val _).symm
      rw [hcast_stream .A, hcast_stream .B, hcast_stream .K, hr_eq] at hs
      exact hs
    -- Apply `fourierCarry_imp_exact_mul`!
    have hmain := P.fourierCarry_imp_exact_mul N hN_hi aL bL KL ha0 ha_lt hb0 hb_lt hKlast hK_lt hFC
    dsimp only at hmain
    obtain ⟨hmul, ha_rec, hb_rec, hK_rec⟩ := hmain
    set a := ∑ p ∈ Finset.range P.La, (if hp : p < P.L then aL ⟨p, hp⟩ else 0) * 2 ^ (p * P.k)
    set b := ∑ q ∈ Finset.range P.Lb, (if hq : q < P.L then bL ⟨q, hq⟩ else 0) * 2 ^ (q * P.k)
    have hdec_eq : decodeA x = a := by
      unfold decodeA
      refine Finset.sum_congr rfl (fun ell _ => ?_)
      split_ifs with hell
      · rfl
      · rfl
    -- Prove `2^j <= a < 2^(j+1)` and prefix matches `prefVal`
    have ha_lt_pow : a < 2 ^ (P.j + 1) := by
      by_contra hge
      have hge' : 2 ^ (P.j + 1) ≤ a := not_lt.mp hge
      have ha_lt_Lak : a < 2 ^ (P.La * P.k) := by
        have hsum_lt : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ idx < n, f idx < 2 ^ P.k) →
            ∑ idx ∈ Finset.range n, f idx * 2 ^ (idx * P.k) < 2 ^ (n * P.k) := by
          intro n; induction n with
          | zero => intro _ _; simp
          | succ n ih =>
            intro f hf; rw [Finset.sum_range_succ, show (n + 1) * P.k =
              n * P.k + P.k by ring, pow_add]
            have h1 := ih f (fun idx hidx => hf idx (by omega))
            have h2 : f n + 1 ≤ 2 ^ P.k := hf n (by omega)
            have h3 : (f n + 1) * 2 ^ (n * P.k) ≤ 2 ^ P.k * 2 ^ (n * P.k) :=
              Nat.mul_le_mul_right _ h2
            linarith
        exact hsum_lt P.La _ (fun idx hidx => by
          simp only [lt_of_lt_of_le hidx P.La_le_L, ↓reduceDIte]; exact ha_lt _)
      -- Take MSB `pos = Nat.log 2 a`: `j + 1 <= pos < La * k`, so `a.testBit pos = true`,
      -- contradicting `hA_cond`!
      set pos := Nat.log 2 a
      have hpos_ge : P.j + 1 ≤ pos := Nat.le_log_of_pow_le (by norm_num) hge'
      have hpos_lt : pos < P.La * P.k :=
        (Nat.log_lt_iff_lt_pow (by norm_num) (by
          have : 0 < 2 ^ (P.j + 1) := Nat.two_pow_pos _; omega)).mpr ha_lt_Lak
      have hbit_true : a.testBit pos = true := by
        have ha_pos : 0 < a := by have : 0 < 2 ^ (P.j + 1) := Nat.two_pow_pos _; omega
        have hlo : 2 ^ pos ≤ a := Nat.pow_log_le_self 2 (by omega)
        have hhi : a < 2 ^ (pos + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
        have hdiv : a / 2 ^ pos = 1 := by
          have h1 : 1 ≤ a / 2 ^ pos := Nat.div_pos hlo (Nat.two_pow_pos pos)
          have h2 : a / 2 ^ pos < 2 := by
            rw [pow_succ] at hhi; exact Nat.div_lt_of_lt_mul (by linarith)
          omega
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
      have hell_lt : pos / P.k < P.La := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hell_L : pos / P.k < P.L := lt_of_lt_of_le hell_lt P.La_le_L
      let ell : Fin P.L := ⟨pos / P.k, hell_L⟩
      let bit : Fin P.k := ⟨pos % P.k, Nat.mod_lt pos P.hk⟩
      have hpos_eq : ell.val * P.k + bit.val = pos := by
        dsimp only [ell, bit]; rw [mul_comm]; exact Nat.div_add_mod pos P.k
      have hc := hA_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell :=
        P.equivIn.apply_symm_apply ell
      dsimp only at hc
      rw [hidx] at hc
      have hell_lt' : ell.val < P.La := hell_lt
      simp only [hell_lt', ↓reduceIte] at hc
      have hfalse := (hc.2 bit).2.1 (by omega)
      rw [ha_rec ell, limbVal_testBit P.k a ell.val bit.isLt, hpos_eq, hbit_true] at hfalse
      exact Bool.noConfusion hfalse
    have ha_ge_pow : 2 ^ P.j ≤ a := by
      have hell_lt : P.j / P.k < P.La := by unfold FourierCarryParams.La; omega
      have hell_L : P.j / P.k < P.L := lt_of_lt_of_le hell_lt P.La_le_L
      let ell : Fin P.L := ⟨P.j / P.k, hell_L⟩
      let bit : Fin P.k := ⟨P.j % P.k, Nat.mod_lt P.j P.hk⟩
      have hj_eq : ell.val * P.k + bit.val = P.j := by
        dsimp only [ell, bit]; rw [mul_comm]; exact Nat.div_add_mod P.j P.k
      have hc := hA_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell :=
        P.equivIn.apply_symm_apply ell
      dsimp only at hc
      rw [hidx] at hc
      have hell_lt' : ell.val < P.La := hell_lt
      simp only [hell_lt', ↓reduceIte] at hc
      have htrue := (hc.2 bit).1 hj_eq
      rw [ha_rec ell, limbVal_testBit P.k a ell.val bit.isLt, hj_eq] at htrue
      by_contra hlt
      have hfalse := Nat.testBit_lt_two_pow (not_le.mp hlt)
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    have ha_pref : a / 2 ^ (P.d - prefLen) = prefVal := by
      have ha_lt_d : a < 2 ^ P.d :=
        lt_of_lt_of_le ha_lt_pow
          (Nat.pow_le_pow_right (by norm_num) (by have := P.hjd; have := P.hd; omega))
      rw [div_two_pow_eq_iff_testBit hpref hpv ha_lt_d]
      intro pos hpos hge
      by_cases hle_j : pos ≤ P.j
      · have hell_lt : pos / P.k < P.La := by
          unfold FourierCarryParams.La
          have : pos / P.k ≤ P.j / P.k := Nat.div_le_div_right hle_j
          omega
        have hell_L : pos / P.k < P.L := lt_of_lt_of_le hell_lt P.La_le_L
        let ell : Fin P.L := ⟨pos / P.k, hell_L⟩
        let bit : Fin P.k := ⟨pos % P.k, Nat.mod_lt pos P.hk⟩
        have hpos_eq : ell.val * P.k + bit.val = pos := by
          dsimp only [ell, bit]; rw [mul_comm]; exact Nat.div_add_mod pos P.k
        have hc := hA_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
        have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell :=
          P.equivIn.apply_symm_apply ell
        dsimp only at hc
        rw [hidx] at hc
        have hell_lt' : ell.val < P.La := hell_lt
        simp only [hell_lt', ↓reduceIte] at hc
        have hbit := (hc.2 bit).2.2 (by omega) (by omega)
        rw [ha_rec ell, limbVal_testBit P.k a ell.val bit.isLt, hpos_eq] at hbit
        exact hbit
      · have hgt_j : P.j < pos := not_le.mp hle_j
        rw [hA_hi_pref ⟨pos, hpos⟩ hgt_j hge]
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le ha_lt_pow (Nat.pow_le_pow_right (by norm_num) hgt_j))
    have ha_mem : a ∈ targetSet := by
      simp only [targetSet, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨ha_ge_pow, ha_lt_pow⟩, ⟨b, hmul.symm⟩, ha_pref⟩
    have hb_eq_div : b = N / a := by
      have ha_pos : 0 < a := lt_of_lt_of_le (Nat.two_pow_pos P.j) ha_ge_pow
      rw [← hmul, Nat.mul_div_cancel_left b ha_pos]
    -- Show `x = fcCanonicalAssign P N a` on every edge `e`
    have hx_eq : x = fcCanonicalAssign P N a := by
      funext e
      rcases e with ⟨st, i, t, bit⟩
      cases st with
      | A =>
        have hcol : (fun u => recZ .A (P.idxIn i u)) =
            fun u => (limbVal P.k a (P.idxIn i u).val : ZMod P.mod) := by
          funext u; rw [← ZMod.natCast_zmod_val (recZ .A _)]; exact congrArg Nat.cast (ha_rec _)
        have hw_eq : word .A i t =
          (P.fcFwd1 (fun u => (limbVal P.k a (P.idxIn i u).val : ZMod P.mod)) i t).val := by
          have hz := hword_from_rec .A i t
          rw [hcol] at hz
          have hval := congrArg ZMod.val hz
          rwa [ZMod.val_natCast_of_lt (hword_lt .A i t)] at hval
        have hbits_eq : (fun b' : Fin P.w => x ⟨.A, i, t, b'⟩) = natToBits P.w (word .A i t) :=
          (natToBits_bitsToNat _).symm
        have hb_eval := congrFun hbits_eq bit
        rw [hw_eq] at hb_eval
        exact hb_eval
      | B =>
        have hcol : (fun u => recZ .B (P.idxIn i u)) =
            fun u => (limbVal P.k (N / a) (P.idxIn i u).val : ZMod P.mod) := by
          funext u; rw [← ZMod.natCast_zmod_val (recZ .B _),
            ← hb_eq_div]; exact congrArg Nat.cast (hb_rec _)
        have hw_eq : word .B i t =
          (P.fcFwd1 (fun u => (limbVal P.k (N / a) (P.idxIn i u).val : ZMod P.mod)) i t).val := by
          have hz := hword_from_rec .B i t
          rw [hcol] at hz
          have hval := congrArg ZMod.val hz
          rwa [ZMod.val_natCast_of_lt (hword_lt .B i t)] at hval
        have hbits_eq : (fun b' : Fin P.w => x ⟨.B, i, t, b'⟩) = natToBits P.w (word .B i t) :=
          (natToBits_bitsToNat _).symm
        have hb_eval := congrFun hbits_eq bit
        rw [hw_eq] at hb_eval
        exact hb_eval
      | K =>
        have hcol : (fun u => recZ .K (P.idxIn i u)) =
            fun u => (P.fcCarrySeq a (N / a) ((P.idxIn i u).val + 1) : ZMod P.mod) := by
          funext u; rw [← ZMod.natCast_zmod_val (recZ .K _),
            ← hb_eq_div]; exact congrArg Nat.cast (hK_rec _)
        have hw_eq : word .K i t =
          (P.fcFwd1 (fun u => (P.fcCarrySeq a (N / a) ((P.idxIn i u).val +
            1) : ZMod P.mod)) i t).val := by
          have hz := hword_from_rec .K i t
          rw [hcol] at hz
          have hval := congrArg ZMod.val hz
          rwa [ZMod.val_natCast_of_lt (hword_lt .K i t)] at hval
        have hbits_eq : (fun b' : Fin P.w => x ⟨.K, i, t, b'⟩) = natToBits P.w (word .K i t) :=
          (natToBits_bitsToNat _).symm
        have hb_eval := congrFun hbits_eq bit
        rw [hw_eq] at hb_eval
        exact hb_eval
    rw [hdec_eq]
    exact ⟨ha_mem, hx_eq⟩
  -- Left inverse `decodeA (fcCanonicalAssign P N p) = p` for `p in targetSet`
  have hdecode_canon : ∀ p ∈ targetSet, decodeA (fcCanonicalAssign P N p) = p := by
    intro p hp
    simp only [targetSet, Finset.mem_filter, Finset.mem_Ico] at hp
    have hp_hi := hp.1.2
    have hp_lt_Lak : p < 2 ^ (P.La * P.k) :=
      lt_of_lt_of_le hp_hi (Nat.pow_le_pow_right (by norm_num) P.j_lt_La_mul_k)
    conv_rhs => rw [← sum_limbVal_eq P.k P.La p hp_lt_Lak]
    unfold decodeA
    refine Finset.sum_congr rfl (fun ell hell => ?_)
    rw [Finset.mem_range] at hell
    have hell_L : ell < P.L := lt_of_lt_of_le hell P.La_le_L
    simp only [hell_L, ↓reduceDIte]
    congr 1
    let i : Fin P.L2 := ⟨ell % P.L2, Nat.mod_lt _ P.L2_pos⟩
    let u : Fin P.L1 := ⟨ell / P.L2, Nat.div_lt_of_lt_mul (P.L2_mul_L1.symm ▸ hell_L)⟩
    have hf : (fun t : Fin P.L1 =>
        (bitsToNat (fun b : Fin P.w => fcCanonicalAssign P N p ⟨.A, i, t, b⟩) : ZMod P.mod)) =
        P.fcFwd1 (fun u' => (limbVal P.k p (P.idxIn i u').val : ZMod P.mod)) i := by
      funext t
      have hw : bitsToNat (fun b : Fin P.w => fcCanonicalAssign P N p ⟨.A, i, t, b⟩) =
          (P.fcFwd1 (fun u' => (limbVal P.k p (P.idxIn i u').val : ZMod P.mod)) i t).val := by
        have hbits : (fun b : Fin P.w => fcCanonicalAssign P N p ⟨.A, i, t, b⟩) =
            natToBits P.w
              (P.fcFwd1 (fun u' => (limbVal P.k p (P.idxIn i u').val : ZMod P.mod)) i t).val := by
          funext bit; rfl
        rw [hbits]
        exact bitsToNat_natToBits (lt_of_lt_of_le (P.fcFwd1 _ i t).val_lt P.mod_le_two_pow_w)
      rw [hw, ZMod.natCast_zmod_val]
    rw [hf, P.fcInvFwd1_fcFwd1]
    have hidx : (P.idxIn i u).val = ell := Nat.mod_add_div ell P.L2
    rw [hidx]
    exact ZMod.val_natCast_of_lt (lt_trans (limbVal_lt _ _ _) P.two_pow_k_lt_mod)
  -- Conclude `G.Z = targetSet.card` via `Finset.card_bij`!
  let canon (p : ℕ) : G.E → Bool := fcCanonicalAssign P N p
  change (Finset.univ.filter (fun x : G.E → Bool => G.validAssign x)).card = targetSet.card
  symm
  refine Finset.card_bij (fun p _ => canon p) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hcanon_valid p hp⟩
  · intro p1 hp1 p2 hp2 heq
    have h1 := congrArg decodeA heq
    rwa [hdecode_canon p1 hp1, hdecode_canon p2 hp2] at h1
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hmem, heq⟩ := hvalid_unique x hx.2
    exact ⟨decodeA x, hmem, heq.symm⟩

/-- **Exact Sum over Bit-Length Slices `j in {1, ..., d - 2}`:**
For EVERY `d >= 3`, EVERY `N in [2^(d-1), 2^d)`, and ANY family of valid slice parameters
`Ps j`, summing `Z(G_j)` over `1 <= j <= d - 2` equals the exact count of ALL nontrivial
divisors `1 < p < N` of `N` matching prefix `(prefLen, prefVal)`! -/
theorem fourierCarryFactor_sum_j_eq_all_divisors {d N prefLen prefVal : ℕ}
    (hd : 3 ≤ d) (hN_lo : 2 ^ (d - 1) ≤ N) (hN_hi : N < 2 ^ d)
    (hpref : prefLen ≤ d) (hpv : prefVal < 2 ^ prefLen)
    (Ps : (j : ℕ) → 1 ≤ j → j ≤ d - 2 → FourierCarryParams)
    (hPd : ∀ j hj1 hjd, (Ps j hj1 hjd).d = d)
    (hPj : ∀ j hj1 hjd, (Ps j hj1 hjd).j = j) :
    (∑ j ∈ (Finset.Icc 1 (d - 2)).attach,
        (fourierCarryFactorBTN (Ps j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2)
          N prefLen prefVal).Z) =
      ((Finset.Ioo 1 N).filter (fun p => p ∣ N ∧ p / 2 ^ (d - prefLen) = prefVal)).card := by
  have hZ : ∀ j : {x // x ∈ Finset.Icc 1 (d - 2)},
      (fourierCarryFactorBTN (Ps j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2)
        N prefLen prefVal).Z =
      ((Finset.Ico (2 ^ j.1) (2 ^ (j.1 + 1))).filter
        (fun p => p ∣ N ∧ p / 2 ^ (d - prefLen) = prefVal)).card := by
    intro j
    set P := Ps j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2
    have h1 := hPd j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2
    have h2 := hPj j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2
    have hpar := fourierCarryFactor_parsimonious P N prefLen prefVal
      (by rwa [h1]) (by rwa [h1]) hpv
    rw [h1, h2] at hpar
    exact hpar
  simp_rw [hZ]
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc,
      Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioo]
    constructor
    · rintro ⟨j, ⟨hj1, hjd⟩, ⟨hp_lo, hp_hi⟩, hdvd, hpr⟩
      have h1 : 2 ≤ 2 ^ j :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
      have h2 : 2 ^ (j + 1) ≤ 2 ^ (d - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact ⟨⟨by omega, by omega⟩, hdvd, hpr⟩
    · rintro ⟨⟨hp1, hpN⟩, hdvd, hpr⟩
      -- Since `p | N`, `1 < p < N < 2^d`, we have `N / p >= 2`, so `2 * p <= N < 2^d`, hence `p <
      -- 2^(d - 1)`.
      have hp_lt_half : p < 2 ^ (d - 1) := by
        obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          by_contra hlt
          have hq1 : q = 0 ∨ q = 1 := by omega
          rcases hq1 with rfl | rfl
          · have : 0 < 2 ^ (d - 1) := Nat.two_pow_pos _; omega
          · omega
        have h2p : 2 * p < 2 * 2 ^ (d - 1) := by
          rw [← pow_succ', show d - 1 + 1 = d by omega]
          calc 2 * p ≤ p * q := by nlinarith
            _ = N := hq.symm
            _ < 2 ^ d := hN_hi
        omega
      refine ⟨Nat.log 2 p, ⟨?_, ?_⟩, ⟨Nat.pow_log_le_self 2 (by omega),
        Nat.lt_pow_succ_log_self (by norm_num) p⟩, hdvd, hpr⟩
      · exact Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ p)
      · have hlt : Nat.log 2 p < d - 1 :=
          (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hp_lt_half
        omega
  · intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp1 hp2
    have hval_ne : j1.1 ≠ j2.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have : 2 ^ (j1.1 + 1) ≤ 2 ^ j2.1 := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (j2.1 + 1) ≤ 2 ^ j1.1 := Nat.pow_le_pow_right (by norm_num) hgt
      omega

/-! ### 7. Unconditional Schedules: `6.00 d + 4 d^(2/3)`, `s^(9/10)`, and `delta_0 = 1/4` Regime -/

lemma le_mul_ceil_div_fc {x m : ℕ} (hm : 0 < m) : x ≤ ((x + m - 1) / m) * m := by
  have h1 := Nat.div_add_mod (x + m - 1) m
  have h2 := Nat.mod_lt (x + m - 1) hm
  rw [mul_comm] at h1; omega

private lemma le_two_pow_pred_fc : ∀ μ : ℕ, 2 ≤ μ → μ ≤ 2 ^ (μ - 1) := by
  intro μ hμ
  induction μ with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have h1 := ih hn
      have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      simp only [Nat.add_sub_cancel]; omega
    · have : n = 1 := by omega
      subst this; norm_num

/-- Universal builder from any `μ >= 2` with `k = ceil(d / L)`
and `m = ceil((2k+μ)/halfL)*halfL`. -/
@[expose] def mkFCParams (d j μ : ℕ) (hd : 3 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2) (hμ : 2 ≤ μ) :
    FourierCarryParams :=
  let L := 2 ^ μ
  let halfL := 2 ^ (μ - 1)
  let k := (d + L - 1) / L
  let m := ((2 * k + μ + halfL - 1) / halfL) * halfL
  have hk_pos : 1 ≤ k :=
    Nat.div_pos (by have : 1 ≤ L := Nat.one_le_two_pow; omega) (Nat.two_pow_pos μ)
  have hLk : d ≤ L * k := by
    have := le_mul_ceil_div_fc (x := d) (m := L) (Nat.two_pow_pos μ)
    rwa [mul_comm] at this
  have hm_ge : 2 * k + μ ≤ m := le_mul_ceil_div_fc (Nat.two_pow_pos _)
  { d := d
    j := j
    μ := μ
    k := k
    m := m
    hd := hd
    hj1 := hj1
    hjd := hjd
    hμ := hμ
    hk := hk_pos
    hLk := hLk
    hm_bound := by
      -- Prove `min(La, Lb) <= halfL = 2^(μ-1)`, hence `min * 2^(2k) <= 2^(2k + μ - 1) <= 2^m`.
      have hmin : min (1 + j / k) ((d - j + k - 1) / k) ≤ halfL := by
        set q1 := j / k
        set r1 := j % k
        set q2 := (d - j) / k
        set r2 := (d - j) % k
        have h1 : k * q1 + r1 = j := Nat.div_add_mod j k
        have h2 : k * q2 + r2 = d - j := Nat.div_add_mod (d - j) k
        have hr2 : r2 < k := Nat.mod_lt (d - j) hk_pos
        have hLb : (d - j + k - 1) / k = if r2 = 0 then q2 else q2 + 1 := by
          by_cases hr : r2 = 0
          · simp only [hr, ↓reduceIte]
            have hnum : d - j + k - 1 = (k - 1) + k * q2 := by omega
            rw [hnum, Nat.add_mul_div_left _ _ hk_pos, Nat.div_eq_of_lt (by omega : k -
              1 < k), zero_add]
          · simp only [hr, ↓reduceIte]
            have hnum : d - j + k - 1 = (r2 - 1) + k * (q2 + 1) := by
              rw [Nat.mul_add, mul_one]; omega
            rw [hnum, Nat.add_mul_div_left _ _ hk_pos, Nat.div_eq_of_lt (by omega : r2 -
              1 < k), zero_add]
        have hsum_d : (q1 + q2) * k + r1 + r2 = d := by
          calc (q1 + q2) * k + r1 + r2 = (k * q1 + r1) + (k * q2 + r2) := by ring
            _ = j + (d - j) := by rw [h1, h2]
            _ = d := by omega
        have hsum : (1 + q1) + (d - j + k - 1) / k - 1 ≤ L := by
          rw [hLb]
          split_ifs with hr
          · have hmul : (q1 + q2) * k ≤ L * k := by omega
            have hle : q1 + q2 ≤ L := Nat.le_of_mul_le_mul_right hmul hk_pos
            have heq : 1 + q1 + q2 - 1 = q1 + q2 := by
              rw [Nat.add_comm 1 q1, Nat.add_assoc, Nat.add_comm 1 q2, ← Nat.add_assoc,
                Nat.add_sub_cancel]
            rw [heq]; exact hle
          · have hmul : (q1 + q2) * k < L * k := by omega
            have hlt : q1 + q2 < L := Nat.lt_of_mul_lt_mul_right hmul
            have heq : 1 + q1 + (q2 + 1) - 1 = q1 + q2 + 1 := by
              rw [Nat.add_comm 1 q1, ← Nat.add_assoc, Nat.add_sub_cancel]; ring
            rw [heq]; exact hlt
        have h2half : 2 * halfL = L := by
          unfold halfL L
          rw [← pow_succ', show μ - 1 + 1 = μ by omega]
        omega
      calc min (1 + j / k) ((d - j + k - 1) / k) * 2 ^ (2 * k)
          ≤ 2 ^ (μ - 1) * 2 ^ (2 * k) := Nat.mul_le_mul_right _ hmin
        _ = 2 ^ (μ - 1 + 2 * k) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    hm_ge4 := by omega
    hm_dvd := dvd_mul_left _ _ }

/-- Universal edge-count upper bound for `mkFCParams` whenever `μ >= 3` (`L >= 8`):
`edgeCount <= 6 * d + 4 * L^2`. -/
lemma mkFCParams_edgeCount_le {d j μ : ℕ} (hd : 3 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (hμ3 : 3 ≤ μ) (N prefLen prefVal : ℕ) :
    let P := mkFCParams d j μ hd hj1 hjd (by omega)
    (fourierCarryFactorBTN P N prefLen prefVal).edgeCount ≤ 6 * d + 4 * P.L ^ 2 := by
  intro P
  rw [fc_edgeCount_eq]
  have hLk_le : P.L * P.k ≤ d + P.L := by
    have h1 : P.k * P.L ≤ d + P.L - 1 := Nat.div_mul_le_self (d + P.L - 1) P.L
    rw [mul_comm] at h1; omega
  have hw_le : P.w ≤ 2 * P.k + P.μ + P.halfL := by
    unfold FourierCarryParams.w
    have hm_le : P.m ≤ 2 * P.k + P.μ + P.halfL - 1 :=
      Nat.div_mul_le_self (2 * P.k + P.μ + P.halfL - 1) P.halfL
    have := P.halfL_pos; omega
  have h2half := P.two_mul_halfL
  have hμ_le_half : P.μ ≤ P.halfL := le_two_pow_pred_fc P.μ P.hμ
  have hL8 : 8 ≤ P.L := by
    unfold FourierCarryParams.L
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ μ := Nat.pow_le_pow_right (by norm_num) hμ3
  have h1 : 3 * P.L * P.w ≤ 6 * (P.L * P.k) + 3 * P.L * P.μ + 3 * P.L * P.halfL := by
    calc 3 * P.L * P.w ≤ 3 * P.L * (2 * P.k + P.μ + P.halfL) := Nat.mul_le_mul_left _ hw_le
      _ = 6 * (P.L * P.k) + 3 * P.L * P.μ + 3 * P.L * P.halfL := by ring
  have h2 : 3 * P.L * P.μ + 3 * P.L * P.halfL ≤ 3 * P.L ^ 2 := by
    have hA : 3 * P.L * P.μ ≤ 3 * P.L * P.halfL := Nat.mul_le_mul_left (3 * P.L) hμ_le_half
    have hB : 3 * P.L * P.halfL + 3 * P.L * P.halfL = 3 * P.L ^ 2 := by rw [← h2half]; ring
    omega
  have h3 : 6 * P.L ≤ P.L ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right P.L (by omega)
  omega

/-- **Optimal `L ~ d^(1/3)` Schedule (`fcOptimalParams`):**
Achieves `6.00 d + 4 d^(2/3)`, `< 7 d` and `maxDeg^10 <= edgeCount^9` for ALL `d >= 2^10`,
and `< 6.1 d` for ALL `d >= 2^18`. -/
@[expose] def fcOptimalParams (d j : ℕ) (hd : 3 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2) :
    FourierCarryParams :=
  mkFCParams d j (max 2 (Nat.log 2 d / 3)) hd hj1 hjd (le_max_left 2 _)

/-- **Headline Theorem 2A (`6.00 d + 4 d^(2/3)`, `< 7 d`, and `maxDeg <= ceil(s^(9/10))` for ALL `d
>= 2^10`):** -/
theorem fcOptimal_bounds {d j : ℕ} (hd : 2 ^ 10 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (N prefLen prefVal : ℕ) :
    let P := fcOptimalParams d j (by omega) hj1 hjd
    let G := fourierCarryFactorBTN P N prefLen prefVal
    G.IsProperTwoColoring ∧
    G.edgeCount ≤ 6 * d + 4 * P.L ^ 2 ∧
    (G.edgeCount : ℝ) ≤ 6 * (d : ℝ) + 4 * (d : ℝ) ^ ((2 : ℝ) / 3) ∧
    G.edgeCount < 7 * d ∧
    G.maxDeg ^ 10 ≤ G.edgeCount ^ 9 ∧
    G.maxDeg ≤ Nat.ceil ((G.edgeCount : ℝ) ^ ((9 : ℝ) / 10)) := by
  intro P G
  have hlog : 10 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) hd
  have hμ_eq : P.μ = Nat.log 2 d / 3 := max_eq_right (by omega)
  have hμ3 : 3 ≤ P.μ := by omega
  have hL8 : 8 ≤ P.L := by
    unfold FourierCarryParams.L
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ P.μ := Nat.pow_le_pow_right (by norm_num) hμ3
  have hL3_le : P.L ^ 3 ≤ d := by
    unfold FourierCarryParams.L; rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_log_le_self 2 (by omega))
  have hd_lt : d < 8 * P.L ^ 3 := by
    unfold FourierCarryParams.L; rw [← pow_mul, show 8 = 2 ^ 3 by norm_num, ← pow_add]
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) d)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hE_le : G.edgeCount ≤ 6 * d + 4 * P.L ^ 2 :=
    mkFCParams_edgeCount_le (by omega) hj1 hjd hμ3 N prefLen prefVal
  have hE_lt7 : G.edgeCount < 7 * d := by
    have h4L2 : 4 * P.L ^ 2 < P.L ^ 3 := by
      rw [show P.L ^ 3 = P.L * P.L ^ 2 by ring]
      have hpos : 0 < P.L ^ 2 := by positivity
      nlinarith
    omega
  have hE_real : (G.edgeCount : ℝ) ≤ 6 * (d : ℝ) + 4 * (d : ℝ) ^ ((2 : ℝ) / 3) := by
    have hL2_r : ((P.L ^ 2 : ℕ) : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) / 3) := by
      have hL0 : (0 : ℝ) ≤ (P.L : ℝ) := Nat.cast_nonneg _
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      have hcub : ((P.L : ℝ) ^ 2) ^ (3 : ℝ) ≤ ((d : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul hd0, show (2 : ℝ) / 3 * 3 = 2 by norm_num,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]
        have h1 : (P.L : ℝ) ^ 3 ≤ (d : ℝ) := by exact_mod_cast hL3_le
        have h2 : ((P.L : ℝ) ^ 3) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        calc ((P.L : ℝ) ^ 2) ^ 3 = ((P.L : ℝ) ^ 3) ^ 2 := by ring
          _ ≤ (d : ℝ) ^ 2 := h2
      have hbase :=
        (Real.rpow_le_rpow_iff (by positivity) (Real.rpow_nonneg hd0 _) (by norm_num)).mp hcub
      simpa [Nat.cast_pow] using hbase
    have hcast : (G.edgeCount : ℝ) ≤ 6 * (d : ℝ) + 4 * ((P.L ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hE_le
    linarith
  -- Degree bound via exact identity `G.edgeCount = P.L1 * G.maxDeg`!
  have hE_eq_L1D : G.edgeCount = P.L1 * G.maxDeg := by
    rw [fc_edgeCount_eq, fc_maxDeg_eq, ← P.L1_mul_L2]; ring
  have hdeg_le_L19 : G.maxDeg ≤ P.L1 ^ 9 := by
    have hE_lt : G.edgeCount < 56 * P.L ^ 3 := by omega
    have hL5 : 56 * P.L ^ 3 ≤ P.L ^ 5 := by
      have h56 : 56 ≤ P.L ^ 2 := by nlinarith
      calc 56 * P.L ^ 3 ≤ P.L ^ 2 * P.L ^ 3 := Nat.mul_le_mul_right _ h56
        _ = P.L ^ 5 := by ring
    have hL10 : P.L ^ 5 ≤ P.L1 ^ 10 := by
      calc P.L ^ 5 ≤ (P.L1 ^ 2) ^ 5 := Nat.pow_le_pow_left P.L_le_L1_sq 5
        _ = P.L1 ^ 10 := by ring
    have hmul : P.L1 * G.maxDeg ≤ P.L1 * P.L1 ^ 9 := by
      rw [← hE_eq_L1D, ← pow_succ']
      change G.edgeCount ≤ P.L1 ^ 10
      omega
    exact Nat.le_of_mul_le_mul_left hmul P.L1_pos
  have hpow10 : G.maxDeg ^ 10 ≤ G.edgeCount ^ 9 := by
    rw [hE_eq_L1D, mul_pow, pow_succ']
    exact Nat.mul_le_mul_right (G.maxDeg ^ 9) hdeg_le_L19
  have hceil910 : G.maxDeg ≤ Nat.ceil ((G.edgeCount : ℝ) ^ ((9 : ℝ) / 10)) := by
    have hreal : (G.maxDeg : ℝ) ≤ (G.edgeCount : ℝ) ^ ((9 : ℝ) / 10) := by
      have ha0 : (0 : ℝ) ≤ G.maxDeg := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ G.edgeCount := Nat.cast_nonneg _
      have hr : ((G.maxDeg : ℝ) ^ (10 : ℕ)) ≤ (G.edgeCount : ℝ) ^ (9 : ℕ) := by
        exact_mod_cast hpow10
      have hr' : (G.maxDeg : ℝ) ^ (10 : ℝ) ≤ ((G.edgeCount : ℝ) ^ ((9 : ℝ) / 10)) ^ (10 : ℝ) := by
        rw [← Real.rpow_mul hb0, show (9 : ℝ) / 10 * 10 = 9 by norm_num,
          show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]; exact hr
      exact (Real.rpow_le_rpow_iff ha0 (Real.rpow_nonneg hb0 _) (by norm_num)).mp hr'
    exact_mod_cast le_trans hreal (Nat.le_ceil _)
  exact ⟨fc_isProperTwoColoring P N prefLen prefVal, hE_le, hE_real, hE_lt7, hpow10, hceil910⟩

/-- **Headline Theorem 2B (`< 6.1 * d` Bipartite Edge Count for ALL `d >= 2^18`):** -/
theorem fcOptimal_edgeCount_lt_6_1d {d j : ℕ} (hd : 2 ^ 18 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (N prefLen prefVal : ℕ) :
    let P := fcOptimalParams d j (by omega) hj1 hjd
    let G := fourierCarryFactorBTN P N prefLen prefVal
    10 * G.edgeCount < 61 * d ∧ (G.edgeCount : ℝ) < 6.1 * (d : ℝ) := by
  intro P G
  have hlog : 18 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) hd
  have hμ_eq : P.μ = Nat.log 2 d / 3 := max_eq_right (by omega)
  have hμ6 : 6 ≤ P.μ := by omega
  have hL64 : 64 ≤ P.L := by
    unfold FourierCarryParams.L
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ P.μ := Nat.pow_le_pow_right (by norm_num) hμ6
  have hL3_le : P.L ^ 3 ≤ d := by
    unfold FourierCarryParams.L; rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_log_le_self 2 (by omega))
  have hE_le : G.edgeCount ≤ 6 * d + 4 * P.L ^ 2 :=
    mkFCParams_edgeCount_le (by omega) hj1 hjd (by omega) N prefLen prefVal
  have h40 : 40 * P.L ^ 2 < P.L ^ 3 := by
    rw [show P.L ^ 3 = P.L * P.L ^ 2 by ring]
    have hpos : 0 < P.L ^ 2 := by positivity
    nlinarith
  have h10 : 10 * G.edgeCount < 61 * d := by omega
  refine ⟨h10, ?_⟩
  have hcast : (10 : ℝ) * (G.edgeCount : ℝ) < 61 * (d : ℝ) := by exact_mod_cast h10
  linarith

private lemma two_mul_add_eight_le_two_pow : ∀ s : ℕ, 5 ≤ s → 2 * s + 8 ≤ 2 ^ s := by
  intro s hs
  induction s with
  | zero => omega
  | succ n ih =>
    by_cases hn : 5 ≤ n
    · have h1 := ih hn
      rw [pow_succ']
      omega
    · have : n = 4 := by omega
      subst this; norm_num

/-- **Mission Epsilon `delta_0 = 1/4` Low-Degree Schedule (`fcLowDegParams`):**
Sets `mu = (log_2 d) / 2 - log_2(log_2 d) - 1`, giving `L ~ d^(1/2) / log_2 d`,
`edgeCount < 6.02 * d`, `maxDeg <= 14 * d^(3/4) * sqrt(log_2 d)`, and parallel multiplicity
`mu_max = w <= 10 * sqrt(d) * log_2 d` for ALL `d >= 2^16`! -/
def fcLowDegParams (d j : ℕ) (hd : 2 ^ 16 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2) :
    FourierCarryParams :=
  let B := Nat.log 2 d
  let s := Nat.log 2 B
  let μ := B / 2 - s - 1
  have hμ3 : 3 ≤ μ := by
    have hB16 : 16 ≤ B := Nat.le_log_of_pow_le (by norm_num) hd
    have hs4 : 4 ≤ s := Nat.le_log_of_pow_le (by norm_num) hB16
    by_cases hs5 : 5 ≤ s
    · have hpow := two_mul_add_eight_le_two_pow s hs5
      have hle : 2 ^ s ≤ B := Nat.pow_log_le_self 2 (by omega)
      omega
    · have hs_eq : s = 4 := by omega
      omega
  mkFCParams d j μ (by omega) hj1 hjd (by omega)

/-- **Headline Theorem 3 (Mission Epsilon `delta_0 = 1/4` Regime Bounds for ALL `d >= 2^16`):**
Simultaneously proves strict 2-coloring, `< 6.02 * d` edge count (`64 * edgeCount < 385 * d`),
`maxDeg <= 14 * d^(3/4) * sqrt(log_2 d)`, and parallel-edge multiplicity
`w <= 10 * sqrt(d) * log_2 d`! -/
theorem fcLowDeg_bounds {d j : ℕ} (hd : 2 ^ 16 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (N prefLen prefVal : ℕ) :
    let P := fcLowDegParams d j hd hj1 hjd
    let G := fourierCarryFactorBTN P N prefLen prefVal
    G.IsProperTwoColoring ∧
    64 * G.edgeCount < 385 * d ∧
    G.edgeCount < 7 * d ∧
    G.maxDeg ^ 4 ≤ 14 ^ 4 * d ^ 3 * (Nat.log 2 d) ^ 2 ∧
    (G.maxDeg : ℝ) ≤ 14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (Nat.log 2 d) ∧
    P.w ^ 2 ≤ 10 ^ 2 * d * (Nat.log 2 d) ^ 2 ∧
    (P.w : ℝ) ≤ 10 * Real.sqrt d * (Nat.log 2 d) := by
  intro P G
  set B := Nat.log 2 d
  set s := Nat.log 2 B
  have hB16 : 16 ≤ B := Nat.le_log_of_pow_le (by norm_num) hd
  have hs4 : 4 ≤ s := Nat.le_log_of_pow_le (by norm_num) hB16
  have hμ3 : 3 ≤ P.μ := by
    change 3 ≤ B / 2 - s - 1
    by_cases hs5 : 5 ≤ s
    · have hpow := two_mul_add_eight_le_two_pow s hs5
      have hle : 2 ^ s ≤ B := Nat.pow_log_le_self 2 (by omega)
      omega
    · have : s = 4 := by omega
      omega
  have hμ_eq : P.μ = B / 2 - s - 1 := rfl
  -- Upper bound: `L^2 * B^2 < d`
  have hL2B2_lt : P.L ^ 2 * B ^ 2 < d := by
    have hB_lt : B < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
    have hLB : P.L * B < 2 ^ (B / 2) := by
      calc P.L * B < 2 ^ P.μ * 2 ^ (s + 1) := Nat.mul_lt_mul_of_pos_left hB_lt P.L_pos
        _ = 2 ^ (P.μ + (s + 1)) := (pow_add 2 _ _).symm
        _ = 2 ^ (B / 2) := by congr 1; omega
    have hsq : P.L ^ 2 * B ^ 2 < (2 ^ (B / 2)) ^ 2 := by
      rw [← mul_pow]; exact Nat.pow_lt_pow_left hLB (by norm_num)
    have h2B : (2 ^ (B / 2)) ^ 2 ≤ d := by
      rw [← pow_mul]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        (Nat.pow_log_le_self 2 (by omega))
    exact lt_of_lt_of_le hsq h2B
  -- Lower bound: `d < 16 * L^2 * B^2`
  have hd_lt_16 : d < 16 * P.L ^ 2 * B ^ 2 := by
    have h2s_le : 2 ^ s ≤ B := Nat.pow_log_le_self 2 (by omega)
    have hd_lt : d < 2 ^ (B + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
    have hexp : B + 1 ≤ 4 + 2 * P.μ + 2 * s := by omega
    calc d < 2 ^ (B + 1) := hd_lt
      _ ≤ 2 ^ (4 + 2 * P.μ + 2 * s) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 16 * (2 ^ P.μ) ^ 2 * (2 ^ s) ^ 2 := by
          rw [pow_add, pow_add, show 2 ^ 4 = 16 by norm_num, pow_mul', pow_mul']
      _ ≤ 16 * P.L ^ 2 * B ^ 2 :=
          Nat.mul_le_mul_left (16 * P.L ^ 2) (Nat.pow_le_pow_left h2s_le 2)
  have hE_le : G.edgeCount ≤ 6 * d + 4 * P.L ^ 2 :=
    mkFCParams_edgeCount_le (by omega) hj1 hjd hμ3 N prefLen prefVal
  have h256 : 256 * P.L ^ 2 < d := by
    have hBsq : 256 ≤ B ^ 2 := by nlinarith
    calc 256 * P.L ^ 2 = P.L ^ 2 * 256 := by ring
      _ ≤ P.L ^ 2 * B ^ 2 := Nat.mul_le_mul_left _ hBsq
      _ < d := hL2B2_lt
  have hE64 : 64 * G.edgeCount < 385 * d := by omega
  have hE7 : G.edgeCount < 7 * d := by omega
  -- Max degree bound: `maxDeg^4 <= 14^4 * d^3 * B^2`
  have hE_eq_L1D : G.edgeCount = P.L1 * G.maxDeg := by
    rw [fc_edgeCount_eq, fc_maxDeg_eq, ← P.L1_mul_L2]; ring
  have hdeg4 : G.maxDeg ^ 4 ≤ 14 ^ 4 * d ^ 3 * B ^ 2 := by
    have h1 : P.L * G.maxDeg ^ 2 ≤ 49 * d ^ 2 := by
      calc P.L * G.maxDeg ^ 2 ≤ P.L1 ^ 2 * G.maxDeg ^ 2 := Nat.mul_le_mul_right _ P.L_le_L1_sq
        _ = (P.L1 * G.maxDeg) ^ 2 := by ring
        _ = G.edgeCount ^ 2 := by rw [hE_eq_L1D]
        _ ≤ (7 * d) ^ 2 := Nat.pow_le_pow_left (le_of_lt hE7) 2
        _ = 49 * d ^ 2 := by ring
    have h2 : P.L ^ 2 * G.maxDeg ^ 4 ≤ 49 ^ 2 * d ^ 4 := by
      calc P.L ^ 2 * G.maxDeg ^ 4 = (P.L * G.maxDeg ^ 2) ^ 2 := by ring
        _ ≤ (49 * d ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 49 ^ 2 * d ^ 4 := by ring
    have h3 : d * G.maxDeg ^ 4 ≤ d * (14 ^ 4 * d ^ 3 * B ^ 2) := by
      calc d * G.maxDeg ^ 4 ≤ (16 * P.L ^ 2 * B ^ 2) * G.maxDeg ^ 4 :=
            Nat.mul_le_mul_right _ (le_of_lt hd_lt_16)
        _ = 16 * B ^ 2 * (P.L ^ 2 * G.maxDeg ^ 4) := by ring
        _ ≤ 16 * B ^ 2 * (49 ^ 2 * d ^ 4) := Nat.mul_le_mul_left _ h2
        _ = d * (14 ^ 4 * d ^ 3 * B ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hdeg_real : (G.maxDeg : ℝ) ≤ 14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (B : ℝ) := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
    have hrhs0 : (0 : ℝ) ≤ 14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (B : ℝ) := by positivity
    have hpow4 : (G.maxDeg : ℝ) ^ (4 : ℕ) ≤
      (14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (B : ℝ)) ^ (4 : ℕ) := by
      have hcalc : (14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (B : ℝ)) ^ (4 : ℕ) =
          14 ^ 4 * (d : ℝ) ^ 3 * (B : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow]
        have hd3 : ((d : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (d : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd0, show (3 : ℝ) / 4 * ((4 : ℕ) : ℝ) =
            3 by norm_num,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hB2 : (Real.sqrt (B : ℝ)) ^ (4 : ℕ) = (B : ℝ) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hB0]
        rw [hd3, hB2]
      rw [hcalc]
      exact_mod_cast hdeg4
    have hpow4' : (G.maxDeg : ℝ) ^ (4 : ℝ) ≤
      (14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (B : ℝ)) ^ (4 : ℝ) := by
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hpow4
    exact (Real.rpow_le_rpow_iff (Nat.cast_nonneg _) hrhs0 (by norm_num)).mp hpow4'
  -- Parallel multiplicity bound: `w^2 <= 10^2 * d * B^2`
  have hw2 : P.w ^ 2 ≤ 10 ^ 2 * d * B ^ 2 := by
    have h3Lw : 3 * P.L * P.w ≤ 7 * d := by
      rw [← fc_edgeCount_eq P N prefLen prefVal]; exact le_of_lt hE7
    have hsq : 9 * P.L ^ 2 * P.w ^ 2 ≤ 49 * d ^ 2 := by
      calc 9 * P.L ^ 2 * P.w ^ 2 = (3 * P.L * P.w) ^ 2 := by ring
        _ ≤ (7 * d) ^ 2 := Nat.pow_le_pow_left h3Lw 2
        _ = 49 * d ^ 2 := by ring
    have hmul : 9 * d * P.w ^ 2 ≤ 9 * d * (10 ^ 2 * d * B ^ 2) := by
      calc 9 * d * P.w ^ 2 ≤ 9 * (16 * P.L ^ 2 * B ^ 2) * P.w ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 (le_of_lt hd_lt_16))
        _ = 16 * B ^ 2 * (9 * P.L ^ 2 * P.w ^ 2) := by ring
        _ ≤ 16 * B ^ 2 * (49 * d ^ 2) := Nat.mul_le_mul_left _ hsq
        _ = 784 * d ^ 2 * B ^ 2 := by ring
        _ ≤ 900 * d ^ 2 * B ^ 2 := by nlinarith
        _ = 9 * d * (10 ^ 2 * d * B ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hw_real : (P.w : ℝ) ≤ 10 * Real.sqrt (d : ℝ) * (B : ℝ) := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    have hrhs0 : (0 : ℝ) ≤ 10 * Real.sqrt (d : ℝ) * (B : ℝ) := by positivity
    have hsq : (P.w : ℝ) ^ 2 ≤ (10 * Real.sqrt (d : ℝ) * (B : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd0]
      exact_mod_cast hw2
    nlinarith [sq_nonneg ((10 * Real.sqrt (d : ℝ) * (B : ℝ)) - (P.w : ℝ))]
  exact ⟨fc_isProperTwoColoring P N prefLen prefVal, hE64, hE7, hdeg4, hdeg_real, hw2, hw_real⟩

/-! ### Concrete Non-Degenerate Intended-Domain Witness -/

private example :
    let P : FourierCarryParams :=
      { d := 4, j := 1, μ := 2, k := 1, m := 4,
        hd := by norm_num, hj1 := by norm_num, hjd := by norm_num,
        hμ := by norm_num, hk := by norm_num, hLk := by norm_num,
        hm_bound := by norm_num, hm_ge4 := by norm_num, hm_dvd := by norm_num }
    (fourierCarryFactorBTN P 15 0 0).Z = 1 ∧ (fourierCarryFactorBTN P 15 0 0).edgeCount = 60 := by
  intro P
  constructor
  · rw [fourierCarryFactor_parsimonious P 15 0 0 (by norm_num) (by norm_num) (by norm_num)]
    decide
  · rw [fc_edgeCount_eq]
    norm_num [P, FourierCarryParams.L, FourierCarryParams.w]

end Papers.unconditional_subexp_factoring.FourierCarryBTN
