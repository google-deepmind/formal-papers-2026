/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2608_30945.RAM.IO.Scan
public import Papers.arxiv_2608_30945.RAM.Weighted.Layout

import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD
import Papers.arxiv_2608_30945.RAM.IO.InputDefs

/-!
# Input parsing and initial table setup for Algorithm 4 on the word RAM

Defines `dedupKeep` (left-to-right deduplication matching `List.eraseDups`), decomposes
`Data.init I.limbWords` into its input slices (`InputSlices`), and implements the first five
passes of `GLWState` initialization:

1. `initHdrCode`: reads `N, ℓ, n, k`, computes `st = N + 1` and header slots `0..13`.
2. `initAliveCode`: sets `alive[v] = v`, `isAlive[v] = 1` for `0 ≤ v < n`.
3. `initTermsCode`: copies `I.terminals` into `term[0..k-1]` and marks `isTerm[t] = 1`.
4. `initCapsCode`: records pointers to the `k` length-prefixed capacities in `O(k)` instructions.
5. `initWtsCode`: records pointers to the `n` length-prefixed weights in `O(n)` instructions.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

open Cslib.WordRAM

/-! ## Deduplication helper (for `normalize` and `contractInto`) -/

/-- Left-to-right deduplication skipping elements already marked in `seen`. -/
@[expose] def dedupKeep (seen : ℕ → Bool) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    if seen x then dedupKeep seen xs else x :: dedupKeep (fun y => seen y || y == x) xs

/-- `dedupKeep seen l` equals `(l.filter fun x => !seen x).eraseDups`. -/
theorem dedupKeep_eq_eraseDups :
    ∀ (l : List ℕ) (seen : ℕ → Bool),
      dedupKeep seen l = (l.filter fun x => !seen x).eraseDups
  | [], _ => rfl
  | x :: xs, seen => by
    simp only [dedupKeep, List.filter_cons]
    cases hs : seen x with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact dedupKeep_eq_eraseDups xs seen
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.eraseDups_cons,
        dedupKeep_eq_eraseDups xs (fun y => seen y || y == x), List.filter_filter]
      congr 2
      refine List.filter_congr fun y _ => ?_
      cases seen y <;> cases (y == x) <;> rfl

/-- `dedupKeep` starting from an all-false marker equals `List.eraseDups`. -/
theorem dedupKeep_false (l : List ℕ) : dedupKeep (fun _ => false) l = l.eraseDups := by
  rw [dedupKeep_eq_eraseDups]
  simp only [Bool.not_false, List.filter_true]

/-- Cons step of `dedupKeep` composed with `List.filter`. -/
theorem dedupKeep_filter_cons (p : ℕ → Bool) (seen : ℕ → Bool) (x : ℕ) (xs : List ℕ) :
    dedupKeep seen ((x :: xs).filter p) =
      if p x && !seen x then x :: dedupKeep (fun y => seen y || y == x) (xs.filter p)
      else dedupKeep seen (xs.filter p) := by
  simp only [List.filter_cons]
  cases hp : p x <;> cases hs : seen x <;>
    simp only [dedupKeep, hs, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]

/-! ## Reading `Data.init I.limbWords` -/

/-- Cumulative word length of a list of base-`2 ^ ℓ` encoded numbers. -/
@[expose] def encodedSum (ℓ : ℕ) (xs : List ℕ) : ℕ :=
  (xs.flatMap (encodeNum ℓ)).length

/-- Offset of the `i`-th encoded number inside `xs.flatMap (encodeNum ℓ)`;
alias of `RAM.IO.encodeNumOffset`. -/
abbrev encodedOff := RAM.IO.encodeNumOffset

/-- `encodedOff ℓ xs 0 = 0`. -/
theorem encodedOff_zero (ℓ : ℕ) (xs : List ℕ) : encodedOff ℓ xs 0 = 0 :=
  RAM.IO.encodeNumOffset_zero ℓ xs

/-- `encodedOff ℓ xs xs.length = encodedSum ℓ xs`. -/
theorem encodedOff_length (ℓ : ℕ) (xs : List ℕ) :
    encodedOff ℓ xs xs.length = encodedSum ℓ xs :=
  RAM.IO.encodeNumOffset_length ℓ xs

/-- Stepping `encodedOff` by one entry adds `(encodeNum ℓ xs[i]).length`. -/
theorem encodedOff_succ {ℓ : ℕ} {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    encodedOff ℓ xs (i + 1) = encodedOff ℓ xs i + (encodeNum ℓ xs[i]).length := by
  rw [encodedOff, RAM.IO.encodeNumOffset_succ hi, length_encodeNum]
  dsimp only [RAM.Lib.numDigits]; omega

/-- Every prefix `encodedOff ℓ xs k` is at most `encodedSum ℓ xs`. -/
theorem encodedOff_le_sum (ℓ : ℕ) (xs : List ℕ) (k : ℕ) :
    encodedOff ℓ xs k ≤ encodedSum ℓ xs :=
  RAM.IO.encodeNumOffset_le ℓ xs k

/-- Every entry `xs[i]` of a `flatMap (encodeNum ℓ)` block is held at `base + encodedOff ℓ xs i`. -/
theorem holdsNum_of_flatMap {mem : ℕ → ℕ} {base ℓ : ℕ} {xs : List ℕ}
    (h : Block.HoldsList base (xs.flatMap (encodeNum ℓ)) mem) {i : ℕ} (hi : i < xs.length) :
    HoldsNum mem (base + encodedOff ℓ xs i) ℓ xs[i] :=
  RAM.IO.holdsNum_of_holdsList_flatMap h hi

/-- Start address of capacities in `Data.init I.limbWords`. -/
abbrev capInBase (I : WeightedInstance) : ℕ := 4 + I.terminals.length
/-- Start address of weights in `Data.init I.limbWords`. -/
abbrev wtInBase (I : WeightedInstance) : ℕ :=
  capInBase I + encodedSum I.limbWidth I.capacities
/-- Start address of out-degrees in `Data.init I.limbWords`. -/
abbrev degInBase (I : WeightedInstance) : ℕ :=
  wtInBase I + encodedSum I.limbWidth I.weights
/-- Start address of flat edge list in `Data.init I.limbWords`. -/
abbrev edgeInBase (I : WeightedInstance) : ℕ :=
  degInBase I + I.n

/-- Total length of `I.limbWords`. -/
theorem limbWords_length_eq (I : WeightedInstance) :
    I.limbWords.length + 1 = edgeInBase I + I.m := by
  have h := RAM.IO.WeightedInstance.limbWords_length_eq I
  unfold edgeInBase degInBase wtInBase capInBase encodedSum
  omega

/-- Decomposing `Block.HoldsList 1 I.limbWords mem` into its constituent input slices. -/
structure InputSlices (I : WeightedInstance) (mem : ℕ → ℕ) : Prop where
  len_eq : mem 0 = I.limbWords.length
  limb_width_eq : mem 1 = I.limbWidth
  n_eq : mem 2 = I.n
  k_eq : mem 3 = I.terminals.length
  terms : Block.HoldsList 4 I.terminals mem
  caps : Block.HoldsList (capInBase I) (I.capacities.flatMap (encodeNum I.limbWidth)) mem
  wts : Block.HoldsList (wtInBase I) (I.weights.flatMap (encodeNum I.limbWidth)) mem
  degs : Block.HoldsList (degInBase I) (I.adj.map List.length) mem
  edges : Block.HoldsList (edgeInBase I) I.adj.flatten mem

/-- `Data.init I.limbWords` satisfies `InputSlices I`. -/
theorem inputSlices_init {r : ℕ} (I : WeightedInstance) :
    InputSlices I (Data.init I.limbWords : Data r).mem := by
  have h1 := Block.holdsList_init (r := r) I.limbWords
  unfold WeightedInstance.limbWords at h1
  rw [Block.holdsList_cons_iff, Block.holdsList_cons_iff, Block.holdsList_cons_iff,
    Block.holdsList_append_iff, Block.holdsList_append_iff, Block.holdsList_append_iff,
    Block.holdsList_append_iff] at h1
  rcases h1 with ⟨hL, hN, hK, ⟨⟨⟨⟨hT, hC⟩, hW⟩, hD⟩, hE⟩⟩
  refine ⟨rfl, hL, hN, hK, hT, hC, ?_, ?_, ?_⟩
  · have ha : 4 + (I.terminals ++ I.capacities.flatMap (encodeNum I.limbWidth)).length =
        wtInBase I := by
      simp only [wtInBase, capInBase, encodedSum, List.length_append]; omega
    exact ha ▸ hW
  · have ha : 4 + (I.terminals ++ I.capacities.flatMap (encodeNum I.limbWidth) ++
        I.weights.flatMap (encodeNum I.limbWidth)).length = degInBase I := by
      simp only [degInBase, wtInBase, capInBase, encodedSum, List.length_append]; omega
    exact ha ▸ hD
  · have ha : 4 + (I.terminals ++ I.capacities.flatMap (encodeNum I.limbWidth) ++
        I.weights.flatMap (encodeNum I.limbWidth) ++ I.adj.map List.length).length =
        edgeInBase I := by
      simp only [edgeInBase, degInBase, wtInBase, capInBase, encodedSum, List.length_append,
        List.length_map, WeightedInstance.n]; omega
    exact ha ▸ hE

/-- Every cell at or above `I.limbWords.length + 1` in `Data.init I.limbWords` is `0`. -/
theorem init_mem_eq_zero_ge {r : ℕ} (I : WeightedInstance) {p : ℕ}
    (hp : I.limbWords.length + 1 ≤ p) : (Data.init I.limbWords : Data r).mem p = 0 := by
  cases p with
  | zero => omega
  | succ q =>
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      Option.getD_none]

/-- Frame lemma: writes at addresses `≥ I.limbWords.length + 1` preserve `InputSlices I`. -/
theorem InputSlices.frame {I : WeightedInstance} {mem mem' : ℕ → ℕ} (h : InputSlices I mem)
    (heq : ∀ p < I.limbWords.length + 1, mem' p = mem p) : InputSlices I mem' := by
  have htot := limbWords_length_eq I
  have htot' : I.limbWords.length + 1 =
      4 + I.terminals.length + encodedSum I.limbWidth I.capacities +
        encodedSum I.limbWidth I.weights + I.n + I.m := by
    simpa only [edgeInBase, degInBase, wtInBase, capInBase] using htot
  have h2 : ∀ a b, a + b ≤ I.limbWords.length + 1 → ∀ p, a ≤ p → p < a + b → mem' p = mem p :=
    fun _ _ hab p _ hp => heq p (by omega)
  refine ⟨(heq 0 (by omega)).trans h.len_eq, (heq 1 (by omega)).trans h.limb_width_eq,
    (heq 2 (by omega)).trans h.n_eq, (heq 3 (by omega)).trans h.k_eq,
    h.terms.frame (h2 _ _ (by omega)),
    h.caps.frame (h2 _ _ (by
      dsimp only [capInBase]; rw [← encodedSum]; omega)),
    h.wts.frame (h2 _ _ (by
      dsimp only [wtInBase, capInBase]; rw [← encodedSum]; omega)),
    h.degs.frame (h2 _ _ (by
      simp only [List.length_map]
      dsimp only [degInBase, wtInBase, capInBase, WeightedInstance.n] at htot' ⊢; omega)),
    h.edges.frame (h2 _ _ (by rw [length_flatten_eq_numEdges]; exact le_of_eq htot.symm))⟩

/-! ## Register file for `initStateCode` (`Fin 24`) -/

namespace InitReg
/-- Output: header base `st = I.limbWords.length + 1`. -/
abbrev rSt : Fin 24 := ⟨0, by decide⟩
/-- Output: frontier `fr = stateEnd st n m`. -/
abbrev rFr : Fin 24 := ⟨1, by decide⟩
/-- Vertex count `n`. -/
abbrev rN : Fin 24 := ⟨2, by decide⟩
/-- Terminal count `k`. -/
abbrev rK : Fin 24 := ⟨3, by decide⟩
/-- Limb width `ℓ`. -/
abbrev rLimbW : Fin 24 := ⟨4, by decide⟩
/-- Input scan pointer. -/
abbrev rPtr : Fin 24 := ⟨5, by decide⟩
/-- Input degrees base. -/
abbrev rDegIn : Fin 24 := ⟨6, by decide⟩
/-- Input edges base. -/
abbrev rEdgeIn : Fin 24 := ⟨7, by decide⟩
/-- Edge buffer capacity `I.m`. -/
abbrev rCapE : Fin 24 := ⟨8, by decide⟩
/-- Outer loop index. -/
abbrev rI : Fin 24 := ⟨9, by decide⟩
/-- Inner loop index. -/
abbrev rJ : Fin 24 := ⟨10, by decide⟩
/-- CSR output edge cursor. -/
abbrev rOutIdx : Fin 24 := ⟨11, by decide⟩
/-- Input flat edge cursor. -/
abbrev rInIdx : Fin 24 := ⟨12, by decide⟩
/-- Deduplication timestamp. -/
abbrev rStamp : Fin 24 := ⟨13, by decide⟩
/-- Scratch register 1. -/
abbrev rT1 : Fin 24 := ⟨14, by decide⟩
/-- Scratch register 2. -/
abbrev rT2 : Fin 24 := ⟨15, by decide⟩
/-- Scratch register 3. -/
abbrev rT3 : Fin 24 := ⟨16, by decide⟩
/-- Scratch register 4. -/
abbrev rT4 : Fin 24 := ⟨17, by decide⟩
/-- Current raw out-degree. -/
abbrev rDeg : Fin 24 := ⟨18, by decide⟩
/-- Cached array base 1. -/
abbrev rB1 : Fin 24 := ⟨19, by decide⟩
/-- Constant `0`. -/
abbrev rC0 : Fin 24 := ⟨20, by decide⟩
/-- Constant `1`. -/
abbrev rC1 : Fin 24 := ⟨21, by decide⟩
/-- Constant `2`. -/
abbrev rC2 : Fin 24 := ⟨22, by decide⟩
/-- Cached array base 2. -/
abbrev rB2 : Fin 24 := ⟨23, by decide⟩
end InitReg

section InitParseCode
open InitReg

/-- Phase 1: read `N, ℓ, n, k`, compute `st = N + 1` and write header words `0..13`. -/
@[expose] def initHdrCode : Code .standard 24 :=
  ram[
    rC0 ← #0;
    rC1 ← #1;
    rC2 ← #2;
    rSt ← *rC0;
    rSt ← rSt + rC1;
    rLimbW ← *rC1;
    rN ← *rC2;
    rT1 ← #3;
    rK ← *rT1;
    rT1 ← rSt;
    *rT1 ← rN;
    rT1 ← rT1 + rC1;
    *rT1 ← rLimbW;
    rT1 ← rT1 + rC1;
    *rT1 ← rN;
    rB1 ← #16;
    rB1 ← rSt + rB1;
    rT1 ← rT1 + rC1;
    *rT1 ← rB1;
    rB1 ← rB1 + rN;
    rT1 ← rT1 + rC1;
    *rT1 ← rB1;
    rT1 ← rT1 + rC1;
    *rT1 ← rK;
    rB1 ← rB1 + rN;
    rT1 ← rT1 + rC1;
    *rT1 ← rB1;
    rB1 ← rB1 + rN;
    rT1 ← rT1 + rC1;
    *rT1 ← rB1;
    rB1 ← rB1 + rN;
    rT1 ← rT1 + rC1;
    *rT1 ← rB1;
    rB1 ← rB1 + rN;
    rT1 ← rT1 + rC1;
    *rT1 ← rB1;
    rB1 ← rB1 + rN;
    rT1 ← rT1 + rC1;
    *rT1 ← rB1;
    rT2 ← rB1 + rN;
    rB1 ← rT2 + rN;
    rT1 ← rT1 + rC1;
    *rT1 ← rB1;
    rB1 ← rB1 + rN;
    rB1 ← rB1 + rC1;
    rT1 ← rT1 + rC1;
    *rT1 ← rB1;
    rT1 ← rT1 + rC1;
    *rT1 ← rT2
  ]

/-- Phase 2: initialize `alive[v] = v` and `isAlive[v] = 1` for `0 ≤ v < n`. -/
@[expose] def initAliveCode : Code .standard 24 :=
  ram[
    rT1 ← #3;
    rT1 ← rSt + rT1;
    rB1 ← *rT1;
    rT1 ← #4;
    rT1 ← rSt + rT1;
    rB2 ← *rT1;
    rI ← #0;
    while rI < rN do [
      rT1 ← rB1 + rI;
      *rT1 ← rI;
      rT1 ← rB2 + rI;
      *rT1 ← rC1;
      rI ← rI + rC1
    ]
  ]

/-- Phase 3: copy `I.terminals` into `term[0..k-1]` and mark `isTerm[t] = 1`. -/
@[expose] def initTermsCode : Code .standard 24 :=
  ram[
    rT1 ← #6;
    rT1 ← rSt + rT1;
    rB1 ← *rT1;
    rT1 ← #7;
    rT1 ← rSt + rT1;
    rB2 ← *rT1;
    rPtr ← #4;
    rI ← #0;
    while rI < rK do [
      rT2 ← *rPtr;
      rT1 ← rB1 + rI;
      *rT1 ← rT2;
      rT1 ← rB2 + rT2;
      *rT1 ← rC1;
      rPtr ← rPtr + rC1;
      rI ← rI + rC1
    ]
  ]

/-- Phase 4: scan `k` encoded capacities from `rPtr`, recording each address in `capPtr[0..k-1]`. -/
@[expose] def initCapsCode : Code .standard 24 :=
  ram[
    rT1 ← #8;
    rT1 ← rSt + rT1;
    rB1 ← *rT1;
    rI ← #0;
    while rI < rK do [
      rT1 ← rB1 + rI;
      *rT1 ← rPtr;
      rT2 ← rPtr + rC1;
      rT2 ← *rT2;
      rPtr ← rPtr + rC2;
      rPtr ← rPtr + rT2;
      rI ← rI + rC1
    ]
  ]

/-- Phase 5: scan `n` encoded weights from `rPtr`, recording each address in `wtPtr[0..n-1]`. -/
@[expose] def initWtsCode : Code .standard 24 :=
  ram[
    rT1 ← #9;
    rT1 ← rSt + rT1;
    rB1 ← *rT1;
    rI ← #0;
    while rI < rN do [
      rT1 ← rB1 + rI;
      *rT1 ← rPtr;
      rT2 ← rPtr + rC1;
      rT2 ← *rT2;
      rPtr ← rPtr + rC2;
      rPtr ← rPtr + rT2;
      rI ← rI + rC1
    ]
  ]

/-! ## Specifications of Phases 1–5 -/

/-- Postcondition of Phase 1 (`initHdrCode`): preserves the input slices, sets registers `rC0..rK`,
populates header words `st + 0 .. st + 13`, and leaves memory at or above `st + 14` zero. -/
structure InitHdrPost (I : WeightedInstance) (y : Data 24) : Prop where
  /-- Input array slices are preserved in memory. -/
  inputSlices : InputSlices I y.mem
  /-- Register `rC0` equals `0`. -/
  regs_rC0_eq : y.regs rC0 = 0
  /-- Register `rC1` equals `1`. -/
  regs_rC1_eq : y.regs rC1 = 1
  /-- Register `rC2` equals `2`. -/
  regs_rC2_eq : y.regs rC2 = 2
  /-- Register `rSt` equals `I.limbWords.length + 1`. -/
  regs_rSt_eq : y.regs rSt = I.limbWords.length + 1
  /-- Register `rLimbW` equals `I.limbWidth`. -/
  regs_rLimbW_eq : y.regs rLimbW = I.limbWidth
  /-- Register `rN` equals `I.n`. -/
  regs_rN_eq : y.regs rN = I.n
  /-- Register `rK` equals `I.terminals.length`. -/
  regs_rK_eq : y.regs rK = I.terminals.length
  /-- Header word `hdrN` equals `I.n`. -/
  hdr_n_eq : y.mem (I.limbWords.length + 1 + hdrN) = I.n
  /-- Header word `hdrLimbW` equals `I.limbWidth`. -/
  hdr_limb_width_eq : y.mem (I.limbWords.length + 1 + hdrLimbW) = I.limbWidth
  /-- Header word `hdrAliveLen` equals `I.n`. -/
  hdr_alive_len_eq : y.mem (I.limbWords.length + 1 + hdrAliveLen) = I.n
  /-- Header word `hdrAlivePtr` equals `aliveBase`. -/
  hdr_alive_ptr_eq : y.mem (I.limbWords.length + 1 + hdrAlivePtr) = aliveBase (I.limbWords.length +
    1)
  /-- Header word `hdrIsAlivePtr` equals `isAliveBase`. -/
  hdr_is_alive_ptr_eq : y.mem (I.limbWords.length + 1 + hdrIsAlivePtr) =
    isAliveBase (I.limbWords.length + 1) I.n
  /-- Header word `hdrK` equals `I.terminals.length`. -/
  hdr_k_eq : y.mem (I.limbWords.length + 1 + hdrK) = I.terminals.length
  /-- Header word `hdrTermPtr` equals `termBase`. -/
  hdr_term_ptr_eq : y.mem (I.limbWords.length + 1 + hdrTermPtr) =
    termBase (I.limbWords.length + 1) I.n
  /-- Header word `hdrIsTermPtr` equals `isTermBase`. -/
  hdr_is_term_ptr_eq : y.mem (I.limbWords.length + 1 + hdrIsTermPtr) =
    isTermBase (I.limbWords.length + 1) I.n
  /-- Header word `hdrCapPtr` equals `capPtrBase`. -/
  hdr_cap_ptr_eq : y.mem (I.limbWords.length + 1 + hdrCapPtr) =
    capPtrBase (I.limbWords.length + 1) I.n
  /-- Header word `hdrWtPtr` equals `wtPtrBase`. -/
  hdr_wt_ptr_eq : y.mem (I.limbWords.length + 1 + hdrWtPtr) =
    wtPtrBase (I.limbWords.length + 1) I.n
  /-- Header word `hdrPartPtr` equals `partBase`. -/
  hdr_part_ptr_eq : y.mem (I.limbWords.length + 1 + hdrPartPtr) =
    partBase (I.limbWords.length + 1) I.n
  /-- Header word `hdrOffPtr` equals `offBase`. -/
  hdr_off_ptr_eq : y.mem (I.limbWords.length + 1 + hdrOffPtr) =
    offBase (I.limbWords.length + 1) I.n
  /-- Header word `hdrEdgePtr` equals `edgeBase`. -/
  hdr_edge_ptr_eq : y.mem (I.limbWords.length + 1 + hdrEdgePtr) =
    edgeBase (I.limbWords.length + 1) I.n
  /-- Header word `hdrSeenPtr` equals `seenBase`. -/
  hdr_seen_ptr_eq : y.mem (I.limbWords.length + 1 + hdrSeenPtr) =
    seenBase (I.limbWords.length + 1) I.n
  /-- Every memory cell at or above `st + 14` is `0`. -/
  zero_above : ∀ p, I.limbWords.length + 1 + 14 ≤ p → y.mem p = 0

/-- Phase 1 spec: `initHdrCode` sets `rC0..rK` and writes header cells `st + 0 .. st + 13`. -/
theorem initHdrCode_spec {I : WeightedInstance} {w : ℕ}
    (hfit : Fits w (stateEnd (I.limbWords.length + 1) I.n I.m)) :
    ∃ y, ExecWithin w initHdrCode (Data.init I.limbWords) y 56 ∧
      InitHdrPost I y := by
  let st := I.limbWords.length + 1
  have hIn : InputSlices I (Data.init I.limbWords : Data 24).mem := inputSlices_init I
  have h0 : (Data.init I.limbWords : Data 24).mem 0 = I.limbWords.length := hIn.len_eq
  have h1 : (Data.init I.limbWords : Data 24).mem 1 = I.limbWidth := hIn.limb_width_eq
  have h2 : (Data.init I.limbWords : Data 24).mem 2 = I.n := hIn.n_eq
  have h3 : (Data.init I.limbWords : Data 24).mem 3 = I.terminals.length := hIn.k_eq
  have hf_le : ∀ v, v ≤ st + 17 + 9 * I.n + I.m → Fits w v := fun v hv =>
    hfit.of_le (by dsimp only [stateEnd]; exact hv)
  have hf16 : Fits w 16 := hf_le 16 (by omega)
  have hf_edge : Fits w (st + 16 + I.n + I.n + I.n + I.n + I.n + I.n + I.n + I.n + I.n + 1) :=
    hf_le _ (by omega)
  have hf_st13 : Fits w (st + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    hf_le _ (by omega)
  refine WP.exists_execWithin ?_
  unfold initHdrCode
  wram_exec [h0, h1, h2, h3, hf16, hf_edge, hf_st13]
  constructor
  case inputSlices =>
    exact hIn.frame fun p hp => by wram_simp [Nat.add_assoc]
  case zero_above =>
    intro p hp
    wram_simp [Nat.add_assoc]
    exact init_mem_eq_zero_ge (r := 24) (p := p) I (by omega)
  all_goals
    try dsimp only [st, hdrN, hdrLimbW, hdrAliveLen, hdrAlivePtr, hdrIsAlivePtr, hdrK, hdrTermPtr,
      hdrIsTermPtr, hdrCapPtr, hdrWtPtr, hdrPartPtr, hdrOffPtr, hdrEdgePtr, hdrSeenPtr,
      aliveBase, isAliveBase, termBase, isTermBase, capPtrBase, wtPtrBase, partBase,
      offBase, edgeBase, seenBase]
    wram_simp [Nat.add_assoc]
  all_goals omega

/-- Loop invariant for `initAliveCode`. -/
private structure InitAliveInv (st n : ℕ) (s z : Data 24) : Prop where
  regs_rSt_eq : z.regs rSt = st
  regs_rN_eq : z.regs rN = n
  regs_rC1_eq : z.regs rC1 = 1
  regs_rB1_eq : z.regs rB1 = aliveBase st
  regs_rB2_eq : z.regs rB2 = isAliveBase st n
  regs_rI_le : z.regs rI ≤ n
  alive : ∀ v < z.regs rI, z.mem (aliveBase st + v) = v
  is_alive : ∀ v < z.regs rI, z.mem (isAliveBase st n + v) = 1
  mem_frame : ∀ p, p < aliveBase st ∨ isAliveBase st n + n ≤ p → z.mem p = s.mem p
  reg_frame : ∀ r : Fin 24, r ≠ rI → r ≠ rT1 → r ≠ rB1 → r ≠ rB2 → z.regs r = s.regs r

/-- One iteration of the loop in `initAliveCode` preserves `InitAliveInv`. -/
private theorem initAliveBody_step {w st n capE : ℕ}
    (hfit : Fits w (stateEnd st n capE)) {s z : Data 24}
    (hIz : InitAliveInv st n s z) (hc : (Cond.lt rI rN).Holds z) :
    ∃ y, ExecWithin w
      ram[rT1 ← rB1 + rI; *rT1 ← rI; rT1 ← rB2 + rI; *rT1 ← rC1; rI ← rI + rC1] z y 5 ∧
      InitAliveInv st n s y ∧ n - y.regs rI < n - z.regs rI := by
  have hf_se : ∀ v, v ≤ st + 17 + 9 * n + capE → Fits w v :=
    fun v hv => hfit.of_le (by dsimp only [stateEnd]; exact hv)
  have hilt : z.regs rI < n := by simp only [Cond.Holds] at hc; have := hIz.regs_rN_eq; omega
  have hfa : Fits w (aliveBase st + z.regs rI) := hf_se _ (by dsimp only [aliveBase]; omega)
  have hfia : Fits w (isAliveBase st n + z.regs rI) := hf_se _ (by dsimp only [isAliveBase]; omega)
  have hfi1 : Fits w (z.regs rI + 1) := hf_se _ (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hIz.regs_rSt_eq, hIz.regs_rN_eq, hIz.regs_rC1_eq, hIz.regs_rB1_eq, hIz.regs_rB2_eq,
    hfa, hfia, hfi1]
  refine ⟨⟨by wram_simp [hIz.regs_rSt_eq], by wram_simp [hIz.regs_rN_eq],
                                              by wram_simp [hIz.regs_rC1_eq],
    by wram_simp [hIz.regs_rB1_eq], by wram_simp [hIz.regs_rB2_eq], by wram_simp; omega,
    fun v hv => ?_, fun v hv => ?_, fun p hp => ?_, fun r h1 h2 h3 h4 => ?_⟩,
    by wram_simp; omega⟩
  · wram_simp at hv; dsimp only [aliveBase, isAliveBase]
    by_cases hvi : v = z.regs rI
    · subst hvi; wram_simp
    · wram_simp; exact hIz.alive v (by omega)
  · wram_simp at hv; dsimp only [aliveBase, isAliveBase]
    by_cases hvi : v = z.regs rI
    · subst hvi; wram_simp
    · wram_simp; exact hIz.is_alive v (by omega)
  · dsimp only [aliveBase, isAliveBase] at hp ⊢
    rcases hp with h1 | h2
    · wram_simp; exact hIz.mem_frame p (Or.inl (by dsimp only [aliveBase]; omega))
    · wram_simp; exact hIz.mem_frame p (Or.inr (by dsimp only [isAliveBase]; omega))
  · wram_simp [h1, h2, h3, h4]; exact hIz.reg_frame r h1 h2 h3 h4

/-- Postcondition of Phase 2 (`initAliveCode`): populates `alive` with `[0..n-1]`, marks all
vertices alive in `isAlive`, and preserves outside memory and untouched registers. -/
structure InitAlivePost (st n : ℕ) (s y : Data 24) : Prop where
  /-- The `alive` array holds `List.range n`. -/
  holdsAlive : Block.HoldsList (aliveBase st) (List.range n) y.mem
  /-- Every vertex `v < n` has `isAlive[v] = 1`. -/
  is_alive_eq : ∀ v < n, y.mem (isAliveBase st n + v) = 1
  /-- Memory outside `[aliveBase st, isAliveBase st n + n)` is unchanged. -/
  mem_frame : ∀ p, p < aliveBase st ∨ isAliveBase st n + n ≤ p → y.mem p = s.mem p
  /-- Registers other than `rI`, `rT1`, `rB1`, and `rB2` are preserved. -/
  reg_frame : ∀ r : Fin 24, r ≠ rI → r ≠ rT1 → r ≠ rB1 → r ≠ rB2 → y.regs r = s.regs r

/-- Phase 2 spec: `initAliveCode` sets `alive[v] = v` and `isAlive[v] = 1` for `0 ≤ v < n`. -/
theorem initAliveCode_spec {w st n capE : ℕ}
    (hfit : Fits w (stateEnd st n capE)) {s : Data 24}
    (hrSt : s.regs rSt = st) (hrN : s.regs rN = n) (hrC1 : s.regs rC1 = 1)
    (hAP : s.mem (st + hdrAlivePtr) = aliveBase st)
    (hIAP : s.mem (st + hdrIsAlivePtr) = isAliveBase st n) :
    ∃ y, ExecWithin w initAliveCode s y (7 * n + 9) ∧
      InitAlivePost st n s y := by
  have hf4 : Fits w (st + 4) := hfit.of_le (by dsimp only [stateEnd]; omega)
  refine WP.exists_execWithin ?_
  unfold initAliveCode
  wram_exec [hrSt, hrN, hrC1, hAP, hIAP, hf4]
  refine WP.name fun z0 hz0 => ?_
  have hIz0 : InitAliveInv st n s z0 :=
    ⟨by rw [hz0]; wram_simp [hrSt], by rw [hz0]; wram_simp [hrN], by rw [hz0]; wram_simp [hrC1],
      by rw [hz0]; wram_simp, by rw [hz0]; wram_simp, by rw [hz0]; wram_simp; exact Nat.zero_le _,
      fun v hv => by rw [hz0] at hv; wram_simp at hv,
      fun v hv => by rw [hz0] at hv; wram_simp at hv,
      fun p _ => by rw [hz0]; wram_simp,
      fun r h1 h2 h3 h4 => by rw [hz0]; wram_simp [h1, h2, h3, h4]⟩
  obtain ⟨y, hyExec, hIy, hnot⟩ :=
    ExecWithin.loop_invariant (w := w) (cond := Cond.lt rI rN)
      (I := InitAliveInv st n s) (μ := fun z => n - z.regs rI) (T := 5)
      (fun _ hIz hc => initAliveBody_step hfit hIz hc) hIz0
  have hyI : y.regs rI = n := by
    simp only [Cond.Holds] at hnot; have := hIy.regs_rN_eq; have := hIy.regs_rI_le; omega
  have hmu : n - z0.regs rI = n := by rw [hz0]; wram_simp
  refine WP.of_execWithin (hyExec.mono (by rw [hmu])) ?_
  refine ⟨by omega, ⟨fun ⟨v, hv⟩ => ?_, fun v hv => hIy.is_alive v (by omega), hIy.mem_frame,
    hIy.reg_frame⟩⟩
  dsimp only [Block.read]
  simp only [List.length_range] at hv
  exact (hIy.alive v (by omega)).trans (List.getElem_range (by omega)).symm

/-- Loop invariant for `initTermsCode`. -/
private structure InitTermsInv (I : WeightedInstance) (st : ℕ) (s z : Data 24) : Prop where
  regs_rSt_eq : z.regs rSt = st
  regs_rK_eq : z.regs rK = I.terminals.length
  regs_rC1_eq : z.regs rC1 = 1
  regs_rB1_eq : z.regs rB1 = termBase st I.n
  regs_rB2_eq : z.regs rB2 = isTermBase st I.n
  regs_rI_le : z.regs rI ≤ I.terminals.length
  regs_rPtr_eq : z.regs rPtr = 4 + z.regs rI
  terms : ∀ i (hi : i < I.terminals.length), i < z.regs rI →
    z.mem (termBase st I.n + i) = I.terminals[i]
  is_term : ∀ v < I.n, z.mem (isTermBase st I.n + v) =
    if v ∈ I.terminals.take (z.regs rI) then 1 else 0
  mem_frame : ∀ p, p < termBase st I.n ∨ isTermBase st I.n + I.n ≤ p → z.mem p = s.mem p
  reg_frame : ∀ r : Fin 24, r ≠ rI → r ≠ rPtr → r ≠ rT1 → r ≠ rT2 → r ≠ rB1 → r ≠ rB2 →
    z.regs r = s.regs r

/-- One iteration of the loop in `initTermsCode` preserves `InitTermsInv`. -/
private theorem initTermsBody_step {I : WeightedInstance} {w st capE : ℕ}
    (hvalid : I.IsValid) (hfit : Fits w (stateEnd st I.n capE))
    (hst : I.limbWords.length + 1 ≤ st) {s z : Data 24} (hIn : InputSlices I s.mem)
    (hIz : InitTermsInv I st s z) (hc : (Cond.lt rI rK).Holds z) :
    ∃ y, ExecWithin w
      ram[rT2 ← *rPtr; rT1 ← rB1 + rI; *rT1 ← rT2; rT1 ← rB2 + rT2; *rT1 ← rC1;
        rPtr ← rPtr + rC1; rI ← rI + rC1] z y 7 ∧
      InitTermsInv I st s y ∧ I.terminals.length - y.regs rI < I.terminals.length - z.regs rI := by
  have hk_le : I.terminals.length ≤ I.n :=
    length_le_of_nodup_lt hvalid.data.terminals_nodup hvalid.data.terminals_lt
  have hf_se : ∀ v, v ≤ st + 17 + 9 * I.n + capE → Fits w v :=
    fun v hv => hfit.of_le (by dsimp only [stateEnd]; exact hv)
  have htot' : I.limbWords.length + 1 =
      4 + I.terminals.length + encodedSum I.limbWidth I.capacities +
        encodedSum I.limbWidth I.weights + I.n + I.m := by
    simpa only [edgeInBase, degInBase, wtInBase, capInBase] using limbWords_length_eq I
  have hilt : z.regs rI < I.terminals.length := by
    simp only [Cond.Holds] at hc; have := hIz.regs_rK_eq; omega
  have ht_lt : I.terminals[z.regs rI] < I.n :=
    hvalid.data.terminals_lt _ (List.getElem_mem hilt)
  have hread : z.mem (4 + z.regs rI) = I.terminals[z.regs rI] := by
    rw [hIz.mem_frame _ (Or.inl (by dsimp only [termBase]; omega))]
    exact hIn.terms.get (z.regs rI) hilt
  have hf1 : Fits w (termBase st I.n + z.regs rI) := hf_se _ (by dsimp only [termBase]; omega)
  have hf2 : Fits w (isTermBase st I.n + I.terminals[z.regs rI]) :=
    hf_se _ (by dsimp only [isTermBase]; omega)
  have hf3 : Fits w (4 + z.regs rI + 1) := hf_se _ (by omega)
  have hf4 : Fits w (z.regs rI + 1) := hf_se _ (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hIz.regs_rSt_eq, hIz.regs_rK_eq, hIz.regs_rC1_eq, hIz.regs_rB1_eq, hIz.regs_rB2_eq,
    hIz.regs_rPtr_eq, hread, hf1, hf2, hf3, hf4]
  refine ⟨⟨by wram_simp [hIz.regs_rSt_eq], by wram_simp [hIz.regs_rK_eq],
                                              by wram_simp [hIz.regs_rC1_eq],
    by wram_simp [hIz.regs_rB1_eq], by wram_simp [hIz.regs_rB2_eq], by wram_simp; omega,
       by wram_simp; omega,
    fun i hi hi' => ?_, fun v hv => ?_, fun p hp => ?_, fun r h1 h2 h3 h4 h5 h6 => ?_⟩,
    by wram_simp; omega⟩
  · wram_simp at hi'; dsimp only [termBase, isTermBase]
    by_cases hii : i = z.regs rI
    · subst hii; wram_simp
    · wram_simp; exact hIz.terms i hi (by omega)
  · dsimp only [termBase, isTermBase]; wram_simp
    rw [List.take_succ_eq_append_getElem hilt]
    by_cases hvt : v = I.terminals[z.regs rI]
    · subst hvt; wram_simp; simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
    · wram_simp; simp only [List.mem_append, List.mem_singleton, hvt,
      or_false]; exact hIz.is_term v hv
  · dsimp only [termBase, isTermBase] at hp ⊢
    rcases hp with h1 | h2
    · wram_simp; exact hIz.mem_frame p (Or.inl (by dsimp only [termBase]; omega))
    · wram_simp; exact hIz.mem_frame p (Or.inr (by dsimp only [isTermBase]; omega))
  · wram_simp [h1, h2, h3, h4, h5, h6]; exact hIz.reg_frame r h1 h2 h3 h4 h5 h6

/-- Postcondition of Phase 3 (`initTermsCode`): advances `rPtr` to `capInBase I`, populates `term`
and `isTerm`, and preserves outside memory and untouched registers. -/
structure InitTermsPost (I : WeightedInstance) (st : ℕ) (s y : Data 24) : Prop where
  /-- Input pointer `rPtr` advances to `capInBase I`. -/
  regs_rPtr_eq : y.regs rPtr = capInBase I
  /-- The `term` array holds `I.terminals`. -/
  holdsTerms : Block.HoldsList (termBase st I.n) I.terminals y.mem
  /-- `isTerm[v]` is `1` if `v ∈ I.terminals` and `0` otherwise. -/
  is_term_eq : ∀ v < I.n, y.mem (isTermBase st I.n + v) = if v ∈ I.terminals then 1 else 0
  /-- Memory outside `[termBase st I.n, isTermBase st I.n + I.n)` is unchanged. -/
  mem_frame : ∀ p, p < termBase st I.n ∨ isTermBase st I.n + I.n ≤ p → y.mem p = s.mem p
  /-- Registers other than `rI`, `rPtr`, `rT1`, `rT2`, `rB1`, and `rB2` are preserved. -/
  reg_frame : ∀ r : Fin 24, r ≠ rI → r ≠ rPtr → r ≠ rT1 → r ≠ rT2 → r ≠ rB1 → r ≠ rB2 →
    y.regs r = s.regs r

/-- Phase 3 spec: `initTermsCode` copies `I.terminals` into `term` and marks `isTerm`. -/
theorem initTermsCode_spec {I : WeightedInstance} {w st capE : ℕ}
    (hvalid : I.IsValid) (hfit : Fits w (stateEnd st I.n capE))
    (hst : I.limbWords.length + 1 ≤ st) {s : Data 24} (hIn : InputSlices I s.mem)
    (hrSt : s.regs rSt = st) (hrK : s.regs rK = I.terminals.length) (hrC1 : s.regs rC1 = 1)
    (hTP : s.mem (st + hdrTermPtr) = termBase st I.n)
    (hITP : s.mem (st + hdrIsTermPtr) = isTermBase st I.n)
    (hIT0 : ∀ v < I.n, s.mem (isTermBase st I.n + v) = 0) :
    ∃ y, ExecWithin w initTermsCode s y (9 * I.terminals.length + 10) ∧
      InitTermsPost I st s y := by
  have hf7 : Fits w (st + 7) := hfit.of_le (by dsimp only [stateEnd]; omega)
  refine WP.exists_execWithin ?_
  unfold initTermsCode
  wram_exec [hrSt, hrK, hrC1, hTP, hITP, hf7]
  refine WP.name fun z0 hz0 => ?_
  have hIz0 : InitTermsInv I st s z0 :=
    ⟨by rw [hz0]; wram_simp [hrSt], by rw [hz0]; wram_simp [hrK], by rw [hz0]; wram_simp [hrC1],
      by rw [hz0]; wram_simp, by rw [hz0]; wram_simp, by rw [hz0]; wram_simp; exact Nat.zero_le _,
      by rw [hz0]; wram_simp, fun i _ hi' => by rw [hz0] at hi'; wram_simp at hi',
      fun v hv => by
        rw [hz0]; wram_simp; simp only [List.take_zero, List.not_mem_nil, ↓reduceIte]
        exact hIT0 v hv,
      fun p _ => by rw [hz0]; wram_simp,
      fun r h1 h2 h3 h4 h5 h6 => by rw [hz0]; wram_simp [h1, h2, h3, h4, h5, h6]⟩
  obtain ⟨y, hyExec, hIy, hnot⟩ :=
    ExecWithin.loop_invariant (w := w) (cond := Cond.lt rI rK)
      (I := InitTermsInv I st s) (μ := fun z => I.terminals.length - z.regs rI) (T := 7)
      (fun _ hIz hc => initTermsBody_step hvalid hfit hst hIn hIz hc) hIz0
  have hyI : y.regs rI = I.terminals.length := by
    simp only [Cond.Holds] at hnot; have := hIy.regs_rK_eq; have := hIy.regs_rI_le; omega
  have hmu : I.terminals.length - z0.regs rI = I.terminals.length := by rw [hz0]; wram_simp
  refine WP.of_execWithin (hyExec.mono (by rw [hmu])) ?_
  refine ⟨by omega, ⟨by dsimp only [capInBase]; have := hIy.regs_rPtr_eq; omega,
    fun ⟨i, hi⟩ => hIy.terms i hi (by dsimp only at hi; omega),
    fun v hv => by
      simpa only [hyI, List.take_length] using hIy.is_term v hv, hIy.mem_frame, hIy.reg_frame⟩⟩

/-- Generic pointer-scan loop spec for `initCapsCode` and `initWtsCode`. -/
private theorem scanNumPtrs_spec {w ℓ inBase dst st n capE : ℕ} {xs : List ℕ}
    (hfit : Fits w (stateEnd st n capE))
    (hInBound : inBase + encodedSum ℓ xs ≤ st)
    (hDstBound : dst + xs.length ≤ stateEnd st n capE)
    (hDisj : st ≤ dst)
    {s : Data 24} (hList : Block.HoldsList inBase (xs.flatMap (encodeNum ℓ)) s.mem)
    (hrB1 : s.regs rB1 = dst) (hrPtr : s.regs rPtr = inBase)
    (hrI : s.regs rI = 0) (hr1 : s.regs rC1 = 1) (hr2 : s.regs rC2 = 2)
    (rLim : Fin 24) (hLimVal : s.regs rLim = xs.length)
    (hLimNe : rLim ≠ rI ∧ rLim ≠ rPtr ∧ rLim ≠ rT1 ∧ rLim ≠ rT2 ∧ rLim ≠ rB1) :
    ∃ y, ExecWithin w
        (ram[ while rI < rLim do [
          rT1 ← rB1 + rI; *rT1 ← rPtr; rT2 ← rPtr + rC1; rT2 ← *rT2;
          rPtr ← rPtr + rC2; rPtr ← rPtr + rT2; rI ← rI + rC1
        ] ])
        s y (9 * xs.length + 2) ∧
      y.regs rPtr = inBase + encodedSum ℓ xs ∧
      (∀ i < xs.length, y.mem (dst + i) = inBase + encodedOff ℓ xs i) ∧
      (∀ p, p < dst ∨ dst + xs.length ≤ p → y.mem p = s.mem p) ∧
      (∀ r : Fin 24, r ≠ rI → r ≠ rPtr → r ≠ rT1 → r ≠ rT2 → y.regs r = s.regs r) := by
  obtain ⟨hLimI, hLimPtr, hLimT1, hLimT2, _⟩ := hLimNe
  have hloop := ExecWithin.loop_invariant (w := w) (cond := Cond.lt rI rLim)
    (body := ram[
      rT1 ← rB1 + rI; *rT1 ← rPtr; rT2 ← rPtr + rC1; rT2 ← *rT2;
      rPtr ← rPtr + rC2; rPtr ← rPtr + rT2; rI ← rI + rC1
    ])
    (I := fun z =>
      z.regs rB1 = dst ∧ z.regs rLim = xs.length ∧ z.regs rC1 = 1 ∧ z.regs rC2 = 2 ∧
      z.regs rI ≤ xs.length ∧ z.regs rPtr = inBase + encodedOff ℓ xs (z.regs rI) ∧
      (∀ i < z.regs rI, z.mem (dst + i) = inBase + encodedOff ℓ xs i) ∧
      (∀ p, p < dst ∨ dst + xs.length ≤ p → z.mem p = s.mem p) ∧
      (∀ r : Fin 24, r ≠ rI → r ≠ rPtr → r ≠ rT1 → r ≠ rT2 → z.regs r = s.regs r))
    (μ := fun z => xs.length - z.regs rI) (T := 7) (x := s)
  obtain ⟨y, hyExec, hIy, hnot⟩ := hloop (by
    intro z ⟨hzB1, hzLim, hz1, hz2, hzIle, hzPtr, hzPtrs, hzFr, hzRegs⟩ hc
    have hilt : z.regs rI < xs.length := by simp only [Cond.Holds] at hc; omega
    have hnum := holdsNum_of_flatMap hList hilt
    have hstep := encodedOff_succ (ℓ := ℓ) hilt
    have hoff_le := encodedOff_le_sum ℓ xs (z.regs rI + 1)
    have hlt_dst : inBase + encodedOff ℓ xs (z.regs rI) + 1 < dst := by
      rw [length_encodeNum] at hstep; omega
    have hlen_read : z.mem (inBase + encodedOff ℓ xs (z.regs rI) + 1) =
        (Nat.digits (2 ^ ℓ) xs[z.regs rI]).length :=
      (hzFr _ (Or.inl hlt_dst)).trans hnum.len
    have hfDst : Fits w (dst + z.regs rI) := hfit.of_le (by omega)
    have hfPtrNext : Fits w (inBase + encodedOff ℓ xs (z.regs rI) + 2 +
        (Nat.digits (2 ^ ℓ) xs[z.regs rI]).length) :=
      hfit.of_le (by rw [length_encodeNum] at hstep; dsimp only [stateEnd] at hDstBound ⊢; omega)
    have hfI1 : Fits w (z.regs rI + 1) := hfit.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hzB1, hzLim, hz1, hz2, hzPtr, hlen_read, hfDst, hfPtrNext, hfI1]
    refine ⟨⟨by wram_simp [hzB1], by wram_simp [hzLim, hLimI, hLimPtr, hLimT1, hLimT2],
      by wram_simp [hz1], by wram_simp [hz2], by wram_simp; omega,
      by wram_simp; rw [hstep, length_encodeNum]; omega,
      fun i hi => ?_, fun p hp => ?_, fun r h1 h2 h3 h4 => ?_⟩, by wram_simp; omega⟩
    · wram_simp at hi
      by_cases hii : i = z.regs rI
      · subst hii; wram_simp
      · wram_simp; exact hzPtrs i (by omega)
    · rcases hp with h1 | h2
      · wram_simp; exact hzFr p (Or.inl h1)
      · wram_simp; exact hzFr p (Or.inr h2)
    · wram_simp [h1, h2, h3, h4]; exact hzRegs r h1 h2 h3 h4)
    ⟨hrB1, hLimVal, hr1, hr2, by rw [hrI]; exact Nat.zero_le _,
      by rw [hrI, encodedOff_zero, Nat.add_zero]; exact hrPtr,
      fun i hi => by rw [hrI] at hi; omega, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  rcases hIy with ⟨_, hyLim, _, _, hyIle, hyPtr, hyPtrs, hyFr, hyRegs⟩
  have hyI : y.regs rI = xs.length := by simp only [Cond.Holds] at hnot; omega
  rw [hyI, encodedOff_length] at hyPtr
  exact ⟨y, hyExec.mono (by rw [hrI]; omega), hyPtr, fun i hi => hyPtrs i (by omega), hyFr, hyRegs⟩

/-- Postcondition of Phase 4 (`initCapsCode`): advances `rPtr` to `wtInBase I`, records capacity
pointers in `capPtr[0..k-1]`, and preserves outside memory and untouched registers. -/
structure InitCapsPost (I : WeightedInstance) (st : ℕ) (s y : Data 24) : Prop where
  /-- Input pointer `rPtr` advances to `wtInBase I`. -/
  regs_rPtr_eq : y.regs rPtr = wtInBase I
  /-- Capacity pointer `i` holds the start address of `I.capacities[i]` in input memory. -/
  cap_ptrs_eq : ∀ i < I.capacities.length,
    y.mem (capPtrBase st I.n + i) = capInBase I + encodedOff I.limbWidth I.capacities i
  /-- Memory outside `[capPtrBase st I.n, capPtrBase st I.n + I.n)` is unchanged. -/
  mem_frame : ∀ p, p < capPtrBase st I.n ∨ capPtrBase st I.n + I.n ≤ p → y.mem p = s.mem p
  /-- Registers other than `rI`, `rPtr`, `rT1`, `rT2`, and `rB1` are preserved. -/
  reg_frame : ∀ r : Fin 24, r ≠ rI → r ≠ rPtr → r ≠ rT1 → r ≠ rT2 → r ≠ rB1 → y.regs r = s.regs r

/-- Phase 4 spec: `initCapsCode` records pointers to all `k` capacities in `capPtr[0..k-1]`. -/
theorem initCapsCode_spec {I : WeightedInstance} {w st capE : ℕ}
    (hvalid : I.IsValid) (hfit : Fits w (stateEnd st I.n capE))
    (hst : I.limbWords.length + 1 ≤ st) {s : Data 24} (hIn : InputSlices I s.mem)
    (hrSt : s.regs rSt = st) (hrK : s.regs rK = I.terminals.length)
    (hrPtr : s.regs rPtr = capInBase I) (hr1 : s.regs rC1 = 1) (hr2 : s.regs rC2 = 2)
    (hCP : s.mem (st + hdrCapPtr) = capPtrBase st I.n) :
    ∃ y, ExecWithin w initCapsCode s y (9 * I.terminals.length + 7) ∧
      InitCapsPost I st s y := by
  have hclen : I.capacities.length = I.terminals.length := hvalid.data.capacities_length
  have hk_le : I.terminals.length ≤ I.n :=
    length_le_of_nodup_lt hvalid.data.terminals_nodup hvalid.data.terminals_lt
  have htot := limbWords_length_eq I
  have hf8 : Fits w (st + 8) := hfit.of_le (by dsimp only [stateEnd]; omega)
  refine WP.exists_execWithin ?_
  unfold initCapsCode
  wram_exec [hrSt, hrK, hrPtr, hr1, hr2, hCP, hf8]
  refine WP.name fun z0 hz0 => ?_
  obtain ⟨y, hyExec, hyPtr, hyPtrs, hyFr, hyRegs⟩ := scanNumPtrs_spec (w := w)
    (ℓ := I.limbWidth) (inBase := capInBase I) (dst := capPtrBase st I.n) (st := st) (n := I.n)
    (capE := capE) (xs := I.capacities) (s := z0) hfit
    (by dsimp only [edgeInBase, degInBase, wtInBase] at htot; omega)
    (by dsimp only [capPtrBase, stateEnd]; omega)
    (by dsimp only [capPtrBase]; omega)
    (by rw [hz0]; exact hIn.caps) (by rw [hz0]; wram_simp)
    (by rw [hz0]; wram_simp [hrPtr])
    (by rw [hz0]; wram_simp) (by rw [hz0]; wram_simp [hr1]) (by rw [hz0]; wram_simp [hr2])
    rK (by rw [hz0]; wram_simp [hrK, hclen])
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  refine WP.of_execWithin (hyExec.mono (by rw [hclen])) ?_
  refine ⟨by omega, ⟨hyPtr, hyPtrs, fun p hp => ?_, fun r h1 h2 h3 h4 h5 => ?_⟩⟩
  · rw [hyFr p (hp.imp id fun h2 => by omega), hz0]; wram_simp
  · rw [hyRegs r h1 h2 h3 h4, hz0]; wram_simp [h1, h2, h3, h4, h5]

/-- Postcondition of Phase 5 (`initWtsCode`): advances `rPtr` to `degInBase I`, records weight
pointers in `wtPtr[0..n-1]`, and preserves outside memory and untouched registers. -/
structure InitWtsPost (I : WeightedInstance) (st : ℕ) (s y : Data 24) : Prop where
  /-- Input pointer `rPtr` advances to `degInBase I`. -/
  regs_rPtr_eq : y.regs rPtr = degInBase I
  /-- Weight pointer `v` holds the start address of `I.weights[v]` in input memory. -/
  wt_ptrs_eq : ∀ v < I.weights.length,
    y.mem (wtPtrBase st I.n + v) = wtInBase I + encodedOff I.limbWidth I.weights v
  /-- Memory outside `[wtPtrBase st I.n, wtPtrBase st I.n + I.n)` is unchanged. -/
  mem_frame : ∀ p, p < wtPtrBase st I.n ∨ wtPtrBase st I.n + I.n ≤ p → y.mem p = s.mem p
  /-- Registers other than `rI`, `rPtr`, `rT1`, `rT2`, and `rB1` are preserved. -/
  reg_frame : ∀ r : Fin 24, r ≠ rI → r ≠ rPtr → r ≠ rT1 → r ≠ rT2 → r ≠ rB1 → y.regs r = s.regs r

/-- Phase 5 spec: `initWtsCode` records pointers to all `n` weights in `wtPtr[0..n-1]`. -/
theorem initWtsCode_spec {I : WeightedInstance} {w st capE : ℕ}
    (hvalid : I.IsValid) (hfit : Fits w (stateEnd st I.n capE))
    (hst : I.limbWords.length + 1 ≤ st) {s : Data 24} (hIn : InputSlices I s.mem)
    (hrSt : s.regs rSt = st) (hrN : s.regs rN = I.n)
    (hrPtr : s.regs rPtr = wtInBase I) (hr1 : s.regs rC1 = 1) (hr2 : s.regs rC2 = 2)
    (hWP : s.mem (st + hdrWtPtr) = wtPtrBase st I.n) :
    ∃ y, ExecWithin w initWtsCode s y (9 * I.n + 7) ∧
      InitWtsPost I st s y := by
  have hwlen : I.weights.length = I.n := hvalid.weights_length
  have htot := limbWords_length_eq I
  have hf9 : Fits w (st + 9) := hfit.of_le (by dsimp only [stateEnd]; omega)
  refine WP.exists_execWithin ?_
  unfold initWtsCode
  wram_exec [hrSt, hrN, hrPtr, hr1, hr2, hWP, hf9]
  refine WP.name fun z0 hz0 => ?_
  obtain ⟨y, hyExec, hyPtr, hyPtrs, hyFr, hyRegs⟩ := scanNumPtrs_spec (w := w)
    (ℓ := I.limbWidth) (inBase := wtInBase I) (dst := wtPtrBase st I.n) (st := st) (n := I.n)
    (capE := capE) (xs := I.weights) (s := z0) hfit
    (by dsimp only [edgeInBase, degInBase] at htot; omega)
    (by dsimp only [wtPtrBase, stateEnd]; omega)
    (by dsimp only [wtPtrBase]; omega)
    (by rw [hz0]; exact hIn.wts) (by rw [hz0]; wram_simp)
    (by rw [hz0]; wram_simp [hrPtr])
    (by rw [hz0]; wram_simp) (by rw [hz0]; wram_simp [hr1]) (by rw [hz0]; wram_simp [hr2])
    rN (by rw [hz0]; wram_simp [hrN, hwlen.symm])
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  refine WP.of_execWithin (hyExec.mono (by rw [hwlen])) ?_
  refine ⟨by omega, ⟨hyPtr, hyPtrs, fun p hp => ?_, fun r h1 h2 h3 h4 h5 => ?_⟩⟩
  · rw [hyFr p (hp.imp id fun h2 => by omega), hz0]; wram_simp
  · rw [hyRegs r h1 h2 h3 h4, hz0]; wram_simp [h1, h2, h3, h4, h5]

end InitParseCode

end Papers.arxiv_2608_30945.RAM.Weighted

end
