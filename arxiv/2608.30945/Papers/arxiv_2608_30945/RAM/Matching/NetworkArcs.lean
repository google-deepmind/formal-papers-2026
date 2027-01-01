/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Matching.NetworkBits
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Header and arc writers for `matchingFlowInstance`

Defines the low-level word-RAM subroutines (`writeMatchHeaderCode`, `writeUnitArcCode`,
`writeSrcArcsCode`, `writeMidArcsCode`, `writeSinkArcsCode`, `writeReturnArcCode`) that emit the
header and arc encodings of `matchingFlowInstance adj ps ts`, together with the encoding
decomposition `matching_len_encode_eq` and specifications for the header, source, sink, and return
arc writers.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM MinCostFlow MatchNetReg

/-! ## Subprograms for writing `len :: I.encode` at `b = fr + 2 * n + 2` -/

/-- Write the 4-word prefix `[encLen, limbWidth, n + 2, M_I]` at `[b, b + 4)` and set `rDst = b + 4`
and `rStop = 9`. -/
@[expose] def writeMatchHeaderCode : Code .standard 20 :=
  ram[
    rC ← rPsLen + rMidE;
    rC ← rC + rTsLen;
    rA ← #9;
    rD ← rA * rC;
    rA ← #2;
    rB ← rA * rN;
    rD ← rD + rB;
    rB ← #0;
    if rTsLen = rB then [
      rB ← #16;
      rD ← rD + rB
    ] else [
      rB ← #17;
      rD ← rD + rB
    ];
    rC ← rC + rOne;
    rDst ← rBase;
    *rDst ← rD;
    rDst ← rDst + rOne;
    *rDst ← rLimb;
    rDst ← rDst + rOne;
    rB ← rN + rA;
    *rDst ← rB;
    rDst ← rDst + rOne;
    *rDst ← rC;
    rDst ← rDst + rOne;
    rStop ← #9
  ]

/-- Write a single unit-capacity zero-cost arc `(rA, rB)` at `rDst` (using zeros already at
offsets `2, 3, 4, 7, 8`) and advance `rDst` by `rStop = 9`. -/
@[expose] def writeUnitArcCode : Code .standard 20 :=
  ram[
    *rDst ← rA;
    rC ← rDst + rOne;
    *rC ← rB;
    rD ← #5;
    rC ← rDst + rD;
    *rC ← rOne;
    rC ← rC + rOne;
    *rC ← rOne;
    rDst ← rDst + rStop
  ]

/-- Write the `ps.length` source arcs `(n, p, 1, 0)`. -/
@[expose] def writeSrcArcsCode : Code .standard 20 :=
  .seq (.op (.const rIdx 0))
    (.loop (.lt rIdx rPsLen)
      (.seq ram[ rA ← rPsPtr + rIdx; rB ← *rA; rA ← rN ]
        (.seq writeUnitArcCode (.op (.bin .add rIdx rIdx rOne)))))

/-- Inner loop writing middle arcs `(p, t, 1, 0)` for out-neighbours `t ∈ ts` of `p = rA`. -/
@[expose] def writeMidInnerLoop : Code .standard 20 :=
  .loop (.lt rInner rLimb)
    (.seq ram[ rC ← rEdge + rInner; rB ← *rC; rC ← rFr + rB; rD ← *rC ]
      (.seq (.branch (.eq rD rOne) writeUnitArcCode (.op (.copy rD rD)))
        (.op (.bin .add rInner rInner rOne))))

/-- Setup block of one outer iteration of `writeMidArcsCode`. -/
@[expose] def writeMidOuterPre : Code .standard 20 :=
  ram[
    rC ← rPsPtr + rIdx;
    rA ← *rC;
    rC ← rOff + rA;
    rInner ← *rC;
    rC ← rC + rOne;
    rLimb ← *rC
  ]

/-- Write all middle arcs `(p, t, 1, 0)` for `p ∈ ps` and `t ∈ (adj.getD p []).filter (· ∈ ts)`. -/
@[expose] def writeMidArcsCode : Code .standard 20 :=
  .seq (.op (.const rIdx 0))
    (.loop (.lt rIdx rPsLen)
      (.seq writeMidOuterPre (.seq writeMidInnerLoop (.op (.bin .add rIdx rIdx rOne)))))

/-- Write the `ts.length` sink arcs `(t, n + 1, 1, 0)`. -/
@[expose] def writeSinkArcsCode : Code .standard 20 :=
  .seq (.op (.const rIdx 0))
    (.loop (.lt rIdx rTsLen)
      (.seq ram[ rA ← rTsPtr + rIdx; rA ← *rA; rB ← rN + rOne ]
        (.seq writeUnitArcCode (.op (.bin .add rIdx rIdx rOne)))))

/-- Write the return arc `(n + 1, n, ts.length, -1)` at `rDst`. -/
@[expose] def writeReturnArcCode : Code .standard 20 :=
  ram[
    rA ← rN + rOne;
    *rDst ← rA;
    rC ← rDst + rOne;
    *rC ← rN;
    rB ← #0;
    if rTsLen = rB then [
      rD ← #6;
      rC ← rDst + rD;
      *rC ← rOne;
      rC ← rC + rOne;
      *rC ← rOne;
      rC ← rC + rOne;
      *rC ← rOne;
      rDst ← rDst + rStop
    ] else [
      rD ← #5;
      rC ← rDst + rD;
      *rC ← rOne;
      rC ← rC + rOne;
      *rC ← rTsLen;
      rC ← rC + rOne;
      *rC ← rOne;
      rC ← rC + rOne;
      *rC ← rOne;
      rC ← rC + rOne;
      *rC ← rOne;
      rDst ← rDst + rStop;
      rDst ← rDst + rOne
    ]
  ]


/-! ## Pure list & `Block.HoldsList` helpers -/

/-- A list of zeros is held wherever memory is zero. -/
theorem holdsList_replicate_zero {b k : ℕ} {mem : ℕ → ℕ}
    (hz : ∀ a, b ≤ a → a < b + k → mem a = 0) :
    Block.HoldsList b (List.replicate k 0) mem := by
  intro ⟨i, hi⟩
  -- Unfold `Block.Realizes` to pointwise equality on cells.
  change mem (b + i) = (List.replicate k 0)[i]
  simp only [List.length_replicate] at hi
  rw [List.getElem_replicate]
  exact hz (b + i) (by omega) (by omega)

/-- Exact encoding of source arcs for a prefix of `ps`. -/
def srcEnc (n : ℕ) (ps : List ℕ) : List ℕ :=
  ps.flatMap fun p => [n, p, 0, 0, 0, 1, 1, 0, 0]

/-- Exact encoding of middle arcs for a prefix of `ps`. -/
def midEnc (adj : List (List ℕ)) (ps ts : List ℕ) : List ℕ :=
  ps.flatMap fun p => ((adj.getD p []).filter (· ∈ ts)).flatMap fun t =>
    [p, t, 0, 0, 0, 1, 1, 0, 0]

/-- Exact encoding of sink arcs for a prefix of `ts`. -/
def sinkEnc (n : ℕ) (ts : List ℕ) : List ℕ :=
  ts.flatMap fun t => [t, n + 1, 0, 0, 0, 1, 1, 0, 0]

/-- Exact encoding of the return arc. -/
def retEnc (n tLen : ℕ) : List ℕ :=
  if tLen = 0 then [n + 1, n, 0, 0, 0, 0, 1, 1, 1]
  else [n + 1, n, 0, 0, 0, 1, tLen, 1, 1, 1]

/-- Exact decomposition of `len :: (matchingFlowInstance adj ps ts).encode`. -/
theorem matching_len_encode_eq (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).encode.length :: (matchingFlowInstance adj ps ts).encode =
      [(matchingFlowInstance adj ps ts).encode.length,
        (matchingFlowInstance adj ps ts).limbWidth,
        adj.length + 2,
        (matchingFlowInstance adj ps ts).m] ++
      srcEnc adj.length ps ++ midEnc adj ps ts ++ sinkEnc adj.length ts ++
      retEnc adj.length ts.length ++ List.replicate (2 * (adj.length + 2)) 0 := by
  set I := matchingFlowInstance adj ps ts
  obtain ⟨h1, htl⟩ := lt_two_pow_matching_limbWidth adj ps ts
  have hsrc : (ps.map fun p => arc adj.length p 1 0).flatMap (Edge.encode I.limbWidth) =
      srcEnc adj.length ps := by
    rw [List.flatMap_map]; unfold srcEnc
    exact List.flatMap_congr fun p _ => edgeEncode_unit_arc h1 _ _
  have hmid : (ps.flatMap fun p =>
      ((adj.getD p []).filter (· ∈ ts)).map fun t => arc p t 1 0).flatMap
      (Edge.encode I.limbWidth) = midEnc adj ps ts := by
    rw [List.flatMap_assoc]; unfold midEnc
    refine List.flatMap_congr fun p _ => ?_
    rw [List.flatMap_map]
    exact List.flatMap_congr fun t _ => edgeEncode_unit_arc h1 _ _
  have hsink : (ts.map fun t => arc t (adj.length + 1) 1 0).flatMap (Edge.encode I.limbWidth) =
      sinkEnc adj.length ts := by
    rw [List.flatMap_map]; unfold sinkEnc
    exact List.flatMap_congr fun t _ => edgeEncode_unit_arc h1 _ _
  have hret : Edge.encode I.limbWidth (arc (adj.length + 1) adj.length ts.length (-1)) =
      retEnc adj.length ts.length :=
    edgeEncode_return_arc h1 htl
  have hdem : (List.replicate (adj.length + 2) (0 : ℤ)).flatMap (encodeInt I.limbWidth) =
      List.replicate (2 * (adj.length + 2)) 0 := by
    induction adj.length + 2 with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatMap_cons, encodeInt_zero, ih,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
      rfl
  -- Unfold `Instance.encode` to match the four arc blocks and demand zeros.
  change I.encode.length :: I.limbWidth :: I.n :: I.m ::
      (I.edges.flatMap (Edge.encode I.limbWidth) ++
        I.demand.flatMap (encodeInt I.limbWidth)) = _
  have hedges : I.edges.flatMap (Edge.encode I.limbWidth) =
      srcEnc adj.length ps ++ midEnc adj ps ts ++ sinkEnc adj.length ts ++
        retEnc adj.length ts.length := by
    rw [show I.edges = (ps.map fun p => arc adj.length p 1 0) ++
        (ps.flatMap fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => arc p t 1 0) ++
        (ts.map fun t => arc t (adj.length + 1) 1 0) ++
        [arc (adj.length + 1) adj.length ts.length (-1)] from rfl,
      List.flatMap_append, List.flatMap_append, List.flatMap_append,
      List.flatMap_singleton, hsrc, hmid, hsink, hret]
  have hdem' : I.demand.flatMap (encodeInt I.limbWidth) = List.replicate (2 * (adj.length + 2)) 0 :=
    hdem
  rw [hedges, hdem']
  simp only [I, matchingFlowInstance, List.cons_append, List.nil_append, List.append_assoc]


/-! ## Shared preserved state for writer phases -/

/-- Shared preserved-register bundle for the matching-network writer phases. -/
structure WriteBase (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (d : Data 20) : Prop where
  /-- Register `rN` holds `adj.length`. -/
  rN_eq : d.regs rN = adj.length
  /-- Register `rOff` holds `offPtr`. -/
  rOff_eq : d.regs rOff = offPtr
  /-- Register `rEdge` holds `edgePtr`. -/
  rEdge_eq : d.regs rEdge = edgePtr
  /-- Register `rPsPtr` holds `psPtr`. -/
  rPsPtr_eq : d.regs rPsPtr = psPtr
  /-- Register `rPsLen` holds `ps.length`. -/
  rPsLen_eq : d.regs rPsLen = ps.length
  /-- Register `rTsPtr` holds `tsPtr`. -/
  rTsPtr_eq : d.regs rTsPtr = tsPtr
  /-- Register `rTsLen` holds `ts.length`. -/
  rTsLen_eq : d.regs rTsLen = ts.length
  /-- Register `rFr` holds `fr`. -/
  rFr_eq : d.regs rFr = fr
  /-- Register `rBase` holds `fr + 2 * adj.length + 2`. -/
  rBase_eq : d.regs rBase = fr + 2 * adj.length + 2
  /-- Register `rOne` holds `1`. -/
  rOne_eq : d.regs rOne = 1
  /-- Register `rStop` holds `9` (the stride of a unit arc). -/
  rStop_eq : d.regs rStop = 9

/-- Transfer `WriteBase` across states agreeing on the eleven base registers. -/
theorem WriteBase.of_regs {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {d d' : Data 20}
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d)
    (h : ∀ r, r = rN ∨ r = rOff ∨ r = rEdge ∨ r = rPsPtr ∨ r = rPsLen ∨
      r = rTsPtr ∨ r = rTsLen ∨ r = rFr ∨ r = rBase ∨ r = rOne ∨ r = rStop →
      d'.regs r = d.regs r) :
    WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d' :=
  ⟨(h rN (by simp only [true_or])).trans hb.rN_eq,
   (h rOff (by simp only [true_or, or_true])).trans hb.rOff_eq,
   (h rEdge (by simp only [true_or, or_true])).trans hb.rEdge_eq,
   (h rPsPtr (by simp only [true_or, or_true])).trans hb.rPsPtr_eq,
   (h rPsLen (by simp only [true_or, or_true])).trans hb.rPsLen_eq,
   (h rTsPtr (by simp only [true_or, or_true])).trans hb.rTsPtr_eq,
   (h rTsLen (by simp only [true_or, or_true])).trans hb.rTsLen_eq,
   (h rFr (by simp only [true_or, or_true])).trans hb.rFr_eq,
   (h rBase (by simp only [true_or, or_true])).trans hb.rBase_eq,
   (h rOne (by simp only [true_or, or_true])).trans hb.rOne_eq,
   (h rStop (by simp only [or_true])).trans hb.rStop_eq⟩

/-- Updating `rIdx` preserves `WriteBase`. -/
theorem WriteBase.set_rIdx {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr v : ℕ} {d : Data 20}
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d) :
    WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr (d.set rIdx v) :=
  hb.of_regs fun r hr => by
    have hne : r ≠ rIdx := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [Data.set_regs, Function.update_of_ne hne]

/-- Postcondition of `writeUnitArcCode`: `[u, v, 0, 0, 0, 1, 1, 0, 0]` is appended to `pref` at
`b`, `rDst` advances by `9`, memory outside is zero/unchanged, and non-scratch registers are
preserved. -/
structure WriteUnitArcPost (u v b : ℕ) (pref : List ℕ) (x y : Data 20) : Prop where
  /-- Destination pointer `rDst` advances to `b + (pref ++ [u, v, 0, 0, 0, 1, 1, 0, 0]).length`. -/
  rDst_eq : y.regs rDst = b + (pref ++ [u, v, 0, 0, 0, 1, 1, 0, 0]).length
  /-- Memory at `b` holds `pref ++ [u, v, 0, 0, 0, 1, 1, 0, 0]`. -/
  holds_list : Block.HoldsList b (pref ++ [u, v, 0, 0, 0, 1, 1, 0, 0]) y.mem
  /-- Memory at or above the new end pointer is zero. -/
  zero_above : ∀ a, b + (pref ++ [u, v, 0, 0, 0, 1, 1, 0, 0]).length ≤ a → y.mem a = 0
  /-- Memory strictly below `b + pref.length` is unchanged. -/
  frame_below : ∀ a < b + pref.length, y.mem a = x.mem a
  /-- Registers other than `rC`, `rD`, `rDst` are preserved. -/
  regs_frame : ∀ r, r ≠ rC → r ≠ rD → r ≠ rDst → y.regs r = x.regs r

/-- `writeUnitArcCode` appends `[u, v, 0, 0, 0, 1, 1, 0, 0]` at `rDst` in 9 instructions. -/
theorem writeUnitArcCode_spec {w u v b : ℕ} {pref : List ℕ} {x : Data 20}
    (hA : x.regs rA = u) (hB : x.regs rB = v) (hOne : x.regs rOne = 1) (hStop : x.regs rStop = 9)
    (hDst : x.regs rDst = b + pref.length)
    (hheld : Block.HoldsList b pref x.mem)
    (hzero : ∀ a, b + pref.length ≤ a → x.mem a = 0)
    (hfit : b + pref.length + 9 < 2 ^ w) :
    ∃ y, ExecWithin w writeUnitArcCode x y 9 ∧ WriteUnitArcPost u v b pref x y := by
  set p := b + pref.length
  have hf5 : Fits w 5 := fits_iff.mpr (by omega)
  have hf1 : Fits w (p + 1) := fits_iff.mpr (by omega)
  have hf5p : Fits w (p + 5) := fits_iff.mpr (by omega)
  have hf6p : Fits w (p + 5 + 1) := fits_iff.mpr (by omega)
  have hf9p : Fits w (p + 9) := fits_iff.mpr (by omega)
  unfold writeUnitArcCode
  wram_exec [hA, hB, hOne, hStop, hDst]
  have h9 : ([u, v, 0, 0, 0, 1, 1, 0, 0] : List ℕ).length = 9 := rfl
  refine ⟨by wram_simp [List.length_append, h9]; omega, ?_, ?_, ?_, ?_⟩
  · refine Block.holdsList_append_iff.mpr ⟨hheld.frame fun a _ ha => by
        wram_simp [show a ≠ p by omega, show a ≠ p + 1 by omega,
          show a ≠ p + 5 by omega, show a ≠ p + 5 + 1 by omega], ?_⟩
    intro ⟨j, hj⟩
    -- Unfold `Block.Realizes` to cellwise equality.
    change _ = ([u, v, 0, 0, 0, 1, 1, 0, 0] : List ℕ)[j]
    have hj9 : j < 9 := by simpa only [List.length_cons, List.length_nil] using hj
    have hz : x.mem (p + j) = 0 := hzero (p + j) (by omega)
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Block.read, Data.set, Data.write, Function.update_apply, List.getElem_cons_zero,
        List.getElem_cons_succ] <;>
      split_ifs <;> omega
  · intro a ha
    rw [List.length_append] at ha
    have h9 : ([u, v, 0, 0, 0, 1, 1, 0, 0] : List ℕ).length = 9 := rfl
    rw [h9] at ha
    wram_simp [show a ≠ p by omega, show a ≠ p + 1 by omega, show a ≠ p + 5 by omega,
      show a ≠ p + 5 + 1 by omega, hzero a (by omega)]
  · intro a ha
    wram_simp [show a ≠ p by omega, show a ≠ p + 1 by omega, show a ≠ p + 5 by omega,
      show a ≠ p + 5 + 1 by omega]
  · intro r hrC hrD hrDst
    wram_simp [hrC, hrD, hrDst]

/-! ## Header, source, middle, sink, and return-arc phase proofs -/

/-- Helper: writing four consecutive header words at `b` establishes `Block.HoldsList` and
preserves memory outside `[b, b + 4)`. -/
private theorem holdsList_header4 {b v0 v1 v2 v3 : ℕ} {mem : ℕ → ℕ}
    (hzero : ∀ a, b ≤ a → mem a = 0) :
    let m := Function.update (Function.update (Function.update (Function.update mem b v0)
      (b + 1) v1) (b + 1 + 1) v2) (b + 1 + 1 + 1) v3
    Block.HoldsList b [v0, v1, v2, v3] m ∧
      (∀ a, b + 4 ≤ a → m a = 0) ∧ (∀ a < b, m a = mem a) := by
  intro m
  refine ⟨fun ⟨j, hj⟩ => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · -- Unfold `Block.Realizes` to cellwise equality on header words.
    change m (b + j) = [v0, v1, v2, v3][j]
    have hj4 : j < 4 := by simpa only [List.length_cons, List.length_nil] using hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      simp only [m, Function.update_apply, List.getElem_cons_zero, List.getElem_cons_succ] <;>
      split_ifs <;> first | rfl | omega
  · simp only [m, Function.update_of_ne (by omega : a ≠ b + 1 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ b + 1 + 1),
      Function.update_of_ne (by omega : a ≠ b + 1),
      Function.update_of_ne (by omega : a ≠ b), hzero a (by omega)]
  · simp only [m, Function.update_of_ne (by omega : a ≠ b + 1 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ b + 1 + 1),
      Function.update_of_ne (by omega : a ≠ b + 1),
      Function.update_of_ne (by omega : a ≠ b)]

/-- Postcondition of `writeMatchHeaderCode`: `WriteBase` holds, the 4 header words are written
at `fr + 2 * n + 2`, `rDst` advances by `4`, and memory outside `[b, b + 4)` is zero/unchanged. -/
structure WriteMatchHeaderPost (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (mem₀ : ℕ → ℕ) (y : Data 20) : Prop where
  /-- Base register invariant `WriteBase` holds. -/
  base : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr y
  /-- Destination pointer `rDst` equals `(fr + 2 * adj.length + 2) + 4`. -/
  rDst_eq : y.regs rDst = (fr + 2 * adj.length + 2) + 4
  /-- The four header words `[encLen, limbWidth, n + 2, m]` are stored at `fr + 2 * n + 2`. -/
  holds_header : Block.HoldsList (fr + 2 * adj.length + 2)
    [(matchingFlowInstance adj ps ts).encode.length,
      (matchingFlowInstance adj ps ts).limbWidth,
      adj.length + 2, (matchingFlowInstance adj ps ts).m] y.mem
  /-- Memory at or above `fr + 2 * adj.length + 2 + 4` is zero. -/
  zero_above : ∀ a, fr + 2 * adj.length + 2 + 4 ≤ a → y.mem a = 0
  /-- Memory strictly below `fr + 2 * adj.length + 2` is unchanged. -/
  frame_below : ∀ a < fr + 2 * adj.length + 2, y.mem a = mem₀ a

/-- Helper: word-size fit bounds for `writeMatchHeaderCode_spec`. -/
private theorem writeMatchHeaderCode_fits {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ} {fr : ℕ}
    (hfit_end : fr + 2 * adj.length + 3 + (matchingFlowInstance adj ps ts).encode.length < 2 ^ w) :
    let b := fr + 2 * adj.length + 2
    Fits w 0 ∧ Fits w 2 ∧ Fits w 9 ∧ Fits w 16 ∧ Fits w 17 ∧
      Fits w (ps.length + midEdgeCount adj ps ts) ∧
      Fits w (ps.length + midEdgeCount adj ps ts + ts.length) ∧
      Fits w (9 * (ps.length + midEdgeCount adj ps ts + ts.length)) ∧
      Fits w (2 * adj.length) ∧
      Fits w (9 * (ps.length + midEdgeCount adj ps ts + ts.length) + 2 * adj.length) ∧
      Fits w (ps.length + midEdgeCount adj ps ts + ts.length + 1) ∧
      Fits w (adj.length + 2) ∧ Fits w (b + 1) ∧ Fits w (b + 1 + 1) ∧
      Fits w (b + 1 + 1 + 1) ∧ Fits w (b + 1 + 1 + 1 + 1) ∧
      Fits w (9 * (ps.length + midEdgeCount adj ps ts + ts.length) + 2 * adj.length +
        if ts.length = 0 then 16 else 17) := by
  intro b
  have hel := matchingFlowInstance_encode_length adj ps ts
  have hel16 : 16 ≤ (matchingFlowInstance adj ps ts).encode.length := by split_ifs at hel <;> omega
  have hf_le : ∀ v, v ≤ b + 1 + (matchingFlowInstance adj ps ts).encode.length → Fits w v :=
    fun v hv => fits_iff.mpr (by dsimp only [b] at hv; omega)
  refine ⟨hf_le 0 (by omega), hf_le 2 (by omega), hf_le 9 (by omega), hf_le 16 (by omega),
    hf_le 17 (by split_ifs at hel <;> omega),
    hf_le _ (by split_ifs at hel <;> omega), hf_le _ (by split_ifs at hel <;> omega),
    hf_le _ (by split_ifs at hel <;> omega), hf_le _ (by omega),
    hf_le _ (by split_ifs at hel <;> omega), hf_le _ (by split_ifs at hel <;> omega),
    hf_le _ (by split_ifs at hel <;> omega), hf_le _ (by omega), hf_le _ (by omega),
    hf_le _ (by omega), hf_le _ (by omega), hf_le _ (by split_ifs at hel ⊢ <;> omega)⟩

/-- Specification of `writeMatchHeaderCode`: writes `[encLen, limbWidth, n + 2, m]` at `b`. -/
theorem writeMatchHeaderCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {mem₀ : ℕ → ℕ} {x : Data 20}
    (hp : MatchBitsPost adj ps ts offPtr edgePtr psPtr tsPtr fr mem₀ x)
    (hfit_end : fr + 2 * adj.length + 3 + (matchingFlowInstance adj ps ts).encode.length < 2 ^ w) :
    ∃ y, ExecWithin w writeMatchHeaderCode x y 26 ∧
      WriteMatchHeaderPost adj ps ts offPtr edgePtr psPtr tsPtr fr x.mem y := by
  set I := matchingFlowInstance adj ps ts; set b := fr + 2 * adj.length + 2
  obtain ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr⟩ := hp.regs_in
  obtain ⟨hrBase, hrLimb, hrMidE, hrOne⟩ := hp.regs_out
  have hm : I.m = ps.length + midEdgeCount adj ps ts + ts.length + 1 :=
    matchingFlowInstance_m adj ps ts
  have hel := matchingFlowInstance_encode_length adj ps ts
  obtain ⟨h1, h2, h9, h16, h17, hpm, hpmt, h9m, h2n, h9m2n, hM, hn2, hb1, hb2, hb3, hb4, hfl⟩ :=
    writeMatchHeaderCode_fits hfit_end
  unfold writeMatchHeaderCode
  by_cases htz : ts.length = 0
  · have hel0 : I.encode.length = 9 * (ps.length + midEdgeCount adj ps ts + ts.length) +
        2 * adj.length + 16 := by rw [hel, ite_eq_left htz]; omega
    have hfl0 : Fits w (9 * (ps.length + midEdgeCount adj ps ts + ts.length) +
        2 * adj.length + 16) := by simpa only [htz, ↓reduceIte] using hfl
    wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr,
      hrBase, hrLimb, hrMidE, hrOne, htz]
    obtain ⟨hh, hz, hf⟩ := holdsList_header4 (b := b)
      (v0 := I.encode.length) (v1 := I.limbWidth) (v2 := adj.length + 2) (v3 := I.m)
      hp.zero_above_base
    refine ⟨⟨by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp⟩,
      by wram_simp [b],
      by simpa only [I, b, Data.set, Data.write, hel0, hm, htz, Nat.add_zero] using hh,
      by simpa only [I, b, Data.set, Data.write, hel0, hm, htz, Nat.add_zero] using hz,
      by simpa only [I, b, Data.set, Data.write, hel0, hm, htz, Nat.add_zero] using hf⟩
  · have hel1 : I.encode.length = 9 * (ps.length + midEdgeCount adj ps ts + ts.length) +
        2 * adj.length + 17 := by rw [hel, ite_eq_right htz]; omega
    have hfl1 : Fits w (9 * (ps.length + midEdgeCount adj ps ts + ts.length) +
        2 * adj.length + 17) := by simpa only [htz, ↓reduceIte] using hfl
    wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr,
      hrBase, hrLimb, hrMidE, hrOne, htz]
    obtain ⟨hh, hz, hf⟩ := holdsList_header4 (b := b)
      (v0 := I.encode.length) (v1 := I.limbWidth) (v2 := adj.length + 2) (v3 := I.m)
      hp.zero_above_base
    refine ⟨⟨by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp⟩,
      by wram_simp [b],
      by simpa only [I, b, Data.set, Data.write, hel1, hm] using hh,
      by simpa only [I, b, Data.set, Data.write, hel1, hm] using hz,
      by simpa only [I, b, Data.set, Data.write, hel1, hm] using hf⟩

/-- Appending the `i`-th pre-terminal extends `srcEnc` by its single encoded source arc. -/
private theorem srcEnc_take_succ (n : ℕ) (ps : List ℕ) {i : ℕ} (hi : i < ps.length) :
    srcEnc n (ps.take (i + 1)) = srcEnc n (ps.take i) ++ [n, ps[i], 0, 0, 0, 1, 1, 0, 0] := by
  unfold srcEnc
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton]

/-- Length of `srcEnc n ps` is `9 * ps.length`. -/
theorem length_srcEnc (n : ℕ) (ps : List ℕ) : (srcEnc n ps).length = 9 * ps.length := by
  unfold srcEnc
  induction ps with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero]
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega

/-- Loop invariant for `writeSrcArcsCode`. -/
private structure SrcArcsInv (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (pref : List ℕ) (mem₀ : ℕ → ℕ) (d : Data 20) : Prop where
  base : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d
  idx_le : d.regs rIdx ≤ ps.length
  dst_eq : d.regs rDst =
    (fr + 2 * adj.length + 2) + (pref ++ srcEnc adj.length (ps.take (d.regs rIdx))).length
  held : Block.HoldsList (fr + 2 * adj.length + 2)
    (pref ++ srcEnc adj.length (ps.take (d.regs rIdx))) d.mem
  zero_above : ∀ a, fr + 2 * adj.length + 2 +
    (pref ++ srcEnc adj.length (ps.take (d.regs rIdx))).length ≤ a → d.mem a = 0
  frame_below : ∀ a < fr + 2 * adj.length + 2, d.mem a = mem₀ a

/-- Helper: preserve `WriteBase` across a step modifying only `rA`, `rB`, `rC`, `rD`, `rDst`. -/
private theorem WriteBase.of_arc_step {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {d d₁ d₂ : Data 20}
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d)
    (h1F : ∀ r, r ≠ rA → r ≠ rB → d₁.regs r = d.regs r)
    (h2F : ∀ r, r ≠ rC → r ≠ rD → r ≠ rDst → d₂.regs r = d₁.regs r) :
    WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d₂ :=
  hb.of_regs fun r hr => by
    have hne : r ≠ rA ∧ r ≠ rB ∧ r ≠ rC ∧ r ≠ rD ∧ r ≠ rDst := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hA, hB, hC, hD, hDst⟩ := hne
    exact (h2F r hC hD hDst).trans (h1F r hA hB)

/-- Helper: one iteration of the `writeSrcArcsCode` loop body. -/
private theorem writeSrcArcs_step {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {pref : List ℕ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hps_mem : Block.HoldsList psPtr ps mem₀) (hps_fr : psPtr + ps.length ≤ fr)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length + 9 * ps.length < 2 ^ w)
    (hI : SrcArcsInv adj ps ts offPtr edgePtr psPtr tsPtr fr pref mem₀ d)
    (hc : (Cond.lt rIdx rPsLen).Holds d) :
    ∃ z, ExecWithin w (.seq ram[rA ← rPsPtr + rIdx; rB ← *rA; rA ← rN]
        (.seq writeUnitArcCode (.op (.bin .add rIdx rIdx rOne)))) d z 13 ∧
      SrcArcsInv adj ps ts offPtr edgePtr psPtr tsPtr fr pref mem₀ z ∧
      ps.length - z.regs rIdx < ps.length - d.regs rIdx := by
  have hi : d.regs rIdx < ps.length := by simpa only [Cond.holds_lt, hI.base.rPsLen_eq] using hc
  set i := d.regs rIdx with hi_eq
  have hps_v : d.mem (psPtr + i) = ps[i] := by
    rw [hI.frame_below (psPtr + i) (by omega)]; exact hps_mem.get i hi
  have hlen_take : (pref ++ srcEnc adj.length (ps.take i)).length = pref.length + 9 * i := by
    rw [List.length_append, length_srcEnc, List.length_take, Nat.min_eq_left (by omega)]
  have hpre : ∃ d₁, ExecWithin w ram[rA ← rPsPtr + rIdx; rB ← *rA; rA ← rN] d d₁ 3 ∧
      d₁.regs rA = adj.length ∧ d₁.regs rB = ps[i] ∧ d₁.mem = d.mem ∧
      ∀ r, r ≠ rA → r ≠ rB → d₁.regs r = d.regs r := by
    have hf_pa : Fits w (psPtr + i) := fits_iff.mpr (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hI.base.rPsPtr_eq, hI.base.rN_eq, hi_eq.symm, hps_v]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, fun r hrA hrB => by wram_simp [hrA, hrB]⟩
  obtain ⟨d₁, h1, h1A, h1B, h1Mem, h1F⟩ := hpre
  obtain ⟨d₂, h2, ⟨h2Dst, h2Held, h2Zero, h2Frame, h2F⟩⟩ := writeUnitArcCode_spec (w := w)
    (pref := pref ++ srcEnc adj.length (ps.take i)) h1A h1B
    ((h1F rOne (by decide) (by decide)).trans hI.base.rOne_eq)
    ((h1F rStop (by decide) (by decide)).trans hI.base.rStop_eq)
    ((h1F rDst (by decide) (by decide)).trans (by simpa only [← hi_eq] using hI.dst_eq))
    (by rw [h1Mem]; simpa only [← hi_eq] using hI.held)
    (by rw [h1Mem]; simpa only [← hi_eq] using hI.zero_above) (by rw [hlen_take]; omega)
  have h2_idx : d₂.regs rIdx = i :=
    (h2F rIdx (by decide) (by decide) (by decide)).trans
      ((h1F rIdx (by decide) (by decide)).trans hi_eq.symm)
  have h2_one : d₂.regs rOne = 1 :=
    (h2F rOne (by decide) (by decide) (by decide)).trans
      ((h1F rOne (by decide) (by decide)).trans hI.base.rOne_eq)
  let z := d₂.set rIdx (i + 1)
  have h3 : ExecWithin (B := .standard) w (.op (.bin .add rIdx rIdx rOne)) d₂ z 1 := by
    have hfi : Fits w (i + 1) := fits_iff.mpr (by omega)
    simpa only [z, BinOp.eval, h2_idx, h2_one] using
      ExecWithin.bin (w := w) (f := .add) (d := rIdx) (i := rIdx) (j := rOne) (x := d₂)
        (by simpa only [BinOp.eval, h2_idx, h2_one] using hfi)
  have happ : pref ++ srcEnc adj.length (ps.take (i + 1)) =
      (pref ++ srcEnc adj.length (ps.take i)) ++ [adj.length, ps[i], 0, 0, 0, 1, 1, 0, 0] := by
    rw [srcEnc_take_succ adj.length ps hi, List.append_assoc]
  exact ⟨z, (h1.seq (h2.seq h3)).mono (by omega),
    ⟨(hI.base.of_arc_step h1F h2F).set_rIdx,
     by simp only [z, Data.set_regs, Function.update_self]; omega,
     by simp only [z, Data.set_regs, Function.update_self,
          Function.update_of_ne (by decide : rDst ≠ rIdx), happ, h2Dst],
     by simp only [z, Data.set_regs, Data.set_mem, Function.update_self, happ]; exact h2Held,
     fun a ha => by
       simp only [z, Data.set_regs, Data.set_mem, Function.update_self, happ] at ha ⊢
       exact h2Zero a ha,
     fun a ha => (h2Frame a (by omega)).trans (h1Mem ▸ hI.frame_below a ha)⟩,
    by simp only [z, Data.set_regs, Function.update_self]; omega⟩

/-- Postcondition of an arc-block writer (`writeSrcArcsCode`, `writeSinkArcsCode`): `WriteBase`
holds, `words` is stored at `fr + 2 * n + 2`, `rDst` points to its end, and outside memory is
zero/unchanged. -/
structure WriteArcsPost (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (words : List ℕ) (mem₀ : ℕ → ℕ)
    (y : Data 20) : Prop where
  /-- Base register invariant `WriteBase` holds. -/
  base : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr y
  /-- Destination pointer `rDst` equals `(fr + 2 * adj.length + 2) + words.length`. -/
  rDst_eq : y.regs rDst = (fr + 2 * adj.length + 2) + words.length
  /-- Memory at `fr + 2 * adj.length + 2` holds `words`. -/
  holds_list : Block.HoldsList (fr + 2 * adj.length + 2) words y.mem
  /-- Memory at or above `fr + 2 * adj.length + 2 + words.length` is zero. -/
  zero_above : ∀ a, fr + 2 * adj.length + 2 + words.length ≤ a → y.mem a = 0
  /-- Memory strictly below `fr + 2 * adj.length + 2` is unchanged. -/
  frame_below : ∀ a < fr + 2 * adj.length + 2, y.mem a = mem₀ a

/-- Specification of `writeSrcArcsCode`: appends the `ps.length` source arcs at `rDst`. -/
theorem writeSrcArcsCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {pref : List ℕ} {x : Data 20}
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hDst : x.regs rDst = (fr + 2 * adj.length + 2) + pref.length)
    (hheld : Block.HoldsList (fr + 2 * adj.length + 2) pref x.mem)
    (hzero : ∀ a, fr + 2 * adj.length + 2 + pref.length ≤ a → x.mem a = 0)
    (hps_mem : Block.HoldsList psPtr ps x.mem)
    (hps_fr : psPtr + ps.length ≤ fr)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length + 9 * ps.length < 2 ^ w) :
    ∃ y, ExecWithin w writeSrcArcsCode x y (15 * ps.length + 3) ∧
      WriteArcsPost adj ps ts offPtr edgePtr psPtr tsPtr fr
        (pref ++ srcEnc adj.length ps) x.mem y := by
  let x₀ := x.set rIdx 0
  have h0 : ExecWithin (B := .standard) w (.op (.const rIdx 0)) x x₀ 1 :=
    ExecWithin.const (fits_iff.mpr (by omega))
  have hinit : SrcArcsInv adj ps ts offPtr edgePtr psPtr tsPtr fr pref x.mem x₀ :=
    ⟨hb.set_rIdx, by simp only [x₀, Data.set_regs, Function.update_self]; omega,
     by simp only [x₀, Data.set_regs, Function.update_self,
          Function.update_of_ne (by decide : rDst ≠ rIdx), List.take_zero, srcEnc,
          List.flatMap_nil, List.append_nil, hDst],
     by simp only [x₀, Data.set_regs, Data.set_mem, Function.update_self, List.take_zero, srcEnc,
          List.flatMap_nil, List.append_nil]; exact hheld,
     fun a ha => by
       simp only [x₀, Data.set_regs, Data.set_mem, Function.update_self, List.take_zero, srcEnc,
         List.flatMap_nil, List.append_nil] at ha ⊢; exact hzero a ha,
     fun _ _ => rfl⟩
  obtain ⟨y, hy, hyi, hnc⟩ := ExecWithin.loop_invariant (T := 13)
    (SrcArcsInv adj ps ts offPtr edgePtr psPtr tsPtr fr pref x.mem)
    (fun d => ps.length - d.regs rIdx)
    (fun _ hI hc => writeSrcArcs_step hps_mem hps_fr hfit_end hI hc) hinit
  have hge : ps.length ≤ y.regs rIdx := by
    simpa only [Cond.holds_lt, hyi.base.rPsLen_eq, not_lt] using hnc
  have heq : y.regs rIdx = ps.length := by have := hyi.idx_le; omega
  have hyDst := hyi.dst_eq; have hyHeld := hyi.held; have hyZero := hyi.zero_above
  rw [heq, List.take_length] at hyDst hyHeld hyZero
  exact ⟨y, (h0.seq hy).mono (by simp only [x₀, Data.set_regs, Function.update_self]; omega),
    ⟨hyi.base, hyDst, hyHeld, hyZero, hyi.frame_below⟩⟩


/-- Recurrence for appending one neighbour to a row middle-arc encoding. -/
theorem midRowEnc_take_succ (p : ℕ) (row ts : List ℕ) {j : ℕ} (hj : j < row.length) :
    ((row.take (j + 1)).filter (· ∈ ts)).flatMap (fun t => [p, t, 0, 0, 0, 1, 1, 0, 0]) =
      ((row.take j).filter (· ∈ ts)).flatMap (fun t => [p, t, 0, 0, 0, 1, 1, 0, 0]) ++
      if row[j] ∈ ts then [p, row[j], 0, 0, 0, 1, 1, 0, 0] else [] := by
  rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.flatMap_append]
  congr 1
  by_cases h : row[j] ∈ ts
  · rw [List.filter_cons, decide_eq_true h, ite_eq_left h]; rfl
  · rw [List.filter_cons, decide_eq_false h, ite_eq_right h]; rfl

/-- Length of the middle-arc encoding for one filtered adjacency row. -/
theorem length_midRowEnc (p : ℕ) (row ts : List ℕ) :
    (((row.filter (· ∈ ts)).flatMap fun t => [p, t, 0, 0, 0, 1, 1, 0, 0])).length =
      9 * (row.filter (· ∈ ts)).length := by
  induction (row.filter (· ∈ ts)) with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero]
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega

/-- Length of `midEnc adj ps ts` is `9 * midEdgeCount adj ps ts`. -/
theorem length_midEnc (adj : List (List ℕ)) (ps ts : List ℕ) :
    (midEnc adj ps ts).length = 9 * midEdgeCount adj ps ts := by
  unfold midEnc midEdgeCount
  induction ps with
  | nil => simp only [List.flatMap_nil, List.length_nil, List.map_nil, List.sum_nil, Nat.mul_zero]
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      length_midRowEnc, ih]
    omega

/-- `midEnc` on an empty prefix is empty. -/
theorem midEnc_nil (adj : List (List ℕ)) (ts : List ℕ) : midEnc adj [] ts = [] := by
  unfold midEnc; rfl

/-- Recurrence for appending one row to `midEnc adj (ps.take i) ts`. -/
theorem midEnc_take_succ (adj : List (List ℕ)) (ps ts : List ℕ)
    {i : ℕ} (hi : i < ps.length) :
    midEnc adj (ps.take (i + 1)) ts =
      midEnc adj (ps.take i) ts ++
        ((adj.getD ps[i] []).filter (· ∈ ts)).flatMap fun t => [ps[i], t, 0, 0, 0, 1, 1, 0, 0] := by
  unfold midEnc
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton]

/-- Appending the `i`-th terminal extends `sinkEnc` by its single encoded sink arc. -/
private theorem sinkEnc_take_succ (n : ℕ) (ts : List ℕ) {i : ℕ} (hi : i < ts.length) :
    sinkEnc n (ts.take (i + 1)) = sinkEnc n (ts.take i) ++ [ts[i], n + 1, 0, 0, 0, 1, 1, 0, 0] := by
  unfold sinkEnc
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton]

/-- Length of `sinkEnc n ts` is `9 * ts.length`. -/
theorem length_sinkEnc (n : ℕ) (ts : List ℕ) : (sinkEnc n ts).length = 9 * ts.length := by
  unfold sinkEnc
  induction ts with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero]
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega

/-- Loop invariant for `writeSinkArcsCode`. -/
private structure SinkArcsInv (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (pref : List ℕ) (mem₀ : ℕ → ℕ) (d : Data 20) : Prop where
  base : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d
  idx_le : d.regs rIdx ≤ ts.length
  dst_eq : d.regs rDst =
    (fr + 2 * adj.length + 2) + (pref ++ sinkEnc adj.length (ts.take (d.regs rIdx))).length
  held : Block.HoldsList (fr + 2 * adj.length + 2)
    (pref ++ sinkEnc adj.length (ts.take (d.regs rIdx))) d.mem
  zero_above : ∀ a, fr + 2 * adj.length + 2 +
    (pref ++ sinkEnc adj.length (ts.take (d.regs rIdx))).length ≤ a → d.mem a = 0
  frame_below : ∀ a < fr + 2 * adj.length + 2, d.mem a = mem₀ a

/-- Helper: one iteration of the `writeSinkArcsCode` loop body. -/
private theorem writeSinkArcs_step {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {pref : List ℕ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hts_mem : Block.HoldsList tsPtr ts mem₀) (hts_fr : tsPtr + ts.length ≤ fr)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length + 9 * ts.length < 2 ^ w)
    (hI : SinkArcsInv adj ps ts offPtr edgePtr psPtr tsPtr fr pref mem₀ d)
    (hc : (Cond.lt rIdx rTsLen).Holds d) :
    ∃ z, ExecWithin w (.seq ram[rA ← rTsPtr + rIdx; rA ← *rA; rB ← rN + rOne]
        (.seq writeUnitArcCode (.op (.bin .add rIdx rIdx rOne)))) d z 13 ∧
      SinkArcsInv adj ps ts offPtr edgePtr psPtr tsPtr fr pref mem₀ z ∧
      ts.length - z.regs rIdx < ts.length - d.regs rIdx := by
  have hi : d.regs rIdx < ts.length := by simpa only [Cond.holds_lt, hI.base.rTsLen_eq] using hc
  set i := d.regs rIdx with hi_eq
  have hts_v : d.mem (tsPtr + i) = ts[i] := by
    rw [hI.frame_below (tsPtr + i) (by omega)]; exact hts_mem.get i hi
  have hlen_take : (pref ++ sinkEnc adj.length (ts.take i)).length = pref.length + 9 * i := by
    rw [List.length_append, length_sinkEnc, List.length_take, Nat.min_eq_left (by omega)]
  have hpre : ∃ d₁, ExecWithin w ram[rA ← rTsPtr + rIdx; rA ← *rA; rB ← rN + rOne] d d₁ 3 ∧
      d₁.regs rA = ts[i] ∧ d₁.regs rB = adj.length + 1 ∧ d₁.mem = d.mem ∧
      ∀ r, r ≠ rA → r ≠ rB → d₁.regs r = d.regs r := by
    have hf_ta : Fits w (tsPtr + i) := fits_iff.mpr (by omega)
    have hf_n1 : Fits w (adj.length + 1) := fits_iff.mpr (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hI.base.rTsPtr_eq, hI.base.rN_eq, hI.base.rOne_eq, hi_eq.symm, hts_v]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, fun r hrA hrB => by wram_simp [hrA, hrB]⟩
  obtain ⟨d₁, h1, h1A, h1B, h1Mem, h1F⟩ := hpre
  obtain ⟨d₂, h2, ⟨h2Dst, h2Held, h2Zero, h2Frame, h2F⟩⟩ := writeUnitArcCode_spec (w := w)
    (pref := pref ++ sinkEnc adj.length (ts.take i)) h1A h1B
    ((h1F rOne (by decide) (by decide)).trans hI.base.rOne_eq)
    ((h1F rStop (by decide) (by decide)).trans hI.base.rStop_eq)
    ((h1F rDst (by decide) (by decide)).trans (by simpa only [← hi_eq] using hI.dst_eq))
    (by rw [h1Mem]; simpa only [← hi_eq] using hI.held)
    (by rw [h1Mem]; simpa only [← hi_eq] using hI.zero_above) (by rw [hlen_take]; omega)
  have h2_idx : d₂.regs rIdx = i :=
    (h2F rIdx (by decide) (by decide) (by decide)).trans
      ((h1F rIdx (by decide) (by decide)).trans hi_eq.symm)
  have h2_one : d₂.regs rOne = 1 :=
    (h2F rOne (by decide) (by decide) (by decide)).trans
      ((h1F rOne (by decide) (by decide)).trans hI.base.rOne_eq)
  let z := d₂.set rIdx (i + 1)
  have h3 : ExecWithin (B := .standard) w (.op (.bin .add rIdx rIdx rOne)) d₂ z 1 := by
    have hfi : Fits w (i + 1) := fits_iff.mpr (by omega)
    simpa only [z, BinOp.eval, h2_idx, h2_one] using
      ExecWithin.bin (w := w) (f := .add) (d := rIdx) (i := rIdx) (j := rOne) (x := d₂)
        (by simpa only [BinOp.eval, h2_idx, h2_one] using hfi)
  have happ : pref ++ sinkEnc adj.length (ts.take (i + 1)) =
      (pref ++ sinkEnc adj.length (ts.take i)) ++ [ts[i], adj.length + 1, 0, 0, 0, 1, 1, 0, 0] := by
    rw [sinkEnc_take_succ adj.length ts hi, List.append_assoc]
  exact ⟨z, (h1.seq (h2.seq h3)).mono (by omega),
    ⟨(hI.base.of_arc_step h1F h2F).set_rIdx,
     by simp only [z, Data.set_regs, Function.update_self]; omega,
     by simp only [z, Data.set_regs, Function.update_self,
          Function.update_of_ne (by decide : rDst ≠ rIdx), happ, h2Dst],
     by simp only [z, Data.set_regs, Data.set_mem, Function.update_self, happ]; exact h2Held,
     fun a ha => by
       simp only [z, Data.set_regs, Data.set_mem, Function.update_self, happ] at ha ⊢
       exact h2Zero a ha,
     fun a ha => (h2Frame a (by omega)).trans (h1Mem ▸ hI.frame_below a ha)⟩,
    by simp only [z, Data.set_regs, Function.update_self]; omega⟩

/-- Specification of `writeSinkArcsCode`: appends the `ts.length` sink arcs at `rDst`. -/
theorem writeSinkArcsCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {pref : List ℕ} {x : Data 20}
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hDst : x.regs rDst = (fr + 2 * adj.length + 2) + pref.length)
    (hheld : Block.HoldsList (fr + 2 * adj.length + 2) pref x.mem)
    (hzero : ∀ a, fr + 2 * adj.length + 2 + pref.length ≤ a → x.mem a = 0)
    (hts_mem : Block.HoldsList tsPtr ts x.mem)
    (hts_fr : tsPtr + ts.length ≤ fr)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length + 9 * ts.length < 2 ^ w) :
    ∃ y, ExecWithin w writeSinkArcsCode x y (15 * ts.length + 3) ∧
      WriteArcsPost adj ps ts offPtr edgePtr psPtr tsPtr fr
        (pref ++ sinkEnc adj.length ts) x.mem y := by
  let x₀ := x.set rIdx 0
  have h0 : ExecWithin (B := .standard) w (.op (.const rIdx 0)) x x₀ 1 :=
    ExecWithin.const (fits_iff.mpr (by omega))
  have hinit : SinkArcsInv adj ps ts offPtr edgePtr psPtr tsPtr fr pref x.mem x₀ :=
    ⟨hb.set_rIdx, by simp only [x₀, Data.set_regs, Function.update_self]; omega,
     by simp only [x₀, Data.set_regs, Function.update_self,
          Function.update_of_ne (by decide : rDst ≠ rIdx), List.take_zero, sinkEnc,
          List.flatMap_nil, List.append_nil, hDst],
     by simp only [x₀, Data.set_regs, Data.set_mem, Function.update_self, List.take_zero, sinkEnc,
          List.flatMap_nil, List.append_nil]; exact hheld,
     fun a ha => by
       simp only [x₀, Data.set_regs, Data.set_mem, Function.update_self, List.take_zero, sinkEnc,
         List.flatMap_nil, List.append_nil] at ha ⊢; exact hzero a ha,
     fun _ _ => rfl⟩
  obtain ⟨y, hy, hyi, hnc⟩ := ExecWithin.loop_invariant (T := 13)
    (SinkArcsInv adj ps ts offPtr edgePtr psPtr tsPtr fr pref x.mem)
    (fun d => ts.length - d.regs rIdx)
    (fun _ hI hc => writeSinkArcs_step hts_mem hts_fr hfit_end hI hc) hinit
  have hge : ts.length ≤ y.regs rIdx := by
    simpa only [Cond.holds_lt, hyi.base.rTsLen_eq, not_lt] using hnc
  have heq : y.regs rIdx = ts.length := by have := hyi.idx_le; omega
  have hyDst := hyi.dst_eq; have hyHeld := hyi.held; have hyZero := hyi.zero_above
  rw [heq, List.take_length] at hyDst hyHeld hyZero
  exact ⟨y, (h0.seq hy).mono (by simp only [x₀, Data.set_regs, Function.update_self]; omega),
    ⟨hyi.base, hyDst, hyHeld, hyZero, hyi.frame_below⟩⟩

/-- Helper: `writeReturnArcCode` when `ts.length = 0` (writes the 9-word zero-capacity arc). -/
private theorem writeReturnArc_zero {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {pref : List ℕ} {x : Data 20} (htz : ts.length = 0)
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hDst : x.regs rDst = (fr + 2 * adj.length + 2) + pref.length)
    (hheld : Block.HoldsList (fr + 2 * adj.length + 2) pref x.mem)
    (hzero : ∀ a, fr + 2 * adj.length + 2 + pref.length ≤ a → x.mem a = 0)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length + 10 < 2 ^ w) :
    ∃ y, ExecWithin w writeReturnArcCode x y 20 ∧
      WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
      Block.HoldsList (fr + 2 * adj.length + 2) (pref ++ retEnc adj.length ts.length) y.mem ∧
      (∀ a, fr + 2 * adj.length + 2 + (pref ++ retEnc adj.length ts.length).length ≤ a →
        y.mem a = 0) ∧
      (∀ a < fr + 2 * adj.length + 2, y.mem a = x.mem a) := by
  set b := fr + 2 * adj.length + 2; set p := b + pref.length
  obtain ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrBase, hrOne, hrStop⟩ := hb
  have hf_le : ∀ v, v ≤ p + 10 → Fits w v := fun v hv => fits_iff.mpr (by omega)
  have hf0 : Fits w 0 := hf_le 0 (by omega); have hf6 : Fits w 6 := hf_le 6 (by omega)
  have hfn1 : Fits w (adj.length + 1) := hf_le _ (by omega)
  have hp1 : Fits w (p + 1) := hf_le _ (by omega)
  have hp6 : Fits w (p + 6) := hf_le _ (by omega)
  have hp61 : Fits w (p + 6 + 1) := hf_le _ (by omega)
  have hp62 : Fits w (p + 6 + 1 + 1) := hf_le _ (by omega)
  have hp9 : Fits w (p + 9) := hf_le _ (by omega)
  unfold writeReturnArcCode
  wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrBase, hrOne,
    hrStop, hDst, htz]
  refine ⟨⟨by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
      by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
      by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
      by wram_simp; assumption, by wram_simp; assumption⟩, ?_, ?_, ?_⟩
  · refine Block.holdsList_append_iff.mpr ⟨hheld.frame fun a _ ha => by
        wram_simp [show a ≠ p by omega, show a ≠ p + 1 by omega, show a ≠ p + 6 by omega,
          show a ≠ p + 6 + 1 by omega, show a ≠ p + 6 + 1 + 1 by omega], ?_⟩
    intro ⟨j, hj⟩
    simp only [retEnc, ite_eq_left htz] at hj ⊢
    have hj9 : j < 9 := by simpa only [Block.length, List.length_cons, List.length_nil] using hj
    have hz := hzero (p + j) (by omega)
    -- Unfold `Block.HoldsList` cell equality to discharge all 9 positions uniformly.
    change _ = ([adj.length + 1, adj.length, 0, 0, 0, 0, 1, 1, 1] : List ℕ)[j]
    simp only [Block.read, Data.set, Data.write]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.getElem_cons_zero, List.getElem_cons_succ];
       repeat (first | rw [Function.update_of_ne (by omega)] |
         (rw [Function.update_apply, ite_eq_left (by omega)]) | exact hz))
  · intro a ha
    simp only [List.length_append, retEnc, ite_eq_left htz, List.length_cons, List.length_nil] at ha
    wram_simp [show a ≠ p by omega, show a ≠ p + 1 by omega, show a ≠ p + 6 by omega,
      show a ≠ p + 6 + 1 by omega, show a ≠ p + 6 + 1 + 1 by omega, hzero a (by omega)]
  · intro a ha
    wram_simp [show a ≠ p by omega, show a ≠ p + 1 by omega, show a ≠ p + 6 by omega,
      show a ≠ p + 6 + 1 by omega, show a ≠ p + 6 + 1 + 1 by omega]

/-- Helper: `writeReturnArcCode` when `ts.length ≠ 0` (writes the 10-word return arc). -/
private theorem writeReturnArc_pos {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {pref : List ℕ} {x : Data 20} (htz : ts.length ≠ 0)
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hDst : x.regs rDst = (fr + 2 * adj.length + 2) + pref.length)
    (hheld : Block.HoldsList (fr + 2 * adj.length + 2) pref x.mem)
    (hzero : ∀ a, fr + 2 * adj.length + 2 + pref.length ≤ a → x.mem a = 0)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length + 10 < 2 ^ w) :
    ∃ y, ExecWithin w writeReturnArcCode x y 20 ∧
      WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
      Block.HoldsList (fr + 2 * adj.length + 2) (pref ++ retEnc adj.length ts.length) y.mem ∧
      (∀ a, fr + 2 * adj.length + 2 + (pref ++ retEnc adj.length ts.length).length ≤ a →
        y.mem a = 0) ∧
      (∀ a < fr + 2 * adj.length + 2, y.mem a = x.mem a) := by
  set b := fr + 2 * adj.length + 2; set p := b + pref.length
  obtain ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrBase, hrOne, hrStop⟩ := hb
  have hf_le : ∀ v, v ≤ p + 10 → Fits w v := fun v hv => fits_iff.mpr (by omega)
  have hf0 : Fits w 0 := hf_le 0 (by omega); have hf5 : Fits w 5 := hf_le 5 (by omega)
  have hfn1 : Fits w (adj.length + 1) := hf_le _ (by omega)
  have hp1 : Fits w (p + 1) := hf_le _ (by omega)
  have hp5 : Fits w (p + 5) := hf_le _ (by omega)
  have hp51 : Fits w (p + 5 + 1) := hf_le _ (by omega)
  have hp52 : Fits w (p + 5 + 1 + 1) := hf_le _ (by omega)
  have hp53 : Fits w (p + 5 + 1 + 1 + 1) := hf_le _ (by omega)
  have hp54 : Fits w (p + 5 + 1 + 1 + 1 + 1) := hf_le _ (by omega)
  have hp9 : Fits w (p + 9) := hf_le _ (by omega)
  have hp10 : Fits w (p + 9 + 1) := hf_le _ (by omega)
  unfold writeReturnArcCode
  wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrBase, hrOne,
    hrStop, hDst, htz]
  refine ⟨⟨by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
      by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
      by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
      by wram_simp; assumption, by wram_simp; assumption⟩, ?_, ?_, ?_⟩
  · refine Block.holdsList_append_iff.mpr ⟨hheld.frame fun a _ ha => by
        wram_simp [show a ≠ p by omega, show a ≠ p + 1 by omega, show a ≠ p + 5 by omega,
          show a ≠ p + 5 + 1 by omega, show a ≠ p + 5 + 1 + 1 by omega,
          show a ≠ p + 5 + 1 + 1 + 1 by omega, show a ≠ p + 5 + 1 + 1 + 1 + 1 by omega], ?_⟩
    intro ⟨j, hj⟩
    simp only [retEnc, ite_eq_right htz] at hj ⊢
    have hj10 : j < 10 := by simpa only [Block.length, List.length_cons, List.length_nil] using hj
    have hz := hzero (p + j) (by omega)
    -- Unfold `Block.HoldsList` cell equality to discharge all 10 positions uniformly.
    change _ = ([adj.length + 1, adj.length, 0, 0, 0, 1, ts.length, 1, 1, 1] : List ℕ)[j]
    simp only [Block.read, Data.set, Data.write]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.getElem_cons_zero, List.getElem_cons_succ];
       repeat (first | rw [Function.update_of_ne (by omega)] |
         (rw [Function.update_apply, ite_eq_left (by omega)]) | exact hz))
  · intro a ha
    simp only [List.length_append, retEnc, ite_eq_right htz, List.length_cons,
      List.length_nil] at ha
    wram_simp [show a ≠ p by omega, show a ≠ p + 1 by omega, show a ≠ p + 5 by omega,
      show a ≠ p + 5 + 1 by omega, show a ≠ p + 5 + 1 + 1 by omega,
      show a ≠ p + 5 + 1 + 1 + 1 by omega, show a ≠ p + 5 + 1 + 1 + 1 + 1 by omega,
      hzero a (by omega)]
  · intro a ha
    wram_simp [show a ≠ p by omega, show a ≠ p + 1 by omega, show a ≠ p + 5 by omega,
      show a ≠ p + 5 + 1 by omega, show a ≠ p + 5 + 1 + 1 by omega,
      show a ≠ p + 5 + 1 + 1 + 1 by omega, show a ≠ p + 5 + 1 + 1 + 1 + 1 by omega]

/-- Postcondition of `writeReturnArcCode`: `WriteBase` holds, `pref ++ retEnc n k` is stored at
`fr + 2 * n + 2`, and memory outside is zero/unchanged. -/
structure WriteReturnArcPost (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (pref : List ℕ) (mem₀ : ℕ → ℕ)
    (y : Data 20) : Prop where
  /-- Base register invariant `WriteBase` holds. -/
  base : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr y
  /-- Memory at `fr + 2 * adj.length + 2` holds `pref ++ retEnc adj.length ts.length`. -/
  holds_list : Block.HoldsList (fr + 2 * adj.length + 2)
    (pref ++ retEnc adj.length ts.length) y.mem
  /-- Memory at or above the end of `pref ++ retEnc adj.length ts.length` is zero. -/
  zero_above : ∀ a, fr + 2 * adj.length + 2 + (pref ++ retEnc adj.length ts.length).length ≤ a →
    y.mem a = 0
  /-- Memory strictly below `fr + 2 * adj.length + 2` is unchanged. -/
  frame_below : ∀ a < fr + 2 * adj.length + 2, y.mem a = mem₀ a

/-- Specification of `writeReturnArcCode`: appends the return arc at `rDst`. -/
theorem writeReturnArcCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {pref : List ℕ} {x : Data 20}
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hDst : x.regs rDst = (fr + 2 * adj.length + 2) + pref.length)
    (hheld : Block.HoldsList (fr + 2 * adj.length + 2) pref x.mem)
    (hzero : ∀ a, fr + 2 * adj.length + 2 + pref.length ≤ a → x.mem a = 0)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length + 10 < 2 ^ w) :
    ∃ y, ExecWithin w writeReturnArcCode x y 20 ∧
      WriteReturnArcPost adj ps ts offPtr edgePtr psPtr tsPtr fr pref x.mem y := by
  by_cases htz : ts.length = 0
  · obtain ⟨y, he, h1, h2, h3, h4⟩ := writeReturnArc_zero htz hb hDst hheld hzero hfit_end
    exact ⟨y, he, ⟨h1, h2, h3, h4⟩⟩
  · obtain ⟨y, he, h1, h2, h3, h4⟩ := writeReturnArc_pos htz hb hDst hheld hzero hfit_end
    exact ⟨y, he, ⟨h1, h2, h3, h4⟩⟩


end Papers.arxiv_2608_30945.RAM.Matching

end
