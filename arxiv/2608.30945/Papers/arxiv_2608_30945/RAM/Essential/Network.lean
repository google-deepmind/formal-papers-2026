/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Essential.NetworkBits
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases
import Papers.arxiv_2608_30945.RAM.Bridge.Essential

/-!
# Writing `essentialFlowInstance` at the frontier in `O(n + m + k)`

This file implements `writeEssentialNetworkCode` on `Fin 16` (`NetReg`). From a held graph
`HoldsGraph mem g adj ts`, a query vertex `v < n`, and a zero-initialized frontier `fr`, it:
1. runs `computeLimbWidthCode` (`RAM/Essential/NetworkBits.lean`) using `[fr, fr + 2 * n + 2)` as
   scratch memory to compute `ℓ = (essentialFlowInstance adj ts v).limbWidth`;
2. writes `len :: (essentialFlowInstance adj ts v).encode` starting at `b = fr + 2 * n + 2`,
   leaving every cell at `a < fr` unchanged and every cell at `a ≥ b + 1 + len` equal to `0`.

Every number in `essentialFlowInstance` is at most `k + 1 < 2 ^ ℓ` (single digit), so each
non-return arc takes 9 words (`[a, b', 0, 0, 0, 1, u, 0, 0]`), the return arc takes 10 words, and
the `2 * n + 2` zero demands take `4 * n + 4` zero words (already zero at the frontier).
Total time is `O(n + m + k)`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM MinCostFlow NetReg

/-! ## Subprograms for writing `len :: I.encode` -/

/-- Phase 1: advance `rFr` to `b = fr + 2 * n + 2`, set `rLogK = K = k + 1`, and write the length
and 3-word header `[len, ℓ, 2n + 2, M]` at `b .. b + 3`, leaving `rPtr = b + 4`. -/
@[expose] def writeNetHeaderCode : Code .standard 16 :=
  ram[
    rFr ← rFr + rN;
    rFr ← rFr + rN;
    rA ← #2;
    rFr ← rFr + rA;
    rLogK ← rK + rOne;
    rA ← #13;
    rPtr ← rN * rA;
    rA ← #9;
    rB ← rM * rA;
    rPtr ← rPtr + rB;
    rB ← rK * rA;
    rPtr ← rPtr + rB;
    rA ← #26;
    rPtr ← rPtr + rA;
    *rFr ← rPtr;
    rPtr ← rFr + rOne;
    *rPtr ← rBits;
    rPtr ← rPtr + rOne;
    rA ← rN + rN;
    rB ← #2;
    rA ← rA + rB;
    *rPtr ← rA;
    rPtr ← rPtr + rOne;
    rA ← rN + rM;
    rA ← rA + rK;
    rA ← rA + rB;
    *rPtr ← rA;
    rPtr ← rPtr + rOne
  ]

/-- Phase 2: write the `n` split arcs `(2x, 2x+1)` and the source arc `(2n, 2v)`. -/
@[expose] def writeSplitAndSrcCode : Code .standard 16 :=
  ram[
    rIdx ← rZero;
    while rIdx < rN do [
      rA ← rIdx + rIdx;
      *rPtr ← rA;
      rPtr ← rPtr + rOne;
      rA ← rA + rOne;
      *rPtr ← rA;
      rA ← #4;
      rPtr ← rPtr + rA;
      *rPtr ← rOne;
      rPtr ← rPtr + rOne;
      if rIdx = rV then [
        *rPtr ← rLogK
      ] else [
        *rPtr ← rOne
      ];
      rA ← #3;
      rPtr ← rPtr + rA;
      rIdx ← rIdx + rOne
    ];
    rA ← rN + rN;
    *rPtr ← rA;
    rPtr ← rPtr + rOne;
    rA ← rV + rV;
    *rPtr ← rA;
    rA ← #4;
    rPtr ← rPtr + rA;
    *rPtr ← rOne;
    rPtr ← rPtr + rOne;
    *rPtr ← rLogK;
    rA ← #3;
    rPtr ← rPtr + rA
  ]

/-- Inner loop of Phase 3: write graph arcs `(2 * x + 1, 2 * y)` for `e ∈ [rLogB, rEnd)`. -/
@[expose] def writeGraphArcsInner : Code .standard 16 :=
  ram[
    while rLogB < rEnd do [
      rA ← rIdx + rIdx;
      rA ← rA + rOne;
      *rPtr ← rA;
      rPtr ← rPtr + rOne;
      rB ← rBits + rLogB;
      rB ← *rB;
      rB ← rB + rB;
      *rPtr ← rB;
      rA ← #4;
      rPtr ← rPtr + rA;
      *rPtr ← rOne;
      rPtr ← rPtr + rOne;
      *rPtr ← rLogK;
      rA ← #3;
      rPtr ← rPtr + rA;
      rLogB ← rLogB + rOne
    ]
  ]

/-- Setup prefix inside each iteration of `writeGraphArcsCode`: load `offsets[x]` and
`offsets[x + 1]` into `rLogB` and `rEnd`. -/
@[expose] def writeGraphArcsPrep : Code .standard 16 :=
  ram[
    rA ← rBits - rN;
    rA ← rA - rOne;
    rA ← rA + rIdx;
    rLogB ← *rA;
    rA ← rA + rOne;
    rEnd ← *rA
  ]

/-- Phase 3: write all `m` graph arcs `(2 * x + 1, 2 * y)` in CSR order. -/
@[expose] def writeGraphArcsCode : Code .standard 16 :=
  ram[
    rA ← #3;
    rBits ← rG + rA;
    rBits ← rBits + rK;
    rBits ← rBits + rN;
    rBits ← rBits + rN;
    rBits ← rBits + rOne;
    rIdx ← rZero;
    while rIdx < rN do [
      ⟪writeGraphArcsPrep⟫;
      ⟪writeGraphArcsInner⟫;
      rIdx ← rIdx + rOne
    ]
  ]

/-- Phase 4: write the `k` terminal arcs `(2t+1, 2n+1)`, the return arc `(2n+1, 2n, K, -1)`, and
advance `rPtr` past the `4 * n + 4` zero demand words. -/
@[expose] def writeTermAndRetCode : Code .standard 16 :=
  ram[
    rA ← #3;
    rBits ← rG + rA;
    rIdx ← rZero;
    while rIdx < rK do [
      rA ← rBits + rIdx;
      rA ← *rA;
      rA ← rA + rA;
      rA ← rA + rOne;
      *rPtr ← rA;
      rPtr ← rPtr + rOne;
      rA ← rN + rN;
      rA ← rA + rOne;
      *rPtr ← rA;
      rA ← #4;
      rPtr ← rPtr + rA;
      *rPtr ← rOne;
      rPtr ← rPtr + rOne;
      *rPtr ← rLogK;
      rA ← #3;
      rPtr ← rPtr + rA;
      rIdx ← rIdx + rOne
    ];
    rA ← rN + rN;
    rB ← rA + rOne;
    *rPtr ← rB;
    rPtr ← rPtr + rOne;
    *rPtr ← rA;
    rA ← #4;
    rPtr ← rPtr + rA;
    *rPtr ← rOne;
    rPtr ← rPtr + rOne;
    *rPtr ← rLogK;
    rPtr ← rPtr + rOne;
    *rPtr ← rOne;
    rPtr ← rPtr + rOne;
    *rPtr ← rOne;
    rPtr ← rPtr + rOne;
    *rPtr ← rOne;
    rPtr ← rPtr + rOne;
    rA ← #4;
    rB ← rN * rA;
    rPtr ← rPtr + rB;
    rPtr ← rPtr + rA
  ]

/-- Complete routine writing `len :: (essentialFlowInstance adj ts v).encode` at
`b = fr + 2 * n + 2` from a held graph `HoldsGraph mem g adj ts`. -/
@[expose] def writeEssentialNetworkCode : Code .standard 16 :=
  ram[
    ⟪computeLimbWidthCode⟫;
    ⟪writeNetHeaderCode⟫;
    ⟪writeSplitAndSrcCode⟫;
    ⟪writeGraphArcsCode⟫;
    ⟪writeTermAndRetCode⟫
  ]

/-- `writeEssentialNetworkCode` is `rand`-free. -/
theorem isRandFree_writeEssentialNetworkCode : writeEssentialNetworkCode.IsRandFree := by
  decide +kernel

/-! ## Block-writing helpers -/

/-- Writing the four nonzero slots of a 9-word non-return arc at `p` into zero memory produces
`Block.HoldsList p [a₀, b₀, 0, 0, 0, 1, u, 0, 0]`. -/
private theorem holdsList_nonReturnArc {mem : ℕ → ℕ} {p a₀ b₀ u : ℕ}
    (hzero : ∀ a, p ≤ a → mem a = 0) :
    let m' := Function.update
      (Function.update (Function.update (Function.update mem p a₀) (p + 1) b₀) (p + 5) 1)
      (p + 6) u
    Block.HoldsList p [a₀, b₀, 0, 0, 0, 1, u, 0, 0] m' ∧
      (∀ a, a < p → m' a = mem a) ∧
      (∀ a, p + 9 ≤ a → m' a = 0) := by
  intro m'
  refine ⟨fun ⟨i, hi⟩ => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    -- Expose `m' (p + i) = ...` before case-splitting on `i : ℕ`.
    change m' (p + i) = _
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> dsimp only [m']
    · simp only [Nat.add_zero, Function.update_apply, show p ≠ p + 6 by omega,
        show p ≠ p + 5 by omega, show p ≠ p + 1 by omega, ↓reduceIte]; rfl
    · simp only [Function.update_apply, show p + 1 ≠ p + 6 by omega,
        show p + 1 ≠ p + 5 by omega, ↓reduceIte]; rfl
    · simp only [Function.update_apply, show p + 2 ≠ p + 6 by omega, show p + 2 ≠ p + 5 by omega,
        show p + 2 ≠ p + 1 by omega, show p + 2 ≠ p by omega, ↓reduceIte,
        hzero (p + 2) (by omega)]; rfl
    · simp only [Function.update_apply, show p + 3 ≠ p + 6 by omega, show p + 3 ≠ p + 5 by omega,
        show p + 3 ≠ p + 1 by omega, show p + 3 ≠ p by omega, ↓reduceIte,
        hzero (p + 3) (by omega)]; rfl
    · simp only [Function.update_apply, show p + 4 ≠ p + 6 by omega, show p + 4 ≠ p + 5 by omega,
        show p + 4 ≠ p + 1 by omega, show p + 4 ≠ p by omega, ↓reduceIte,
        hzero (p + 4) (by omega)]; rfl
    · simp only [Function.update_apply, show p + 5 ≠ p + 6 by omega, ↓reduceIte]; rfl
    · simp only [Function.update_apply, ↓reduceIte]; rfl
    · simp only [Function.update_apply, show p + 7 ≠ p + 6 by omega, show p + 7 ≠ p + 5 by omega,
        show p + 7 ≠ p + 1 by omega, show p + 7 ≠ p by omega, ↓reduceIte,
        hzero (p + 7) (by omega)]; rfl
    · simp only [Function.update_apply, show p + 8 ≠ p + 6 by omega, show p + 8 ≠ p + 5 by omega,
        show p + 8 ≠ p + 1 by omega, show p + 8 ≠ p by omega, ↓reduceIte,
        hzero (p + 8) (by omega)]; rfl
    · omega
  · dsimp only [m']
    simp only [Function.update_apply, show a ≠ p + 6 by omega, show a ≠ p + 5 by omega,
      show a ≠ p + 1 by omega, show a ≠ p by omega, ↓reduceIte]
  · dsimp only [m']
    simp only [Function.update_apply, show a ≠ p + 6 by omega, show a ≠ p + 5 by omega,
      show a ≠ p + 1 by omega, show a ≠ p by omega, ↓reduceIte, hzero a (by omega)]

/-- Writing the seven nonzero slots of the 10-word return arc at `p` into zero memory produces
`Block.HoldsList p [a₀, b₀, 0, 0, 0, 1, u, 1, 1, 1]`. -/
private theorem holdsList_returnArc {mem : ℕ → ℕ} {p a₀ b₀ u : ℕ}
    (hzero : ∀ a, p ≤ a → mem a = 0) :
    let m' := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update mem p a₀) (p + 1) b₀) (p + 5) 1)
      (p + 6) u) (p + 7) 1) (p + 8) 1) (p + 9) 1
    Block.HoldsList p [a₀, b₀, 0, 0, 0, 1, u, 1, 1, 1] m' ∧
      (∀ a, a < p → m' a = mem a) ∧
      (∀ a, p + 10 ≤ a → m' a = 0) := by
  intro m'
  refine ⟨fun ⟨i, hi⟩ => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    -- Expose `m' (p + i) = ...` before case-splitting on `i : ℕ`.
    change m' (p + i) = _
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> dsimp only [m']
    · simp only [Nat.add_zero, Function.update_apply, show p ≠ p + 9 by omega,
        show p ≠ p + 8 by omega, show p ≠ p + 7 by omega, show p ≠ p + 6 by omega,
        show p ≠ p + 5 by omega, show p ≠ p + 1 by omega, ↓reduceIte]; rfl
    · simp only [Function.update_apply, show p + 1 ≠ p + 9 by omega, show p + 1 ≠ p + 8 by omega,
        show p + 1 ≠ p + 7 by omega, show p + 1 ≠ p + 6 by omega, show p + 1 ≠ p + 5 by omega,
        ↓reduceIte]; rfl
    · simp only [Function.update_apply, show p + 2 ≠ p + 9 by omega, show p + 2 ≠ p + 8 by omega,
        show p + 2 ≠ p + 7 by omega, show p + 2 ≠ p + 6 by omega, show p + 2 ≠ p + 5 by omega,
        show p + 2 ≠ p + 1 by omega, show p + 2 ≠ p by omega, ↓reduceIte,
        hzero (p + 2) (by omega)]; rfl
    · simp only [Function.update_apply, show p + 3 ≠ p + 9 by omega, show p + 3 ≠ p + 8 by omega,
        show p + 3 ≠ p + 7 by omega, show p + 3 ≠ p + 6 by omega, show p + 3 ≠ p + 5 by omega,
        show p + 3 ≠ p + 1 by omega, show p + 3 ≠ p by omega, ↓reduceIte,
        hzero (p + 3) (by omega)]; rfl
    · simp only [Function.update_apply, show p + 4 ≠ p + 9 by omega, show p + 4 ≠ p + 8 by omega,
        show p + 4 ≠ p + 7 by omega, show p + 4 ≠ p + 6 by omega, show p + 4 ≠ p + 5 by omega,
        show p + 4 ≠ p + 1 by omega, show p + 4 ≠ p by omega, ↓reduceIte,
        hzero (p + 4) (by omega)]; rfl
    · simp only [Function.update_apply, show p + 5 ≠ p + 9 by omega, show p + 5 ≠ p + 8 by omega,
        show p + 5 ≠ p + 7 by omega, show p + 5 ≠ p + 6 by omega, ↓reduceIte]; rfl
    · simp only [Function.update_apply, show p + 6 ≠ p + 9 by omega, show p + 6 ≠ p + 8 by omega,
        show p + 6 ≠ p + 7 by omega, ↓reduceIte]; rfl
    · simp only [Function.update_apply, show p + 7 ≠ p + 9 by omega, show p + 7 ≠ p + 8 by omega,
        ↓reduceIte]; rfl
    · simp only [Function.update_apply, show p + 8 ≠ p + 9 by omega, ↓reduceIte]; rfl
    · simp only [Function.update_apply, ↓reduceIte]; rfl
    · omega
  · dsimp only [m']
    simp only [Function.update_apply, show a ≠ p + 9 by omega, show a ≠ p + 8 by omega,
      show a ≠ p + 7 by omega, show a ≠ p + 6 by omega, show a ≠ p + 5 by omega,
      show a ≠ p + 1 by omega, show a ≠ p by omega, ↓reduceIte]
  · dsimp only [m']
    simp only [Function.update_apply, show a ≠ p + 9 by omega, show a ≠ p + 8 by omega,
      show a ≠ p + 7 by omega, show a ≠ p + 6 by omega, show a ≠ p + 5 by omega,
      show a ≠ p + 1 by omega, show a ≠ p by omega, ↓reduceIte, hzero a (by omega)]

/-- Shared register invariant across Phases 1–4 of writing `essentialFlowInstance`. -/
private structure WriteRegs (g v b n k m : ℕ) (d : Data 16) : Prop where
  rZero_eq : d.regs rZero = 0
  rOne_eq : d.regs rOne = 1
  rG_eq : d.regs rG = g
  rV_eq : d.regs rV = v
  rFr_eq : d.regs rFr = b
  rN_eq : d.regs rN = n
  rK_eq : d.regs rK = k
  rM_eq : d.regs rM = m
  rLogK_eq : d.regs rLogK = k + 1

/-! ## Specifications of Phases 1–4 -/

/-- Specification of `writeNetHeaderCode`: 28 instructions. -/
private theorem writeNetHeaderCode_spec {g v fr w : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 16} (hb : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) x)
    (hbits : x.regs rBits = (essentialFlowInstance adj ts v).limbWidth)
    (hzero : ∀ a, fr + 2 * adj.length + 2 ≤ a → x.mem a = 0)
    (hfit : Fits w (fr + 15 * adj.length + 9 * edgeCount adj + 9 * ts.length + 29)) :
    let n := adj.length; let k := ts.length; let m := edgeCount adj
    let b := fr + 2 * n + 2
    let I := essentialFlowInstance adj ts v
    ∃ y, ExecWithin w writeNetHeaderCode x y 28 ∧
      WriteRegs g v b n k m y ∧
      y.regs rPtr = b + 4 ∧
      y.mem b = I.encode.length ∧
      Block.HoldsList (b + 1) [I.limbWidth, I.n, I.m] y.mem ∧
      (∀ a, a < b → y.mem a = x.mem a) ∧
      (∀ a, b + 4 ≤ a → y.mem a = 0) := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set b := fr + 2 * n + 2; set I := essentialFlowInstance adj ts v
  have hlen := essentialFlowInstance_encode_length adj ts v
  have hm_eq : (essentialFlowInstance adj ts v).m =
      adj.length + 1 + edgeCount adj + ts.length + 1 := essentialFlowInstance_m adj ts v
  have hf : ∀ z, z ≤ fr + 15 * n + 9 * m + 9 * k + 29 → Fits w z := fun z hz => hfit.of_le hz
  have hf_b : Fits w (fr + n + n + 2) := hf _ (by omega)
  have hf_len : Fits w (n * 13 + m * 9 + k * 9 + 26) := hf _ (by omega)
  have hf_b4 : Fits w (fr + n + n + 2 + 1 + 1 + 1 + 1) := hf _ (by omega)
  have hf_2n2 : Fits w (n + n + 2) := hf _ (by omega)
  have hf_M : Fits w (n + m + k + 2) := hf _ (by omega)
  have hf_K : Fits w (k + 1) := hf _ (by omega)
  unfold writeNetHeaderCode
  wram_exec [hb.rZero_eq, hb.rOne_eq, hb.rG_eq, hb.rV_eq, hb.rFr_eq, hb.rN_eq, hb.rK_eq,
    hb.rM_eq, hbits]
  have hb_eq : fr + n + n + 2 = b := by omega
  refine ⟨⟨by wram_simp [hb.rZero_eq], by wram_simp [hb.rOne_eq], by wram_simp [hb.rG_eq],
      by wram_simp [hb.rV_eq], by wram_simp; omega, by wram_simp [hb.rN_eq],
      by wram_simp [hb.rK_eq], by wram_simp [hb.rM_eq], by wram_simp⟩,
    by wram_simp; omega, ?_, ?_, ?_, ?_⟩
  · wram_simp [show b ≠ fr + n + n + 2 + 1 + 1 + 1 by omega,
      show b ≠ fr + n + n + 2 + 1 + 1 by omega, show b ≠ fr + n + n + 2 + 1 by omega,
      hb_eq]
    rw [show I.encode.length = 13 * n + 9 * m + 9 * k + 26 from hlen]; omega
  · intro ⟨i, hi⟩
    simp only [List.length_cons, List.length_nil] at hi
    dsimp only [Block.HoldsList, Block.Realizes, Block.read]
    rw [Fin.getElem_fin]
    rcases i with _ | _ | _ | i
    · rw [show b + 1 + 0 = fr + n + n + 2 + 1 by omega]
      wram_simp [show fr + n + n + 2 + 1 ≠ fr + n + n + 2 + 1 + 1 + 1 by omega,
        show fr + n + n + 2 + 1 ≠ fr + n + n + 2 + 1 + 1 by omega, List.getElem_cons_zero]
    · rw [show b + 1 + 1 = fr + n + n + 2 + 1 + 1 by omega]
      wram_simp [show fr + n + n + 2 + 1 + 1 ≠ fr + n + n + 2 + 1 + 1 + 1 by omega,
        List.getElem_cons_succ, List.getElem_cons_zero]
      dsimp only [I, essentialFlowInstance, n]; omega
    · rw [show b + 1 + 2 = fr + n + n + 2 + 1 + 1 + 1 by omega]
      wram_simp [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show I.m = n + 1 + m + k + 1 from hm_eq]; omega
    · omega
  · intro a ha
    wram_simp [show a ≠ fr + n + n + 2 + 1 + 1 + 1 by omega,
      show a ≠ fr + n + n + 2 + 1 + 1 by omega, show a ≠ fr + n + n + 2 + 1 by omega,
      show a ≠ fr + n + n + 2 by omega]
  · intro a ha
    wram_simp [show a ≠ fr + n + n + 2 + 1 + 1 + 1 by omega,
      show a ≠ fr + n + n + 2 + 1 + 1 by omega, show a ≠ fr + n + n + 2 + 1 by omega,
      show a ≠ fr + n + n + 2 by omega, hzero a (by omega)]

/-- Shared helper: `flatMap (Edge.encode ℓ)` has length `9 * l.length` when every edge encodes to
9 words. -/
private theorem flatMap_edgeEncode_length_nine {ℓ : ℕ} {l : List Edge}
    (hl : ∀ e ∈ l, (e.encode ℓ).length = 9) :
    (l.flatMap (Edge.encode ℓ)).length = 9 * l.length := by
  induction l with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero]
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hl e (List.mem_cons_self ..), ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')]; omega

/-- Loop invariant for the split-arc loop of `writeSplitAndSrcCode`. -/
private structure SplitArcInv (g v b p₀ : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (m₀ : ℕ → ℕ) (d : Data 16) : Prop where
  idx_le : d.regs rIdx ≤ adj.length
  regs : WriteRegs g v b adj.length ts.length (edgeCount adj) d
  ptr_eq : d.regs rPtr = p₀ + 9 * d.regs rIdx
  holds : Block.HoldsList p₀
    (((List.range (d.regs rIdx)).map fun u =>
      arc (2 * u) (2 * u + 1) (if u = v then ts.length + 1 else 1) 0).flatMap
      (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) d.mem
  mem_below : ∀ a, a < p₀ → d.mem a = m₀ a
  mem_zero : ∀ a, p₀ + 9 * d.regs rIdx ≤ a → d.mem a = 0

/-- Length of the encoded first `q` split arcs is `9 * q`. -/
private theorem splitArcs_encoded_length (adj : List (List ℕ)) (ts : List ℕ) (v q : ℕ) :
    (((List.range q).map fun u =>
      arc (2 * u) (2 * u + 1) (if u = v then ts.length + 1 else 1) 0).flatMap
      (Edge.encode (essentialFlowInstance adj ts v).limbWidth)).length = 9 * q := by
  have hK := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  have h1 : 1 < 2 ^ (essentialFlowInstance adj ts v).limbWidth := by omega
  rw [flatMap_edgeEncode_length_nine]
  · simp only [List.length_map, List.length_range]
  · intro e he; obtain ⟨u, _, rfl⟩ := List.mem_map.mp he
    split_ifs
    · rw [edgeEncode_nonReturn (by omega) hK]; rfl
    · rw [edgeEncode_nonReturn (by decide) h1]; rfl

/-- Shared post-state proof for one split-arc iteration with capacity `cap`. -/
private theorem writeSplitBody_post {g v b p₀ u cap : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} {d : Data 16} (hI : SplitArcInv g v b p₀ adj ts m₀ d)
    (hidx : d.regs rIdx = u) (hlt : u < adj.length)
    (henc : (arc (2 * u) (2 * u + 1) (if u = v then ts.length + 1 else 1) 0).encode
      (essentialFlowInstance adj ts v).limbWidth = [u + u, u + u + 1, 0, 0, 0, 1, cap, 0, 0]) :
    let p := p₀ + 9 * u
    let z := (((d.set rA (u + u)).write p (u + u)).set rPtr (p + 1) |>.set rA (u + u + 1)
      |>.write (p + 1) (u + u + 1) |>.set rA 4 |>.set rPtr (p + 1 + 4) |>.write (p + 1 + 4) 1
      |>.set rPtr (p + 1 + 4 + 1) |>.write (p + 1 + 4 + 1) cap |>.set rA 3
      |>.set rPtr (p + 1 + 4 + 1 + 3) |>.set rIdx (u + 1))
    SplitArcInv g v b p₀ adj ts m₀ z ∧ adj.length - z.regs rIdx < adj.length - u := by
  intro p z
  have hdw := hI.regs
  have harc := holdsList_nonReturnArc (a₀ := u + u) (b₀ := u + u + 1) (u := cap)
    (hidx ▸ hI.mem_zero)
  have hsucc : (((List.range (u + 1)).map fun q =>
      arc (2 * q) (2 * q + 1) (if q = v then ts.length + 1 else 1) 0).flatMap
      (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) =
      (((List.range u).map fun q =>
        arc (2 * q) (2 * q + 1) (if q = v then ts.length + 1 else 1) 0).flatMap
        (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) ++
        [u + u, u + u + 1, 0, 0, 0, 1, cap, 0, 0] := by
    simp only [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, henc]
  have hupd : z.mem = Function.update (Function.update (Function.update (Function.update d.mem p
      (u + u)) (p + 1) (u + u + 1)) (p + 5) 1) (p + 6) cap := by
    simp only [z, Data.set_mem, Data.write_mem, show p + 1 + 4 = p + 5 by omega,
      show p + 1 + 4 + 1 = p + 6 by omega]
  have hri : z.regs rIdx = u + 1 := by dsimp only [z]; wram_simp
  obtain ⟨harc_hl, harc_lo, harc_hi⟩ := harc
  refine ⟨⟨by rw [hri]; omega,
    ⟨by dsimp only [z]; wram_simp [hdw.rZero_eq], by dsimp only [z]; wram_simp [hdw.rOne_eq],
      by dsimp only [z]; wram_simp [hdw.rG_eq], by dsimp only [z]; wram_simp [hdw.rV_eq],
      by dsimp only [z]; wram_simp [hdw.rFr_eq], by dsimp only [z]; wram_simp [hdw.rN_eq],
      by dsimp only [z]; wram_simp [hdw.rK_eq], by dsimp only [z]; wram_simp [hdw.rM_eq],
      by dsimp only [z]; wram_simp [hdw.rLogK_eq]⟩,
    by rw [hri]; dsimp only [z]; wram_simp; omega, ?_,
    fun a ha => by rw [hupd]; exact (harc_lo a (by omega)).trans (hI.mem_below a ha),
    fun a ha => by rw [hri] at ha; rw [hupd]; exact harc_hi a (by omega)⟩, by rw [hri]; omega⟩
  rw [hri, hsucc, hupd]
  exact ((hidx ▸ hI.holds).frame fun a _ ha =>
    harc_lo a (by rw [splitArcs_encoded_length] at ha; omega)).append
    (by rw [splitArcs_encoded_length]; exact harc_hl)

/-- Single iteration of the split-arc loop in `writeSplitAndSrcCode`. -/
private theorem writeSplitBody_step {g v b w p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (hfit : Fits w (p₀ + 9 * adj.length + 9))
    {d : Data 16} (hI : SplitArcInv g v b p₀ adj ts m₀ d) (hc : (Cond.lt rIdx rN).Holds d) :
    ∃ z, ExecWithin w ram[
        rA ← rIdx + rIdx; *rPtr ← rA; rPtr ← rPtr + rOne; rA ← rA + rOne; *rPtr ← rA;
        rA ← #4; rPtr ← rPtr + rA; *rPtr ← rOne; rPtr ← rPtr + rOne;
        if rIdx = rV then [ *rPtr ← rLogK ] else [ *rPtr ← rOne ];
        rA ← #3; rPtr ← rPtr + rA; rIdx ← rIdx + rOne] d z 15 ∧
      SplitArcInv g v b p₀ adj ts m₀ z ∧ adj.length - z.regs rIdx < adj.length - d.regs rIdx := by
  have hK_lt := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  have h1_lt : 1 < 2 ^ (essentialFlowInstance adj ts v).limbWidth := by omega
  have hdw := hI.regs
  have hlt : d.regs rIdx < adj.length := by simpa only [Cond.holds_lt, hdw.rN_eq] using hc
  generalize hidx : d.regs rIdx = u at hlt ⊢
  set p := p₀ + 9 * u
  have hdptr : d.regs rPtr = p := by rw [hI.ptr_eq, hidx]
  have hf_p9 : Fits w (p + 9) := hfit.of_le (by omega)
  have hf_2u1 : Fits w (u + u + 1) := hfit.of_le (by omega)
  have hf_p63 : Fits w (p + 1 + 4 + 1 + 3) := hfit.of_le (by omega)
  have hf_u1 : Fits w (u + 1) := hfit.of_le (by omega)
  wram_exec [hdw.rZero_eq, hdw.rOne_eq, hdw.rV_eq, hdw.rLogK_eq, hidx, hdptr]
  · exact writeSplitBody_post hI hidx hlt
      (by rw [ite_eq_left hc, edgeEncode_nonReturn (by omega) hK_lt, show 2 * u = u + u by omega])
  · exact writeSplitBody_post hI hidx hlt
      (by rw [ite_eq_right hc, edgeEncode_nonReturn (by decide) h1_lt, show 2 * u = u + u by omega])

/-- Appending the encoded source arc `(2 * n, 2 * v, k + 1, 0)` after the split-arc loop. -/
private theorem writeSrcArc_holds {p₀ v : ℕ} {adj : List (List ℕ)} {ts : List ℕ} {mem : ℕ → ℕ}
    (hhl₁ : Block.HoldsList p₀
      (((List.range adj.length).map fun u =>
        arc (2 * u) (2 * u + 1) (if u = v then ts.length + 1 else 1) 0).flatMap
        (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) mem)
    (hzero₁ : ∀ a, p₀ + 9 * adj.length ≤ a → mem a = 0) :
    let n := adj.length; let k := ts.length; let ℓ := (essentialFlowInstance adj ts v).limbWidth
    let mem' := Function.update (Function.update (Function.update (Function.update mem
      (p₀ + 9 * n) (n + n)) (p₀ + 9 * n + 1) (v + v)) (p₀ + 9 * n + 5) 1) (p₀ + 9 * n + 6) (k + 1)
    Block.HoldsList p₀ ((((List.range n).map fun u =>
        arc (2 * u) (2 * u + 1) (if u = v then k + 1 else 1) 0) ++
        [arc (2 * n) (2 * v) (k + 1) 0]).flatMap (Edge.encode ℓ)) mem' := by
  intro n k ℓ mem'
  have hK_lt : k + 1 < 2 ^ ℓ := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  obtain ⟨hsrc_hl, hsrc_lo, _⟩ :=
    holdsList_nonReturnArc (a₀ := n + n) (b₀ := v + v) (u := k + 1) hzero₁
  have hsrc_enc : ([arc (2 * n) (2 * v) (k + 1) 0]).flatMap (Edge.encode ℓ) =
      [n + n, v + v, 0, 0, 0, 1, k + 1, 0, 0] := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      edgeEncode_nonReturn (by omega) hK_lt, show 2 * n = n + n by omega,
      show 2 * v = v + v by omega]
  rw [List.flatMap_append, hsrc_enc]
  exact (hhl₁.frame fun a _ ha =>
    hsrc_lo a (by rw [splitArcs_encoded_length] at ha; omega)).append
    (by rw [splitArcs_encoded_length]; exact hsrc_hl)

/-- Specification of `writeSplitAndSrcCode`: `17 * n + 15` instructions. -/
private theorem writeSplitAndSrcCode_spec {g v b w p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 16} (hw : WriteRegs g v b adj.length ts.length (edgeCount adj) x)
    (hp₀ : x.regs rPtr = p₀)
    (hzero : ∀ a, p₀ ≤ a → x.mem a = 0)
    (hfit : Fits w (p₀ + 9 * adj.length + 9))
    (hfit_2v : Fits w (2 * v)) :
    let n := adj.length; let k := ts.length; let m := edgeCount adj
    let ℓ := (essentialFlowInstance adj ts v).limbWidth
    let splitEdges :=
      (List.range n).map fun u => arc (2 * u) (2 * u + 1) (if u = v then k + 1 else 1) 0
    let srcEdges := [arc (2 * n) (2 * v) (k + 1) 0]
    ∃ y, ExecWithin w writeSplitAndSrcCode x y (17 * n + 15) ∧
      WriteRegs g v b n k m y ∧
      y.regs rPtr = p₀ + 9 * n + 9 ∧
      Block.HoldsList p₀ ((splitEdges ++ srcEdges).flatMap (Edge.encode ℓ)) y.mem ∧
      (∀ a, a < p₀ → y.mem a = x.mem a) ∧
      (∀ a, p₀ + 9 * n + 9 ≤ a → y.mem a = 0) := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  unfold writeSplitAndSrcCode; refine WP.exists_execWithin ?_
  wram_exec [hw.rZero_eq]
  refine WP.name fun d₀ hd₀ => ?_
  have hI0 : SplitArcInv g v b p₀ adj ts x.mem d₀ := by
    rw [hd₀]
    exact ⟨by wram_simp; exact Nat.zero_le _,
      ⟨by wram_simp [hw.rZero_eq], by wram_simp [hw.rOne_eq], by wram_simp [hw.rG_eq],
        by wram_simp [hw.rV_eq], by wram_simp [hw.rFr_eq], by wram_simp [hw.rN_eq]; rfl,
        by wram_simp [hw.rK_eq]; rfl, by wram_simp [hw.rM_eq]; rfl,
        by wram_simp [hw.rLogK_eq]; rfl⟩,
      by wram_simp [hp₀], by wram_simp; exact Block.holdsList_nil p₀ _, fun _ _ => by wram_simp,
      fun a ha => by wram_simp at ha; wram_simp [hzero a (by omega)]⟩
  obtain ⟨d₁, hd₁, hI₁, hnc₁⟩ := ExecWithin.loop_invariant (T := 15)
    (SplitArcInv g v b p₀ adj ts x.mem) (fun d => n - d.regs rIdx)
    (fun _ hI hc => writeSplitBody_step hfit hI hc) hI0
  have heq₁ : d₁.regs rIdx = n :=
    Nat.le_antisymm hI₁.idx_le (by simpa only [Cond.holds_lt, hI₁.regs.rN_eq, not_lt] using hnc₁)
  have hw₁ := hI₁.regs; have hptr₁ : d₁.regs rPtr = p₀ + 9 * n := heq₁ ▸ hI₁.ptr_eq
  have hhl₁ := heq₁ ▸ hI₁.holds; have hzero₁ := heq₁ ▸ hI₁.mem_zero
  refine WP.of_execWithin hd₁ ?_
  have hf_2n : Fits w (n + n) := hfit.of_le (by omega)
  have hf_2v' : Fits w (v + v) := hfit_2v.of_le (by omega)
  have hf_p9 : Fits w (p₀ + 9 * n + 1 + 4 + 1 + 3) := hfit.of_le (by omega)
  wram_exec [hw₁.rZero_eq, hw₁.rOne_eq, hw₁.rN_eq, hw₁.rV_eq, hw₁.rLogK_eq, hptr₁]
  refine ⟨⟨by wram_simp [hw₁.rZero_eq], by wram_simp [hw₁.rOne_eq], by wram_simp [hw₁.rG_eq],
      by wram_simp [hw₁.rV_eq], by wram_simp [hw₁.rFr_eq], by wram_simp [hw₁.rN_eq]; rfl,
      by wram_simp [hw₁.rK_eq]; rfl, by wram_simp [hw₁.rM_eq]; rfl,
      by wram_simp [hw₁.rLogK_eq]; rfl⟩,
    by wram_simp, ?_, ?_, ?_⟩
  · simpa only [Data.set_mem, Data.write_mem, show p₀ + 9 * n + 1 + 4 = p₀ + 9 * n + 5 by omega,
      show p₀ + 9 * n + 1 + 4 + 1 = p₀ + 9 * n + 6 by omega] using writeSrcArc_holds hhl₁ hzero₁
  · intro a ha
    wram_simp [show a ≠ p₀ + 9 * n + 1 + 4 + 1 by omega, show a ≠ p₀ + 9 * n + 1 + 4 by omega,
      show a ≠ p₀ + 9 * n + 1 by omega, show a ≠ p₀ + 9 * n by omega, hI₁.mem_below a ha]
  · intro a ha
    wram_simp [show a ≠ p₀ + 9 * n + 1 + 4 + 1 by omega, show a ≠ p₀ + 9 * n + 1 + 4 by omega,
      show a ≠ p₀ + 9 * n + 1 by omega, show a ≠ p₀ + 9 * n by omega, hzero₁ a (by omega)]

/-- Loop invariant for `writeGraphArcsInner`. -/
private structure GraphInnerInv (g v b u p₀ : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (hu : u < adj.length) (m₀ : ℕ → ℕ) (d : Data 16) : Prop where
  lb_ge : fwdOffset adj u ≤ d.regs rLogB
  lb_le : d.regs rLogB ≤ fwdOffset adj (u + 1)
  regs : WriteRegs g v b adj.length ts.length (edgeCount adj) d
  idx_eq : d.regs rIdx = u
  bits_eq : d.regs rBits = tgtAddr g adj.length ts.length
  end_eq : d.regs rEnd = fwdOffset adj (u + 1)
  ptr_eq : d.regs rPtr = p₀ + 9 * (d.regs rLogB - fwdOffset adj u)
  holds : Block.HoldsList p₀
    ((((adj[u]'hu).take (d.regs rLogB - fwdOffset adj u)).map fun y =>
      arc (2 * u + 1) (2 * y) (ts.length + 1) 0).flatMap
      (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) d.mem
  mem_below : ∀ a, a < p₀ → d.mem a = m₀ a
  mem_zero : ∀ a, p₀ + 9 * (d.regs rLogB - fwdOffset adj u) ≤ a → d.mem a = 0

/-- Memory-holds step for appending the `j`-th outgoing graph arc of `u`. -/
private theorem writeGraphArcsInner_holds {v u j p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {mem : ℕ → ℕ} (hu : u < adj.length) (hjlt : j < adj[u].length)
    (hhl : Block.HoldsList p₀
      ((((adj[u]'hu).take j).map fun y => arc (2 * u + 1) (2 * y) (ts.length + 1) 0).flatMap
        (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) mem)
    (hzero : ∀ a, p₀ + 9 * j ≤ a → mem a = 0) :
    let k := ts.length; let ℓ := (essentialFlowInstance adj ts v).limbWidth; let p := p₀ + 9 * j
    let mem' := Function.update (Function.update (Function.update (Function.update mem p
      (u + u + 1)) (p + 1) (adj[u][j] + adj[u][j])) (p + 5) 1) (p + 6) (k + 1)
    Block.HoldsList p₀
      ((((adj[u]'hu).take (j + 1)).map fun y => arc (2 * u + 1) (2 * y) (k + 1) 0).flatMap
        (Edge.encode ℓ)) mem' ∧
    (∀ a, a < p → mem' a = mem a) ∧ (∀ a, p + 9 ≤ a → mem' a = 0) := by
  intro k ℓ p mem'
  have hK_lt : k + 1 < 2 ^ ℓ := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  obtain ⟨harc_hl, harc_lo, harc_hi⟩ :=
    holdsList_nonReturnArc (a₀ := u + u + 1) (b₀ := adj[u][j] + adj[u][j]) (u := k + 1) hzero
  have hlen_j : (((adj[u].take j).map fun y => arc (2 * u + 1) (2 * y) (k + 1) 0).flatMap
      (Edge.encode ℓ)).length = 9 * j := by
    rw [flatMap_edgeEncode_length_nine]
    · simp only [List.length_map, List.length_take]; omega
    · intro a ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      rw [edgeEncode_nonReturn (by omega) hK_lt]; rfl
  have hsucc : (((adj[u].take (j + 1)).map fun y => arc (2 * u + 1) (2 * y) (k + 1) 0).flatMap
      (Edge.encode ℓ)) = (((adj[u].take j).map fun y => arc (2 * u + 1) (2 * y) (k + 1) 0).flatMap
      (Edge.encode ℓ)) ++ [u + u + 1, adj[u][j] + adj[u][j], 0, 0, 0, 1, k + 1, 0, 0] := by
    simp only [List.take_succ_eq_append_getElem hjlt, List.map_append, List.map_singleton,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      edgeEncode_nonReturn (by omega) hK_lt, show 2 * u + 1 = u + u + 1 by omega,
      show 2 * adj[u][j] = adj[u][j] + adj[u][j] by omega]
  refine ⟨?_, harc_lo, harc_hi⟩
  rw [hsucc]
  exact (hhl.frame fun a _ ha => harc_lo a (by rw [hlen_j] at ha; omega)).append
    (by rw [hlen_j]; exact harc_hl)

/-- Single iteration of `writeGraphArcsInner`. -/
private theorem writeGraphArcsInner_step {g v b w u p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (hg : HoldsGraph m₀ g adj ts) (hval : GraphValid adj ts) (hu : u < adj.length)
    (hle_p : g + graphSize adj.length ts.length (edgeCount adj) ≤ p₀)
    (hfit : Fits w (p₀ + 9 * adj[u].length))
    {d : Data 16} (hI : GraphInnerInv g v b u p₀ adj ts hu m₀ d)
    (hc : (Cond.lt rLogB rEnd).Holds d) :
    ∃ z, ExecWithin w ram[
        rA ← rIdx + rIdx; rA ← rA + rOne; *rPtr ← rA; rPtr ← rPtr + rOne;
        rB ← rBits + rLogB; rB ← *rB; rB ← rB + rB; *rPtr ← rB;
        rA ← #4; rPtr ← rPtr + rA; *rPtr ← rOne; rPtr ← rPtr + rOne;
        *rPtr ← rLogK; rA ← #3; rPtr ← rPtr + rA; rLogB ← rLogB + rOne] d z 16 ∧
      GraphInnerInv g v b u p₀ adj ts hu m₀ z ∧
      fwdOffset adj (u + 1) - z.regs rLogB < fwdOffset adj (u + 1) - d.regs rLogB := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  have hfo_succ : fwdOffset adj (u + 1) = fwdOffset adj u + adj[u].length := fwdOffset_succ hu
  have hfo_le : fwdOffset adj (u + 1) ≤ m := fwdOffset_le_edgeCount adj (u + 1)
  have hdw := hI.regs; have hge := hI.lb_ge
  have hlt : d.regs rLogB < fwdOffset adj (u + 1) := by
    simpa only [Cond.holds_lt, hI.end_eq] using hc
  generalize he : d.regs rLogB = e at hge hlt ⊢
  set j := e - fwdOffset adj u; have hjlt : j < adj[u].length := by omega
  have he_eq : fwdOffset adj u + j = e := by omega
  set p := p₀ + 9 * j
  have hdptr : d.regs rPtr = p := by rw [hI.ptr_eq, he]
  have hgs : graphSize n k m = 4 + k + 2 * n + m := rfl
  have hle_p' : g + (4 + ts.length + 2 * adj.length + edgeCount adj) ≤ p₀ := by
    dsimp only [n, k, m] at hle_p hgs; omega
  have hy_eq : d.mem (tgtAddr g adj.length ts.length + e) = adj[u][j] := by
    rw [hI.mem_below _ (by unfold tgtAddr; omega), ← he_eq]; exact hg.target_at hu hjlt
  have hne_p : tgtAddr g adj.length ts.length + e ≠ p := by unfold tgtAddr; omega
  have hy_lt : adj[u][j] < adj.length :=
    hval.adj_lt adj[u] (List.getElem_mem hu) _ (List.getElem_mem hjlt)
  have hf_2u1 : Fits w (u + u + 1) := hfit.of_le (by omega)
  have hf_2y : Fits w (adj[u][j] + adj[u][j]) := hfit.of_le (by omega)
  have hf_te : Fits w (tgtAddr g adj.length ts.length + e) := hfit.of_le (by unfold tgtAddr; omega)
  have hf_p9 : Fits w (p + 1 + 4 + 1 + 3) := hfit.of_le (by omega)
  have hf_e1 : Fits w (e + 1) := hfit.of_le (by omega)
  wram_exec [hdw.rOne_eq, hdw.rLogK_eq, hI.idx_eq, hI.bits_eq, he, hdptr, hne_p, hy_eq]
  obtain ⟨hhl', hlo', hhi'⟩ := writeGraphArcsInner_holds hu hjlt
    (by simpa only [he] using hI.holds) (by simpa only [he] using hI.mem_zero)
  refine ⟨⟨by wram_simp; omega, by wram_simp; omega,
    ⟨by wram_simp [hdw.rZero_eq], by wram_simp [hdw.rOne_eq], by wram_simp [hdw.rG_eq],
      by wram_simp [hdw.rV_eq], by wram_simp [hdw.rFr_eq], by wram_simp [hdw.rN_eq],
      by wram_simp [hdw.rK_eq], by wram_simp [hdw.rM_eq], by wram_simp [hdw.rLogK_eq]⟩,
    by wram_simp [hI.idx_eq], by wram_simp [hI.bits_eq], by wram_simp [hI.end_eq],
    by wram_simp; omega, ?_, ?_, ?_⟩, by wram_simp; omega⟩
  · have hrb : (d.set rA (u + u) |>.set rA (u + u + 1) |>.write p (u + u + 1) |>.set rPtr (p + 1)
      |>.set rB (tgtAddr g n k + e) |>.set rB adj[u][j] |>.set rB (adj[u][j] + adj[u][j])
      |>.write (p + 1) (adj[u][j] + adj[u][j]) |>.set rA 4 |>.set rPtr (p + 1 + 4)
      |>.write (p + 1 + 4) 1 |>.set rPtr (p + 1 + 4 + 1) |>.write (p + 1 + 4 + 1) (k + 1)
      |>.set rA 3 |>.set rPtr (p + 1 + 4 + 1 + 3) |>.set rLogB (e + 1)).regs rLogB = e + 1 := by
      wram_simp
    rw [hrb, show e + 1 - fwdOffset adj u = j + 1 by omega]
    simpa only [Data.set_mem, Data.write_mem, show p + 1 + 4 = p + 5 by omega,
      show p + 1 + 4 + 1 = p + 6 by omega] using hhl'
  · intro a ha
    simpa only [Data.set_mem, Data.write_mem, show p + 1 + 4 = p + 5 by omega,
      show p + 1 + 4 + 1 = p + 6 by omega] using (hlo' a (by omega)).trans (hI.mem_below a ha)
  · intro a ha
    simpa only [Data.set_mem, Data.write_mem, show p + 1 + 4 = p + 5 by omega,
      show p + 1 + 4 + 1 = p + 6 by omega] using hhi' a (by wram_simp at ha; omega)

/-- Specification of `writeGraphArcsInner`: writes the `adj[u].length` graph arcs leaving `u` in
`18 * adj[u].length + 2` instructions. -/
private theorem writeGraphArcsInner_spec {g v b w u p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 16} (hg : HoldsGraph x.mem g adj ts) (hval : GraphValid adj ts) (hu : u < adj.length)
    (hw : WriteRegs g v b adj.length ts.length (edgeCount adj) x)
    (hidx : x.regs rIdx = u) (hbits : x.regs rBits = tgtAddr g adj.length ts.length)
    (hlogB : x.regs rLogB = fwdOffset adj u) (hend : x.regs rEnd = fwdOffset adj (u + 1))
    (hp₀ : x.regs rPtr = p₀) (hle_p : g + graphSize adj.length ts.length (edgeCount adj) ≤ p₀)
    (hzero : ∀ a, p₀ ≤ a → x.mem a = 0)
    (hfit : Fits w (p₀ + 9 * adj[u].length)) :
    let n := adj.length; let k := ts.length; let m := edgeCount adj
    let ℓ := (essentialFlowInstance adj ts v).limbWidth
    let rowEdges := (adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) (k + 1) 0
    ∃ y, ExecWithin w writeGraphArcsInner x y (18 * adj[u].length + 2) ∧
      WriteRegs g v b n k m y ∧
      y.regs rIdx = u ∧ y.regs rBits = tgtAddr g n k ∧
      y.regs rPtr = p₀ + 9 * adj[u].length ∧
      Block.HoldsList p₀ (rowEdges.flatMap (Edge.encode ℓ)) y.mem ∧
      (∀ a, a < p₀ → y.mem a = x.mem a) ∧
      (∀ a, p₀ + 9 * adj[u].length ≤ a → y.mem a = 0) := by
  have hfo_succ : fwdOffset adj (u + 1) = fwdOffset adj u + adj[u].length := fwdOffset_succ hu
  have hgetD : adj.getD u [] = adj[u] := by
    simp only [List.getD, List.getElem?_eq_getElem hu, Option.getD_some]
  have hI0 : GraphInnerInv g v b u p₀ adj ts hu x.mem x :=
    ⟨by omega, by omega, hw, hidx, hbits, hend, by rw [hlogB, Nat.sub_self]; omega,
      by rw [hlogB, Nat.sub_self]; exact Block.holdsList_nil p₀ _, fun _ _ => rfl,
      fun a ha => hzero a (by rw [hlogB, Nat.sub_self] at ha; omega)⟩
  obtain ⟨y, hy, hIy, hnc⟩ := ExecWithin.loop_invariant (T := 16)
    (GraphInnerInv g v b u p₀ adj ts hu x.mem) (fun d => fwdOffset adj (u + 1) - d.regs rLogB)
    (fun _ hI hc => writeGraphArcsInner_step hg hval hu hle_p hfit hI hc) hI0
  have heq_y : y.regs rLogB = fwdOffset adj (u + 1) :=
    Nat.le_antisymm hIy.lb_le (by simpa only [Cond.holds_lt, hIy.end_eq, not_lt] using hnc)
  have hdiff : y.regs rLogB - fwdOffset adj u = adj[u].length := by omega
  refine ⟨y, hy.mono (by rw [hlogB]; omega), hIy.regs, hIy.idx_eq, hIy.bits_eq,
    by rw [hIy.ptr_eq, hdiff], ?_, hIy.mem_below, fun a ha => hIy.mem_zero a (by omega)⟩
  rw [hgetD]; simpa only [hdiff, List.take_length] using hIy.holds

/-- Loop invariant for the outer loop of `writeGraphArcsCode`. -/
private structure GraphOuterInv (g v b p₀ : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (m₀ : ℕ → ℕ) (d : Data 16) : Prop where
  idx_le : d.regs rIdx ≤ adj.length
  regs : WriteRegs g v b adj.length ts.length (edgeCount adj) d
  bits_eq : d.regs rBits = tgtAddr g adj.length ts.length
  ptr_eq : d.regs rPtr = p₀ + 9 * fwdOffset adj (d.regs rIdx)
  holds : Block.HoldsList p₀
    ((((List.range (d.regs rIdx)).flatMap fun u =>
      (adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) (ts.length + 1) 0).flatMap
      (Edge.encode (essentialFlowInstance adj ts v).limbWidth))) d.mem
  mem_below : ∀ a, a < p₀ → d.mem a = m₀ a
  mem_zero : ∀ a, p₀ + 9 * fwdOffset adj (d.regs rIdx) ≤ a → d.mem a = 0

/-- Length of the encoded graph arcs from the first `q` vertices is `9 * fwdOffset adj q`. -/
private theorem graphArcs_encoded_length {adj : List (List ℕ)} {ts : List ℕ} {v q : ℕ}
    (hq : q ≤ adj.length) :
    ((((List.range q).flatMap fun u =>
      (adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) (ts.length + 1) 0).flatMap
      (Edge.encode (essentialFlowInstance adj ts v).limbWidth))).length = 9 * fwdOffset adj q := by
  have hK := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  induction q with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.length_nil, fwdOffset_zero, Nat.mul_zero]
  | succ q ih =>
    have hqlt : q < adj.length := by omega
    have hgetD : adj.getD q [] = adj[q] := by
      simp only [List.getD, List.getElem?_eq_getElem hqlt, Option.getD_some]
    have hrow : (((adj[q]).map fun y => arc (2 * q + 1) (2 * y) (ts.length + 1) 0).flatMap
        (Edge.encode (essentialFlowInstance adj ts v).limbWidth)).length = 9 * adj[q].length := by
      rw [flatMap_edgeEncode_length_nine]
      · simp only [List.length_map]
      · intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        rw [edgeEncode_nonReturn (by omega) hK]; rfl
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append] at ih ⊢
    rw [ih (by omega), hgetD, hrow, fwdOffset_succ hqlt]; omega

/-- Potential function for `writeGraphArcsCode`. -/
private def graphOuterPot (n m : ℕ) (adj : List (List ℕ)) (d : Data 16) : ℕ :=
  11 * (n - d.regs rIdx) + 18 * (m - fwdOffset adj (d.regs rIdx))

/-- Execute the 6-instruction prep block `writeGraphArcsPrep` for vertex `u`. -/
private theorem writeGraphArcsPrep_exec {g v b w u p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (hg : HoldsGraph m₀ g adj ts) (hlt : u < adj.length)
    (hle_p : g + graphSize adj.length ts.length (edgeCount adj) ≤ p₀)
    (hfit : Fits w (p₀ + 9 * edgeCount adj))
    {d : Data 16} (hI : GraphOuterInv g v b p₀ adj ts m₀ d) (hidx : d.regs rIdx = u) :
    ∃ d₁, ExecWithin w writeGraphArcsPrep d d₁ 6 ∧
      WriteRegs g v b adj.length ts.length (edgeCount adj) d₁ ∧
      d₁.regs rIdx = u ∧ d₁.regs rBits = tgtAddr g adj.length ts.length ∧
      d₁.regs rLogB = fwdOffset adj u ∧ d₁.regs rEnd = fwdOffset adj (u + 1) ∧
      d₁.regs rPtr = p₀ + 9 * fwdOffset adj u ∧ d₁.mem = d.mem := by
  have hgs : graphSize adj.length ts.length (edgeCount adj) =
      4 + ts.length + 2 * adj.length + edgeCount adj := rfl
  have hdw := hI.regs
  have hdg : HoldsGraph d.mem g adj ts := hg.frame_below hle_p hI.mem_below
  have hsub1 : tgtAddr g adj.length ts.length - adj.length - 1 =
      offAddr g adj.length ts.length := by unfold tgtAddr offAddr; omega
  have hle_n : adj.length ≤ tgtAddr g adj.length ts.length := by unfold tgtAddr; omega
  have hle_1 : 1 ≤ tgtAddr g adj.length ts.length - adj.length := by unfold tgtAddr; omega
  have ho1 : d.mem (tgtAddr g adj.length ts.length - adj.length - 1 + u) = fwdOffset adj u := by
    rw [hsub1]; exact hdg.offsets u (by omega)
  have ho2 : d.mem (tgtAddr g adj.length ts.length - adj.length - 1 + u + 1) =
      fwdOffset adj (u + 1) := by
    rw [hsub1, show offAddr g adj.length ts.length + u + 1 =
      offAddr g adj.length ts.length + (u + 1) by omega]
    exact hdg.offsets (u + 1) (by omega)
  have hf_off1 : Fits w (tgtAddr g adj.length ts.length - adj.length - 1 + u + 1) :=
    hfit.of_le (by rw [hsub1]; unfold offAddr; omega)
  unfold writeGraphArcsPrep
  wram_exec [hdw.rOne_eq, hdw.rN_eq, hidx, hI.bits_eq, ho1, ho2]
  exact ⟨⟨by wram_simp [hdw.rZero_eq], by wram_simp [hdw.rOne_eq], by wram_simp [hdw.rG_eq],
      by wram_simp [hdw.rV_eq], by wram_simp [hdw.rFr_eq], by wram_simp [hdw.rN_eq],
      by wram_simp [hdw.rK_eq], by wram_simp [hdw.rM_eq], by wram_simp [hdw.rLogK_eq]⟩,
    by wram_simp [hidx], by wram_simp [hI.bits_eq], by wram_simp, by wram_simp,
    by wram_simp [hI.ptr_eq, hidx], by wram_simp⟩

/-- Assemble `GraphOuterInv` after `writeGraphArcsInner` finishes vertex `u` and `rIdx` advances. -/
private theorem writeGraphArcsOuter_post {g v b u p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (hlt : u < adj.length) {d d₁ d₂ : Data 16}
    (hI : GraphOuterInv g v b p₀ adj ts m₀ d) (hidx : d.regs rIdx = u) (hm₁ : d₁.mem = d.mem)
    (hw₂ : WriteRegs g v b adj.length ts.length (edgeCount adj) d₂)
    (hb₂ : d₂.regs rBits = tgtAddr g adj.length ts.length)
    (hp₂ : d₂.regs rPtr = p₀ + 9 * fwdOffset adj u + 9 * adj[u].length)
    (hhl₂ : Block.HoldsList (p₀ + 9 * fwdOffset adj u)
      (((adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) (ts.length + 1) 0).flatMap
        (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) d₂.mem)
    (hbel₂ : ∀ a, a < p₀ + 9 * fwdOffset adj u → d₂.mem a = d₁.mem a)
    (hzero₂ : ∀ a, p₀ + 9 * fwdOffset adj u + 9 * adj[u].length ≤ a → d₂.mem a = 0) :
    GraphOuterInv g v b p₀ adj ts m₀ (d₂.set rIdx (u + 1)) := by
  have hfo_s := fwdOffset_succ hlt
  refine ⟨by rw [Data.set_regs_self]; omega,
    ⟨by rw [Data.set_regs_of_ne (by decide)]; exact hw₂.rZero_eq,
      by rw [Data.set_regs_of_ne (by decide)]; exact hw₂.rOne_eq,
      by rw [Data.set_regs_of_ne (by decide)]; exact hw₂.rG_eq,
      by rw [Data.set_regs_of_ne (by decide)]; exact hw₂.rV_eq,
      by rw [Data.set_regs_of_ne (by decide)]; exact hw₂.rFr_eq,
      by rw [Data.set_regs_of_ne (by decide)]; exact hw₂.rN_eq,
      by rw [Data.set_regs_of_ne (by decide)]; exact hw₂.rK_eq,
      by rw [Data.set_regs_of_ne (by decide)]; exact hw₂.rM_eq,
      by rw [Data.set_regs_of_ne (by decide)]; exact hw₂.rLogK_eq⟩,
    by rw [Data.set_regs_of_ne (by decide)]; exact hb₂,
    by rw [Data.set_regs_of_ne (by decide), Data.set_regs_self, hp₂]; omega, ?_, ?_, ?_⟩
  · have hsucc : (((List.range (u + 1)).flatMap fun q =>
        (adj.getD q []).map fun y => arc (2 * q + 1) (2 * y) (ts.length + 1) 0).flatMap
        (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) =
        (((List.range u).flatMap fun q =>
          (adj.getD q []).map fun y => arc (2 * q + 1) (2 * y) (ts.length + 1) 0).flatMap
          (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) ++
        (((adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) (ts.length + 1) 0).flatMap
          (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) := by
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    rw [show (d₂.set rIdx (u + 1)).regs rIdx = u + 1 by wram_simp, Data.set_mem, hsucc]
    exact ((hidx ▸ hI.holds).frame fun a _ ha => by
      rw [graphArcs_encoded_length (by omega)] at ha
      exact (hbel₂ a ha).trans (by rw [hm₁])).append
      (by rw [graphArcs_encoded_length (by omega)]; exact hhl₂)
  · intro a ha; rw [Data.set_mem]
    exact (hbel₂ a (by omega)).trans (by rw [hm₁]; exact hI.mem_below a ha)
  · intro a ha
    rw [show (d₂.set rIdx (u + 1)).regs rIdx = u + 1 by wram_simp] at ha
    rw [Data.set_mem]; exact hzero₂ a (by omega)

/-- Single outer-loop iteration of `writeGraphArcsCode`. -/
private theorem writeGraphArcsOuter_step {g v b w p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (hg : HoldsGraph m₀ g adj ts) (hval : GraphValid adj ts)
    (hle_p : g + graphSize adj.length ts.length (edgeCount adj) ≤ p₀)
    (hfit : Fits w (p₀ + 9 * edgeCount adj))
    {d : Data 16} (hI : GraphOuterInv g v b p₀ adj ts m₀ d) (hc : (Cond.lt rIdx rN).Holds d) :
    ∃ z t, ExecWithin w ram[⟪writeGraphArcsPrep⟫; ⟪writeGraphArcsInner⟫;
        rIdx ← rIdx + rOne] d z t ∧ GraphOuterInv g v b p₀ adj ts m₀ z ∧
      t + 2 + graphOuterPot adj.length (edgeCount adj) adj z ≤
        graphOuterPot adj.length (edgeCount adj) adj d := by
  have hlt : d.regs rIdx < adj.length := by simpa only [Cond.holds_lt, hI.regs.rN_eq] using hc
  generalize hidx : d.regs rIdx = u at hlt ⊢
  have hfo_s := fwdOffset_succ hlt; have hfo_le := fwdOffset_le_edgeCount adj (u + 1)
  have hdg : HoldsGraph d.mem g adj ts := hg.frame_below hle_p hI.mem_below
  obtain ⟨d₁, hd₁, hw₁, hu₁, hb₁, hlb₁, hend₁, hp₁, hm₁⟩ :=
    writeGraphArcsPrep_exec hg hlt hle_p hfit hI hidx
  obtain ⟨d₂, hd₂, hw₂, hu₂, hb₂, hp₂, hhl₂, hbel₂, hzero₂⟩ :=
    writeGraphArcsInner_spec (hm₁ ▸ hdg) hval hlt hw₁ hu₁ hb₁ hlb₁ hend₁ hp₁
      (by omega) (hm₁ ▸ hidx ▸ hI.mem_zero) (hfit.of_le (by omega))
  have hf_u1 : Fits w (u + 1) := hfit.of_le (by unfold graphSize at hle_p; omega)
  have hinc : ExecWithin (B := .standard) w ram[rIdx ← rIdx + rOne] d₂ (d₂.set rIdx (u + 1)) 1 := by
    refine WP.execWithin ?_; wram_exec [hu₂, hw₂.rOne_eq]; rfl
  exact ⟨d₂.set rIdx (u + 1), 6 + (18 * adj[u].length + 2) + 1,
    (hd₁.seq (hd₂.seq hinc)).mono (by omega),
    writeGraphArcsOuter_post hlt hI hidx hm₁ hw₂ hb₂ hp₂ hhl₂ hbel₂ hzero₂,
    by simp only [graphOuterPot, Data.set_regs_self, hidx]; omega⟩

/-- Specification of `writeGraphArcsCode`: writes all `m` graph arcs in `11 * n + 18 * m + 9`
instructions. -/
private theorem writeGraphArcsCode_spec {g v b w p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 16} (hg : HoldsGraph x.mem g adj ts) (hval : GraphValid adj ts)
    (hw : WriteRegs g v b adj.length ts.length (edgeCount adj) x)
    (hp₀ : x.regs rPtr = p₀) (hle_p : g + graphSize adj.length ts.length (edgeCount adj) ≤ p₀)
    (hzero : ∀ a, p₀ ≤ a → x.mem a = 0)
    (hfit : Fits w (p₀ + 9 * edgeCount adj)) :
    let n := adj.length; let k := ts.length; let m := edgeCount adj
    let ℓ := (essentialFlowInstance adj ts v).limbWidth
    let graphEdges := (List.range n).flatMap fun u =>
      (adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) (k + 1) 0
    ∃ y, ExecWithin w writeGraphArcsCode x y (11 * n + 18 * m + 9) ∧
      WriteRegs g v b n k m y ∧
      y.regs rPtr = p₀ + 9 * m ∧
      Block.HoldsList p₀ (graphEdges.flatMap (Edge.encode ℓ)) y.mem ∧
      (∀ a, a < p₀ → y.mem a = x.mem a) ∧
      (∀ a, p₀ + 9 * m ≤ a → y.mem a = 0) := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  unfold writeGraphArcsCode; refine WP.exists_execWithin ?_
  have hgs : graphSize n k m = 4 + k + 2 * n + m := rfl
  have hf_tgt : Fits w (g + 3 + k + n + n + 1) := hfit.of_le (by
    have hle' : g + graphSize n k m ≤ p₀ := hle_p; omega)
  wram_exec [hw.rZero_eq, hw.rOne_eq, hw.rG_eq, hw.rK_eq, hw.rN_eq]
  refine WP.name fun d₀ hd₀ => ?_
  have hI0 : GraphOuterInv g v b p₀ adj ts x.mem d₀ := by
    rw [hd₀]
    exact ⟨by wram_simp; exact Nat.zero_le _,
      ⟨by wram_simp [hw.rZero_eq], by wram_simp [hw.rOne_eq], by wram_simp [hw.rG_eq],
        by wram_simp [hw.rV_eq], by wram_simp [hw.rFr_eq], by wram_simp [hw.rN_eq]; rfl,
        by wram_simp [hw.rK_eq]; rfl, by wram_simp [hw.rM_eq]; rfl,
        by wram_simp [hw.rLogK_eq]; rfl⟩,
      by wram_simp; unfold tgtAddr; omega, by wram_simp [hp₀, fwdOffset_zero],
      by wram_simp; exact Block.holdsList_nil p₀ _, fun _ _ => by wram_simp,
      fun a ha => by wram_simp [fwdOffset_zero] at ha; wram_simp [hzero a (by omega)]⟩
  obtain ⟨y, hy, hIy, hnc⟩ := ExecWithin.loop_potential (GraphOuterInv g v b p₀ adj ts x.mem)
    (graphOuterPot n m adj) (fun _ hI hc => writeGraphArcsOuter_step hg hval hle_p hfit hI hc) hI0
  have heq_y : y.regs rIdx = n :=
    Nat.le_antisymm hIy.idx_le (by simpa only [Cond.holds_lt, hIy.regs.rN_eq, not_lt] using hnc)
  have hΦ0 : graphOuterPot n m adj d₀ = 11 * n + 18 * m := by
    have hr0 : d₀.regs rIdx = 0 := by rw [hd₀]; wram_simp
    simp only [graphOuterPot, hr0, fwdOffset_zero, Nat.sub_zero]
  have hyptr : y.regs rPtr = p₀ + 9 * m := by rw [hIy.ptr_eq, heq_y, fwdOffset_length]
  have hyhl := heq_y ▸ hIy.holds
  have hyzero : ∀ a, p₀ + 9 * m ≤ a → y.mem a = 0 := by
    have := heq_y ▸ hIy.mem_zero; rwa [fwdOffset_length] at this
  exact WP.of_execWithin hy ⟨by rw [hΦ0], hIy.regs, hyptr, hyhl, hIy.mem_below, hyzero⟩

/-- Loop invariant for the terminal-arc loop of `writeTermAndRetCode`. -/
private structure TermArcInv (g v b p₀ : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (m₀ : ℕ → ℕ) (d : Data 16) : Prop where
  idx_le : d.regs rIdx ≤ ts.length
  regs : WriteRegs g v b adj.length ts.length (edgeCount adj) d
  bits_eq : d.regs rBits = termAddr g
  ptr_eq : d.regs rPtr = p₀ + 9 * d.regs rIdx
  holds : Block.HoldsList p₀
    (((ts.take (d.regs rIdx)).map fun t =>
      arc (2 * t + 1) (2 * adj.length + 1) (ts.length + 1) 0).flatMap
      (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) d.mem
  mem_below : ∀ a, a < p₀ → d.mem a = m₀ a
  mem_zero : ∀ a, p₀ + 9 * d.regs rIdx ≤ a → d.mem a = 0

/-- Length of the encoded first `q` terminal arcs is `9 * q`. -/
private theorem termArcs_encoded_length {adj : List (List ℕ)} {ts : List ℕ} {v q : ℕ}
    (hq : q ≤ ts.length) :
    (((ts.take q).map fun t =>
      arc (2 * t + 1) (2 * adj.length + 1) (ts.length + 1) 0).flatMap
      (Edge.encode (essentialFlowInstance adj ts v).limbWidth)).length = 9 * q := by
  have hK := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  rw [flatMap_edgeEncode_length_nine]
  · simp only [List.length_map, List.length_take]; omega
  · intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    rw [edgeEncode_nonReturn (by omega) hK]; rfl

/-- Memory-holds step for appending the `i`-th terminal arc `(2 * ts[i] + 1, 2 * n + 1)`. -/
private theorem writeTermBody_holds {v i p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {mem : ℕ → ℕ} (hlt : i < ts.length)
    (hhl : Block.HoldsList p₀
      (((ts.take i).map fun t => arc (2 * t + 1) (2 * adj.length + 1) (ts.length + 1) 0).flatMap
        (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) mem)
    (hzero : ∀ a, p₀ + 9 * i ≤ a → mem a = 0) :
    let n := adj.length; let k := ts.length; let p := p₀ + 9 * i
    let ℓ := (essentialFlowInstance adj ts v).limbWidth
    let mem' := Function.update (Function.update (Function.update (Function.update mem p
      (ts[i] + ts[i] + 1)) (p + 1) (n + n + 1)) (p + 5) 1) (p + 6) (k + 1)
    Block.HoldsList p₀
      (((ts.take (i + 1)).map fun t => arc (2 * t + 1) (2 * n + 1) (k + 1) 0).flatMap
        (Edge.encode ℓ)) mem' ∧
    (∀ a, a < p → mem' a = mem a) ∧ (∀ a, p + 9 ≤ a → mem' a = 0) := by
  intro n k p ℓ mem'
  have hK_lt : k + 1 < 2 ^ ℓ := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  obtain ⟨harc_hl, harc_lo, harc_hi⟩ :=
    holdsList_nonReturnArc (a₀ := ts[i] + ts[i] + 1) (b₀ := n + n + 1) (u := k + 1) hzero
  have hsucc : (((ts.take (i + 1)).map fun t => arc (2 * t + 1) (2 * n + 1) (k + 1) 0).flatMap
      (Edge.encode ℓ)) =
      (((ts.take i).map fun t => arc (2 * t + 1) (2 * n + 1) (k + 1) 0).flatMap
      (Edge.encode ℓ)) ++ [ts[i] + ts[i] + 1, n + n + 1, 0, 0, 0, 1, k + 1, 0, 0] := by
    simp only [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      edgeEncode_nonReturn (by omega) hK_lt, show 2 * ts[i] + 1 = ts[i] + ts[i] + 1 by omega,
      show 2 * n + 1 = n + n + 1 by omega]
  refine ⟨?_, harc_lo, harc_hi⟩
  rw [hsucc]
  exact (hhl.frame fun a _ ha =>
    harc_lo a (by rw [termArcs_encoded_length (by omega)] at ha; omega)).append
    (by rw [termArcs_encoded_length (by omega)]; exact harc_hl)

/-- Single iteration of the terminal-arc loop in `writeTermAndRetCode`. -/
private theorem writeTermBody_step {g v b w p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (hg : HoldsGraph m₀ g adj ts) (hval : GraphValid adj ts)
    (hle_p : g + graphSize adj.length ts.length (edgeCount adj) ≤ p₀)
    (hfit : Fits w (p₀ + 9 * ts.length + 10 + 4 * adj.length + 4))
    {d : Data 16} (hI : TermArcInv g v b p₀ adj ts m₀ d) (hc : (Cond.lt rIdx rK).Holds d) :
    ∃ z, ExecWithin w ram[
        rA ← rBits + rIdx; rA ← *rA; rA ← rA + rA; rA ← rA + rOne; *rPtr ← rA;
        rPtr ← rPtr + rOne; rA ← rN + rN; rA ← rA + rOne; *rPtr ← rA;
        rA ← #4; rPtr ← rPtr + rA; *rPtr ← rOne; rPtr ← rPtr + rOne;
        *rPtr ← rLogK; rA ← #3; rPtr ← rPtr + rA; rIdx ← rIdx + rOne] d z 17 ∧
      TermArcInv g v b p₀ adj ts m₀ z ∧ ts.length - z.regs rIdx < ts.length - d.regs rIdx := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  have hgs : graphSize n k m = 4 + k + 2 * n + m := rfl
  have hdw := hI.regs
  have hlt : d.regs rIdx < k := by simpa only [Cond.holds_lt, hdw.rK_eq] using hc
  generalize hidx : d.regs rIdx = i at hlt ⊢
  set p := p₀ + 9 * i; have hdptr : d.regs rPtr = p := by rw [hI.ptr_eq, hidx]
  have ht_eq : d.mem (termAddr g + i) = ts[i] := by
    rw [hI.mem_below _ (by unfold termAddr; omega)]; exact hg.terms i hlt
  have ht_lt : ts[i] < n := hval.terminals_lt _ (List.getElem_mem hlt)
  have hf_ti : Fits w (termAddr g + i) := hfit.of_le (by unfold termAddr; omega)
  have hf_2t1 : Fits w (ts[i] + ts[i] + 1) := hfit.of_le (by omega)
  have hf_2n1 : Fits w (n + n + 1) := hfit.of_le (by omega)
  have hf_p9 : Fits w (p + 1 + 4 + 1 + 3) := hfit.of_le (by omega)
  have hf_i1 : Fits w (i + 1) := hfit.of_le (by omega)
  wram_exec [hdw.rOne_eq, hdw.rN_eq, hdw.rLogK_eq, hI.bits_eq, hidx, hdptr, ht_eq]
  obtain ⟨hhl', hlo', hhi'⟩ := writeTermBody_holds hlt (hidx ▸ hI.holds) (hidx ▸ hI.mem_zero)
  refine ⟨⟨by wram_simp; omega,
    ⟨by wram_simp [hdw.rZero_eq], by wram_simp [hdw.rOne_eq], by wram_simp [hdw.rG_eq],
      by wram_simp [hdw.rV_eq], by wram_simp [hdw.rFr_eq], by wram_simp [hdw.rN_eq],
      by wram_simp [hdw.rK_eq], by wram_simp [hdw.rM_eq], by wram_simp [hdw.rLogK_eq]⟩,
    by wram_simp [hI.bits_eq], by wram_simp; omega, ?_, ?_, ?_⟩, by wram_simp; omega⟩
  · have hri : (d.set rA (termAddr g + i) |>.set rA ts[i] |>.set rA (ts[i] + ts[i])
      |>.set rA (ts[i] + ts[i] + 1) |>.write p (ts[i] + ts[i] + 1) |>.set rPtr (p + 1)
      |>.set rA (n + n) |>.set rA (n + n + 1) |>.write (p + 1) (n + n + 1) |>.set rA 4
      |>.set rPtr (p + 1 + 4) |>.write (p + 1 + 4) 1 |>.set rPtr (p + 1 + 4 + 1)
      |>.write (p + 1 + 4 + 1) (k + 1) |>.set rA 3 |>.set rPtr (p + 1 + 4 + 1 + 3)
      |>.set rIdx (i + 1)).regs rIdx = i + 1 := by wram_simp
    rw [hri]
    simpa only [Data.set_mem, Data.write_mem, show p + 1 + 4 = p + 5 by omega,
      show p + 1 + 4 + 1 = p + 6 by omega] using hhl'
  · intro a ha
    simpa only [Data.set_mem, Data.write_mem, show p + 1 + 4 = p + 5 by omega,
      show p + 1 + 4 + 1 = p + 6 by omega] using (hlo' a (by omega)).trans (hI.mem_below a ha)
  · intro a ha
    simpa only [Data.set_mem, Data.write_mem, show p + 1 + 4 = p + 5 by omega,
      show p + 1 + 4 + 1 = p + 6 by omega] using hhi' a (by wram_simp at ha; omega)

/-- Appending the encoded return arc and zero demands to the encoded terminal arcs. -/
private theorem writeRetAndDem_holds {p₀ v : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {mem : ℕ → ℕ} (hhl₁ : Block.HoldsList p₀
      ((ts.map fun t => arc (2 * t + 1) (2 * adj.length + 1) (ts.length + 1) 0).flatMap
        (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) mem)
    (hzero₁ : ∀ a, p₀ + 9 * ts.length ≤ a → mem a = 0) :
    let n := adj.length; let k := ts.length; let I := essentialFlowInstance adj ts v
    let tailEdges := ts.map (fun t => arc (2 * t + 1) (2 * n + 1) (k + 1) 0) ++
      [arc (2 * n + 1) (2 * n) (k + 1) (-1)]
    let mem' := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update mem (p₀ + 9 * k) (n + n + 1)) (p₀ + 9 * k + 1)
        (n + n)) (p₀ + 9 * k + 5) 1) (p₀ + 9 * k + 6) (k + 1)) (p₀ + 9 * k + 7) 1)
      (p₀ + 9 * k + 8) 1) (p₀ + 9 * k + 9) 1
    Block.HoldsList p₀ (tailEdges.flatMap (Edge.encode I.limbWidth) ++
      I.demand.flatMap (encodeInt I.limbWidth)) mem' := by
  intro n k I tailEdges mem'
  have hℓ := essentialFlowInstance_limbWidth_pos adj ts v
  have hK_lt := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  obtain ⟨hret_hl, hret_lo, hret_hi⟩ :=
    holdsList_returnArc (a₀ := n + n + 1) (b₀ := n + n) (u := k + 1) hzero₁
  have hlen_t : ((ts.map fun t => arc (2 * t + 1) (2 * n + 1) (k + 1) 0).flatMap
      (Edge.encode I.limbWidth)).length = 9 * k := by
    simpa only [List.take_length] using
      termArcs_encoded_length (adj := adj) (ts := ts) (v := v) le_rfl
  have hret_enc : ([arc (2 * n + 1) (2 * n) (k + 1) (-1)]).flatMap (Edge.encode I.limbWidth) =
      [n + n + 1, n + n, 0, 0, 0, 1, k + 1, 1, 1, 1] := by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      edgeEncode_return hℓ (by omega) hK_lt, show 2 * n = n + n by omega]
  have hdem_enc : I.demand.flatMap (encodeInt I.limbWidth) = List.replicate (4 * n + 4) 0 := by
    have hrep : ∀ q, ((List.replicate q (0 : ℤ)).flatMap (encodeInt I.limbWidth)) =
        List.replicate (2 * q) 0 := by
      intro q; induction q with
      | zero => rfl
      | succ q ih =>
        simp only [List.replicate_succ, List.flatMap_cons, encodeInt_zero, ih,
          show 2 * (q + 1) = 2 * q + 2 by omega]; rfl
    simpa only [I, essentialFlowInstance, show 2 * (2 * n + 2) = 4 * n + 4 by omega] using
      hrep (2 * n + 2)
  rw [List.flatMap_append, hret_enc, hdem_enc]
  have htr := (hhl₁.frame fun a _ ha => hret_lo a (by rw [hlen_t] at ha; omega)).append
    (by rw [hlen_t]; exact hret_hl)
  refine htr.append ?_
  rw [List.length_append, hlen_t,
    show ([n + n + 1, n + n, 0, 0, 0, 1, k + 1, 1, 1, 1] : List ℕ).length = 10 from rfl,
    ← Nat.add_assoc]
  intro ⟨i, hi⟩
  -- Rewrite `Block.HoldsList` entry into `getElem` on `List.replicate`.
  change mem' (p₀ + 9 * k + 10 + i) = (List.replicate (4 * n + 4) 0)[i]
  rw [List.getElem_replicate]; exact hret_hi (p₀ + 9 * k + 10 + i) (by omega)

/-- Frame and zero-tail preservation of the 7-word return-arc write at `p₀ + 9 * k`. -/
private theorem writeRetAndDem_frame {p₀ n k : ℕ} {mem m₀ : ℕ → ℕ}
    (hbel : ∀ a, a < p₀ → mem a = m₀ a) (hzero : ∀ a, p₀ + 9 * k ≤ a → mem a = 0) :
    let mem' := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update mem (p₀ + 9 * k) (n + n + 1)) (p₀ + 9 * k + 1)
        (n + n)) (p₀ + 9 * k + 5) 1) (p₀ + 9 * k + 6) (k + 1)) (p₀ + 9 * k + 7) 1)
      (p₀ + 9 * k + 8) 1) (p₀ + 9 * k + 9) 1
    (∀ a, a < p₀ → mem' a = m₀ a) ∧ (∀ a, p₀ + 9 * k + 10 + 4 * n + 4 ≤ a → mem' a = 0) := by
  intro mem'
  obtain ⟨_, hlo, hhi⟩ := holdsList_returnArc (a₀ := n + n + 1) (b₀ := n + n) (u := k + 1) hzero
  exact ⟨fun a ha => (hlo a (by omega)).trans (hbel a ha), fun a ha => hhi a (by omega)⟩

/-- Specification of `writeTermAndRetCode`: writes the `k` terminal arcs, the return arc, and
advances `rPtr` by `4 * n + 4` in `19 * k + 26` instructions. -/
private theorem writeTermAndRetCode_spec {g v b w p₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 16} (hg : HoldsGraph x.mem g adj ts) (hval : GraphValid adj ts)
    (hw : WriteRegs g v b adj.length ts.length (edgeCount adj) x)
    (hp₀ : x.regs rPtr = p₀) (hle_p : g + graphSize adj.length ts.length (edgeCount adj) ≤ p₀)
    (hzero : ∀ a, p₀ ≤ a → x.mem a = 0)
    (hfit : Fits w (p₀ + 9 * ts.length + 10 + 4 * adj.length + 4)) :
    let n := adj.length; let k := ts.length; let m := edgeCount adj
    let I := essentialFlowInstance adj ts v
    let tailEdges := ts.map (fun t => arc (2 * t + 1) (2 * n + 1) (k + 1) 0) ++
      [arc (2 * n + 1) (2 * n) (k + 1) (-1)]
    ∃ y, ExecWithin w writeTermAndRetCode x y (19 * k + 26) ∧
      WriteRegs g v b n k m y ∧
      y.regs rPtr = p₀ + 9 * k + 10 + 4 * n + 4 ∧
      Block.HoldsList p₀ (tailEdges.flatMap (Edge.encode I.limbWidth) ++
        I.demand.flatMap (encodeInt I.limbWidth)) y.mem ∧
      (∀ a, a < p₀ → y.mem a = x.mem a) ∧
      (∀ a, p₀ + 9 * k + 10 + 4 * n + 4 ≤ a → y.mem a = 0) := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  unfold writeTermAndRetCode; refine WP.exists_execWithin ?_
  have hgs : graphSize n k m = 4 + k + 2 * n + m := rfl
  have hf_term : Fits w (g + 3) := hfit.of_le (by omega)
  wram_exec [hw.rZero_eq, hw.rG_eq]
  refine WP.name fun d₀ hd₀ => ?_
  have hI0 : TermArcInv g v b p₀ adj ts x.mem d₀ := by
    rw [hd₀]
    exact ⟨by wram_simp; exact Nat.zero_le _,
      ⟨by wram_simp [hw.rZero_eq], by wram_simp [hw.rOne_eq], by wram_simp [hw.rG_eq],
        by wram_simp [hw.rV_eq], by wram_simp [hw.rFr_eq], by wram_simp [hw.rN_eq]; rfl,
        by wram_simp [hw.rK_eq]; rfl, by wram_simp [hw.rM_eq]; rfl,
        by wram_simp [hw.rLogK_eq]; rfl⟩,
      by wram_simp; rfl, by wram_simp [hp₀], by wram_simp; exact Block.holdsList_nil p₀ _,
      fun _ _ => by wram_simp, fun a ha => by wram_simp at ha; wram_simp [hzero a (by omega)]⟩
  obtain ⟨d₁, hd₁, hI₁, hnc₁⟩ := ExecWithin.loop_invariant (T := 17)
    (TermArcInv g v b p₀ adj ts x.mem) (fun d => k - d.regs rIdx)
    (fun _ hI hc => writeTermBody_step hg hval hle_p hfit hI hc) hI0
  have heq₁ : d₁.regs rIdx = k :=
    Nat.le_antisymm hI₁.idx_le (by simpa only [Cond.holds_lt, hI₁.regs.rK_eq, not_lt] using hnc₁)
  have hw₁ := hI₁.regs; have hptr₁ : d₁.regs rPtr = p₀ + 9 * k := heq₁ ▸ hI₁.ptr_eq
  have hhl₁ := heq₁ ▸ hI₁.holds; have hzero₁ := heq₁ ▸ hI₁.mem_zero
  refine WP.of_execWithin hd₁ ?_
  have hf_2n1 : Fits w (n + n + 1) := hfit.of_le (by omega)
  have hf_4n : Fits w (n * 4) := hfit.of_le (by omega)
  have hf_end : Fits w (p₀ + 9 * k + 1 + 4 + 1 + 1 + 1 + 1 + 1 + n * 4 + 4) := hfit.of_le (by omega)
  wram_exec [hw₁.rOne_eq, hw₁.rN_eq, hw₁.rLogK_eq, hptr₁]
  obtain ⟨hfr_lo, hfr_hi⟩ := writeRetAndDem_frame (n := n) hI₁.mem_below hzero₁
  have h5 : p₀ + 9 * k + 1 + 4 = p₀ + 9 * k + 5 := by omega
  have h6 : p₀ + 9 * k + 1 + 4 + 1 = p₀ + 9 * k + 6 := by omega
  have h7 : p₀ + 9 * k + 1 + 4 + 1 + 1 = p₀ + 9 * k + 7 := by omega
  have h8 : p₀ + 9 * k + 1 + 4 + 1 + 1 + 1 = p₀ + 9 * k + 8 := by omega
  have h9 : p₀ + 9 * k + 1 + 4 + 1 + 1 + 1 + 1 = p₀ + 9 * k + 9 := by omega
  refine ⟨⟨by wram_simp [hw₁.rZero_eq], by wram_simp [hw₁.rOne_eq], by wram_simp [hw₁.rG_eq],
      by wram_simp [hw₁.rV_eq], by wram_simp [hw₁.rFr_eq], by wram_simp [hw₁.rN_eq]; rfl,
      by wram_simp [hw₁.rK_eq]; rfl, by wram_simp [hw₁.rM_eq]; rfl,
      by wram_simp [hw₁.rLogK_eq]; rfl⟩,
    by wram_simp; omega, ?_, ?_, ?_⟩
  · simpa only [Data.set_mem, Data.write_mem, h5, h6, h7, h8, h9] using
      writeRetAndDem_holds (by dsimp only [k] at hhl₁; simpa only [List.take_length] using hhl₁)
        hzero₁
  · intro a ha; simpa only [Data.set_mem, Data.write_mem, h5, h6, h7, h8, h9] using hfr_lo a ha
  · intro a ha; simpa only [Data.set_mem, Data.write_mem, h5, h6, h7, h8, h9] using hfr_hi a ha

/-! ## Complete network-writer specification -/

/-- Decomposition of `(essentialFlowInstance adj ts v).encode` into the four segments written by
`writeEssentialNetworkCode`. -/
private theorem essentialFlow_encode_segments (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    let n := adj.length; let k := ts.length; let I := essentialFlowInstance adj ts v
    [I.limbWidth, I.n, I.m] ++
      ((((List.range n).map (fun u => arc (2 * u) (2 * u + 1) (if u = v then k + 1 else 1) 0) ++
        [arc (2 * n) (2 * v) (k + 1) 0]).flatMap (Edge.encode I.limbWidth)) ++
      (((List.range n).flatMap fun u =>
        (adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) (k + 1) 0).flatMap
        (Edge.encode I.limbWidth) ++
      ((ts.map (fun t => arc (2 * t + 1) (2 * n + 1) (k + 1) 0) ++
        [arc (2 * n + 1) (2 * n) (k + 1) (-1)]).flatMap (Edge.encode I.limbWidth) ++
      I.demand.flatMap (encodeInt I.limbWidth)))) = I.encode := by
  intro n k I
  unfold Instance.encode
  have hedges : I.edges =
      ((List.range n).map (fun u => arc (2 * u) (2 * u + 1) (if u = v then k + 1 else 1) 0) ++
        [arc (2 * n) (2 * v) (k + 1) 0]) ++
      ((List.range n).flatMap fun u =>
        (adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) (k + 1) 0) ++
      (ts.map (fun t => arc (2 * t + 1) (2 * n + 1) (k + 1) 0) ++
        [arc (2 * n + 1) (2 * n) (k + 1) (-1)]) := by
    simp only [I, essentialFlowInstance, List.append_assoc]; rfl
  rw [hedges]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.append_assoc]

/-- Assemble `outputList d₅.mem b = (essentialFlowInstance adj ts v).encode` from the four
contiguous segments written by `writeEssentialNetworkCode`. -/
private theorem writeEssentialNetwork_output {b v : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₂ m₃ m₄ m₅ : ℕ → ℕ}
    (hlen₂ : m₂ b = (essentialFlowInstance adj ts v).encode.length)
    (hhdr₂ : Block.HoldsList (b + 1) [(essentialFlowInstance adj ts v).limbWidth,
      (essentialFlowInstance adj ts v).n, (essentialFlowInstance adj ts v).m] m₂)
    (hss₃ : Block.HoldsList (b + 4) (((List.range adj.length).map (fun u =>
        arc (2 * u) (2 * u + 1) (if u = v then ts.length + 1 else 1) 0) ++
        [arc (2 * adj.length) (2 * v) (ts.length + 1) 0]).flatMap
        (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) m₃)
    (hgr₄ : Block.HoldsList (b + 4 + 9 * adj.length + 9) (((List.range adj.length).flatMap fun u =>
        (adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) (ts.length + 1) 0).flatMap
        (Edge.encode (essentialFlowInstance adj ts v).limbWidth)) m₄)
    (htr₅ : Block.HoldsList (b + 4 + 9 * adj.length + 9 + 9 * edgeCount adj)
      ((ts.map (fun t => arc (2 * t + 1) (2 * adj.length + 1) (ts.length + 1) 0) ++
        [arc (2 * adj.length + 1) (2 * adj.length) (ts.length + 1) (-1)]).flatMap
        (Edge.encode (essentialFlowInstance adj ts v).limbWidth) ++
        (essentialFlowInstance adj ts v).demand.flatMap
        (encodeInt (essentialFlowInstance adj ts v).limbWidth)) m₅)
    (hbel₃ : ∀ a, a < b + 4 → m₃ a = m₂ a)
    (hbel₄ : ∀ a, a < b + 4 + 9 * adj.length + 9 → m₄ a = m₃ a)
    (hbel₅ : ∀ a, a < b + 4 + 9 * adj.length + 9 + 9 * edgeCount adj → m₅ a = m₄ a) :
    outputList m₅ b = (essentialFlowInstance adj ts v).encode := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set I := essentialFlowInstance adj ts v
  rw [outputList_eq_iff]
  refine ⟨(hbel₅ b (by omega)).trans
      ((hbel₄ b (by omega)).trans ((hbel₃ b (by omega)).trans hlen₂)), ?_⟩
  have hK := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  have hhdr₅ : Block.HoldsList (b + 1) [I.limbWidth, I.n, I.m] m₅ :=
    hhdr₂.frame fun a _ ha =>
      (hbel₅ a (by simp only [List.length_cons, List.length_nil] at ha; omega)).trans
        ((hbel₄ a (by simp only [List.length_cons, List.length_nil] at ha; omega)).trans
          (hbel₃ a (by simp only [List.length_cons, List.length_nil] at ha; omega)))
  have hss_len : (((List.range n).map (fun u =>
      arc (2 * u) (2 * u + 1) (if u = v then k + 1 else 1) 0) ++
      [arc (2 * n) (2 * v) (k + 1) 0]).flatMap (Edge.encode I.limbWidth)).length = 9 * n + 9 := by
    rw [List.flatMap_append, List.length_append, splitArcs_encoded_length, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, edgeEncode_nonReturn (by omega) hK]; rfl
  have hgr_len : (((List.range n).flatMap fun u =>
      (adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) (k + 1) 0).flatMap
      (Edge.encode I.limbWidth)).length = 9 * m := by
    simpa only [fwdOffset_length] using
      graphArcs_encoded_length (adj := adj) (ts := ts) (v := v) le_rfl
  have hss₅ := hss₃.frame fun a _ ha =>
    (hbel₅ a (by rw [hss_len] at ha; omega)).trans (hbel₄ a (by rw [hss_len] at ha; omega))
  have hgr₅ := hgr₄.frame fun a _ ha => hbel₅ a (by rw [hgr_len] at ha; omega)
  have h45 := hgr₅.append (by rw [hgr_len]; exact htr₅)
  have h345 := hss₅.append (by
    rw [hss_len, show b + 4 + (9 * n + 9) = b + 4 + 9 * n + 9 by omega]; exact h45)
  have hall := hhdr₅.append (by
    rw [show ([I.limbWidth, I.n, I.m] : List ℕ).length = 3 from rfl,
      show b + 1 + 3 = b + 4 by omega]
    exact h345)
  rwa [essentialFlow_encode_segments adj ts v] at hall

/-- Postcondition of `writeEssentialNetworkCode`: records the encoded flow instance written at
`b = fr + 2 * adj.length + 2`, the output registers, and the memory frame bounds. -/
structure WriteEssentialNetworkPost (g v fr : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (x₀ y : Data 16) : Prop where
  /-- Register `rG` still holds the graph base address `g`. -/
  regs_rG_eq : y.regs rG = g
  /-- Register `rV` still holds the query vertex `v`. -/
  regs_rV_eq : y.regs rV = v
  /-- Register `rFr` holds the instance start address `fr + 2 * adj.length + 2`. -/
  regs_rFr_eq : y.regs rFr = fr + 2 * adj.length + 2
  /-- Register `rPtr` points immediately after the length-prefixed encoded instance. -/
  regs_rPtr_eq : y.regs rPtr =
    fr + 2 * adj.length + 2 + 1 + (essentialFlowInstance adj ts v).encode.length
  /-- The length-prefixed list at `fr + 2 * adj.length + 2` equals the encoded flow instance. -/
  output_eq : outputList y.mem (fr + 2 * adj.length + 2) = (essentialFlowInstance adj ts v).encode
  /-- Every memory cell strictly below `fr` is unchanged. -/
  frame_below : ∀ a, a < fr → y.mem a = x₀.mem a
  /-- Every memory cell at or above the end of the encoded instance is `0`. -/
  zero_above : ∀ a,
    fr + 2 * adj.length + 2 + 1 + (essentialFlowInstance adj ts v).encode.length ≤ a → y.mem a = 0

/-- Full specification of `writeEssentialNetworkCode`: from a held graph `HoldsGraph x₀.mem g adj
ts` with `GraphValid adj ts`, `v < adj.length`, and zero-initialized frontier `fr`, writes
`len :: (essentialFlowInstance adj ts v).encode` at `b = fr + 2 * n + 2` in
`92 * n + 39 * m + 45 * k + 248` instructions, preserving all memory below `fr` and leaving all
memory at or above `b + 1 + len` equal to `0`. -/
theorem writeEssentialNetworkCode_spec {g v fr w : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x₀ : Data 16} (hg : HoldsGraph x₀.mem g adj ts) (hval : GraphValid adj ts)
    (hv : v < adj.length) (hgr : x₀.regs rG = g) (hvr : x₀.regs rV = v) (hfrr : x₀.regs rFr = fr)
    (hle : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hzero : ∀ a, fr ≤ a → x₀.mem a = 0)
    (hfit_addr : Fits w (fr + 15 * adj.length + 9 * edgeCount adj + 9 * ts.length + 29))
    (hfit_bits : Fits w (essentialFlowInstance adj ts v).bitLength) :
    let n := adj.length; let k := ts.length; let m := edgeCount adj
    ∃ y, ExecWithin w writeEssentialNetworkCode x₀ y (92 * n + 39 * m + 45 * k + 248) ∧
      WriteEssentialNetworkPost g v fr adj ts x₀ y := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set b := fr + 2 * n + 2; set I := essentialFlowInstance adj ts v
  have hlen := essentialFlowInstance_encode_length adj ts v
  obtain ⟨d₁, hd₁, ⟨hb₁, hbits₁, hbel₁, habv₁⟩⟩ :=
    computeLimbWidthCode_spec hg hval hv hgr hvr hfrr hle hzero (hfit_addr.of_le (by omega))
      hfit_bits
  obtain ⟨d₂, hd₂, hw₂, hp₂, hlen₂, hhdr₂, hbel₂, habv₂⟩ :=
    writeNetHeaderCode_spec hb₁ hbits₁ habv₁ hfit_addr
  obtain ⟨d₃, hd₃, hw₃, hp₃, hss₃, hbel₃, habv₃⟩ :=
    writeSplitAndSrcCode_spec hw₂ hp₂ habv₂ (hfit_addr.of_le (by omega))
      (hfit_addr.of_le (by omega))
  have hg₃ : HoldsGraph d₃.mem g adj ts :=
    hg.frame_below hle fun a ha =>
      (hbel₃ a (by omega)).trans ((hbel₂ a (by omega)).trans (hbel₁ a ha))
  obtain ⟨d₄, hd₄, hw₄, hp₄, hgr₄, hbel₄, habv₄⟩ :=
    writeGraphArcsCode_spec hg₃ hval hw₃ hp₃
      (by dsimp only [n, k, m] at hle ⊢; omega) habv₃ (hfit_addr.of_le (by omega))
  have hg₄ : HoldsGraph d₄.mem g adj ts :=
    hg₃.frame_below (by dsimp only [n, k, m] at hle ⊢; omega) fun a ha => hbel₄ a (by omega)
  obtain ⟨d₅, hd₅, hw₅, hp₅, htr₅, hbel₅, habv₅⟩ :=
    writeTermAndRetCode_spec hg₄ hval hw₄ hp₄
      (by dsimp only [n, k, m] at hle ⊢; omega) habv₄ (hfit_addr.of_le (by omega))
  exact ⟨d₅, (hd₁.seq (hd₂.seq (hd₃.seq (hd₄.seq hd₅)))).mono (by omega),
    ⟨hw₅.rG_eq, hw₅.rV_eq, hw₅.rFr_eq, by rw [hp₅, hlen]; omega,
      writeEssentialNetwork_output hlen₂ hhdr₂ hss₃ hgr₄ htr₅ hbel₃ hbel₄ hbel₅,
      fun a ha => (hbel₅ a (by omega)).trans ((hbel₄ a (by omega)).trans
        ((hbel₃ a (by omega)).trans ((hbel₂ a (by omega)).trans (hbel₁ a ha)))),
      fun a ha => habv₅ a (by rw [hlen] at ha; omega)⟩⟩

end Papers.arxiv_2608_30945.RAM

end
