/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Essential.NetworkMath
import CslibFrontier.Algorithms.WordRAM.NatLog
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Papers.arxiv_2608_30945.RAM.Bridge.Essential

/-!
# Computing `bitLength` and `limbWidth` of `essentialFlowInstance` in `O(n + m + k)`

This file implements `computeLimbWidthCode` on `Fin 16` (`NetReg`), which from a held graph
`HoldsGraph mem g adj ts`, vertex `v < n`, and frontier `fr` computes:
1. A lookup table `logTable[u] = Nat.log 2 u` for `0 ≤ u < 2 * n + 2` at `[fr, fr + 2 * n + 2)`.
2. The exact bit length `(essentialFlowInstance adj ts v).bitLength` in `O(n + m + k)` time using
   flat single loops over `2 * n`, `n`, `m`, and `k` plus four calls to `NatLog.shiftLoop_exec`.
3. The limb width `(essentialFlowInstance adj ts v).limbWidth` in register `rBits`.

Memory below `fr` and at or above `fr + 2 * n + 2` is untouched.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM MinCostFlow

/- Register allocation (`Fin 16`) shared by `NetworkBits.lean` and `Network.lean`. -/
namespace NetReg

/-- Constant `0`. -/
abbrev rZero : Fin 16 := ⟨0, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 16 := ⟨1, by decide⟩
/-- Graph base address `g` (preserved). -/
abbrev rG : Fin 16 := ⟨2, by decide⟩
/-- Query vertex `v` (preserved). -/
abbrev rV : Fin 16 := ⟨3, by decide⟩
/-- Frontier address `fr` (updated to `b = fr + 2 * n + 2` by `writeEssentialNetworkCode`). -/
abbrev rFr : Fin 16 := ⟨4, by decide⟩
/-- Vertex count `n`. -/
abbrev rN : Fin 16 := ⟨5, by decide⟩
/-- Terminal count `k`. -/
abbrev rK : Fin 16 := ⟨6, by decide⟩
/-- Edge count `m`. -/
abbrev rM : Fin 16 := ⟨7, by decide⟩
/-- Base address of `logTable` (`fr`). -/
abbrev rLogB : Fin 16 := ⟨8, by decide⟩
/-- `Nat.log 2 (k + 1)`. -/
abbrev rLogK : Fin 16 := ⟨9, by decide⟩
/-- Accumulator for `bitLength`, then `limbWidth`. -/
abbrev rBits : Fin 16 := ⟨10, by decide⟩
/-- Pointer / cursor. -/
abbrev rPtr : Fin 16 := ⟨11, by decide⟩
/-- Loop index. -/
abbrev rIdx : Fin 16 := ⟨12, by decide⟩
/-- Loop upper bound. -/
abbrev rEnd : Fin 16 := ⟨13, by decide⟩
/-- Scratch register 1. -/
abbrev rA : Fin 16 := ⟨14, by decide⟩
/-- Scratch register 2. -/
abbrev rB : Fin 16 := ⟨15, by decide⟩

end NetReg

open NetReg

/-! ## Algebraic identities for flat-loop bit-length summation -/

/-- `splitLogSum n` equals the sum of `Nat.log 2 u` over `u = 0, …, 2 * n - 1`. -/
theorem splitLogSum_eq_range_two_mul (n : ℕ) :
    splitLogSum n = ((List.range (2 * n)).map (Nat.log 2)).sum := by
  induction n with
  | zero => simp only [splitLogSum, Nat.mul_zero, List.range_zero, List.map_nil, List.sum_nil]
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    unfold splitLogSum at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, h2, List.range_succ, List.range_succ, List.map_append, List.map_append, List.sum_append,
      List.sum_append, List.map_singleton, List.map_singleton, List.sum_singleton,
      List.sum_singleton]
    omega

/-- `graphEdgeLogSum adj` splits into a vertex-degree sum plus a flat-targets sum. -/
theorem graphEdgeLogSum_eq_split (adj : List (List ℕ)) :
    graphEdgeLogSum adj =
      ((List.range adj.length).map fun x => (adj.getD x []).length * Nat.log 2 (2 * x + 1)).sum +
      (adj.flatten.map fun y => Nat.log 2 (2 * y)).sum := by
  have hrow : ∀ x, ((adj.getD x []).map fun y => Nat.log 2 (2 * x + 1) + Nat.log 2 (2 * y)).sum =
      (adj.getD x []).length * Nat.log 2 (2 * x + 1) +
        ((adj.getD x []).map fun y => Nat.log 2 (2 * y)).sum := by
    intro x; induction (adj.getD x []) with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hsum_flat : ∀ (l : List ℕ) (f : ℕ → List ℕ),
      (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
    intro l f; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
  have hadd : ∀ (l : List ℕ) (f g : ℕ → ℕ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hflat_list : ∀ (ls : List (List ℕ)) (f : ℕ → ℕ),
      (ls.map fun row => (row.map f).sum).sum = (ls.flatten.map f).sum := by
    intro ls f; induction ls with
    | nil => rfl
    | cons row rest ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append,
        ih]
  have hflat_eq : ((List.range adj.length).map fun x =>
      ((adj.getD x []).map fun y => Nat.log 2 (2 * y)).sum).sum =
      (adj.flatten.map fun y => Nat.log 2 (2 * y)).sum := by
    have hmap : ((List.range adj.length).map fun x =>
        ((adj.getD x []).map fun y => Nat.log 2 (2 * y)).sum) =
        adj.map fun row => (row.map fun y => Nat.log 2 (2 * y)).sum := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun i hi _ => ?_
      have hi' : i < adj.length := by simpa only [List.length_map, List.length_range] using hi
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    rw [hmap, hflat_list]
  rw [graphEdgeLogSum, hsum_flat,
    show ((List.range adj.length).map fun x =>
      ((adj.getD x []).map fun y => Nat.log 2 (2 * x + 1) + Nat.log 2 (2 * y)).sum) =
      (List.range adj.length).map fun x =>
        (adj.getD x []).length * Nat.log 2 (2 * x + 1) +
          ((adj.getD x []).map fun y => Nat.log 2 (2 * y)).sum from
      List.map_congr_left fun x _ => hrow x,
    hadd, hflat_eq]

/-! ## Subprograms for `computeLimbWidthCode` -/

/-- Phase 1: load `n, k, m` from `g`, initialize constants, and fill `logTable[0 .. 2 * n + 1]` at
`fr`. -/
@[expose] def buildLogTableCode : Code .standard 16 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rN ← *rG;
    rA ← rG + rOne;
    rK ← *rA;
    rA ← rA + rOne;
    rM ← *rA;
    rLogB ← rFr;
    rIdx ← #2;
    rEnd ← rN + rN;
    rEnd ← rEnd + rIdx;
    while rIdx < rEnd do [
      rA ← rIdx >>> rOne;
      rA ← rLogB + rA;
      rA ← *rA;
      rA ← rA + rOne;
      rB ← rLogB + rIdx;
      *rB ← rA;
      rIdx ← rIdx + rOne
    ]
  ]

/-- Phase 2a: compute `rLogK = Nat.log 2 (k + 1)`, `rBits = Nat.log 2 (2n + 2) + 2`, and
`rB = Nat.log 2 M`. -/
@[expose] def initScalarLogsCode : Code .standard 16 :=
  ram[
    rA ← rK + rOne;
    rLogK ← rZero;
    while rOne < rA do [
      rA ← rA >>> rOne;
      rLogK ← rLogK + rOne
    ];
    rA ← rEnd;
    rBits ← rZero;
    while rOne < rA do [
      rA ← rA >>> rOne;
      rBits ← rBits + rOne
    ];
    rA ← #2;
    rBits ← rBits + rA;
    rA ← rN + rM;
    rA ← rA + rK;
    rB ← #2;
    rA ← rA + rB;
    rB ← rZero;
    while rOne < rA do [
      rA ← rA >>> rOne;
      rB ← rB + rOne
    ]
  ]

/-- Phase 2b-i: add `log₂ M + 2`, demands, fixed split-arc bits, and `2 * log[2n] + log[2n+1]`. -/
@[expose] def initScalarSum1Code : Code .standard 16 :=
  ram[
    rBits ← rBits + rB;
    rA ← #2;
    rBits ← rBits + rA;
    rA ← #4;
    rB ← rN * rA;
    rBits ← rBits + rB;
    rBits ← rBits + rA;
    rA ← #10;
    rB ← rN * rA;
    rBits ← rBits + rB;
    rBits ← rBits + rLogK;
    rA ← rN + rN;
    rPtr ← rLogB + rA;
    rA ← *rPtr;
    rBits ← rBits + rA;
    rBits ← rBits + rA;
    rPtr ← rPtr + rOne;
    rA ← *rPtr;
    rBits ← rBits + rA
  ]

/-- Phase 2b-ii: add `log[2v]`, `2 * log₂ K + 20`, and fixed graph/terminal-arc bits. -/
@[expose] def initScalarSum2Code : Code .standard 16 :=
  ram[
    rB ← rV + rV;
    rB ← rLogB + rB;
    rB ← *rB;
    rBits ← rBits + rB;
    rBits ← rBits + rLogK;
    rBits ← rBits + rLogK;
    rB ← #20;
    rBits ← rBits + rB;
    rB ← #10;
    rB ← rLogK + rB;
    rPtr ← rB * rM;
    rBits ← rBits + rPtr;
    rA ← rA + rB;
    rA ← rA * rK;
    rBits ← rBits + rA
  ]

/-- Phase 2: compute `rLogK` and initialize `rBits` with all `O(1)` terms of `bitLength`. -/
@[expose] def initScalarBitsCode : Code .standard 16 :=
  ram[
    ⟪initScalarLogsCode⟫;
    ⟪initScalarSum1Code⟫;
    ⟪initScalarSum2Code⟫
  ]

/-- Phase 3: add `splitLogSum n` (sum of `logTable[0 .. 2n - 1]`) to `rBits`. -/
@[expose] def addSplitLogCode : Code .standard 16 :=
  ram[
    rIdx ← rZero;
    rEnd ← rN + rN;
    while rIdx < rEnd do [
      rA ← rLogB + rIdx;
      rA ← *rA;
      rBits ← rBits + rA;
      rIdx ← rIdx + rOne
    ]
  ]

/-- Phase 4: add `∑_{x < n} deg(x) * log[2x + 1]` and `∑_{e < m} log[2 * targets[e]]` to
`rBits`. -/
@[expose] def addGraphLogCode : Code .standard 16 :=
  ram[
    rA ← #3;
    rPtr ← rG + rA;
    rPtr ← rPtr + rK;
    rPtr ← rPtr + rN;
    rIdx ← rZero;
    while rIdx < rN do [
      rA ← rPtr + rIdx;
      rB ← *rA;
      rA ← rA + rOne;
      rA ← *rA;
      rA ← rA - rB;
      rB ← rIdx + rIdx;
      rB ← rB + rOne;
      rB ← rLogB + rB;
      rB ← *rB;
      rA ← rA * rB;
      rBits ← rBits + rA;
      rIdx ← rIdx + rOne
    ];
    rPtr ← rPtr + rN;
    rPtr ← rPtr + rOne;
    rIdx ← rZero;
    while rIdx < rM do [
      rA ← rPtr + rIdx;
      rA ← *rA;
      rA ← rA + rA;
      rA ← rLogB + rA;
      rA ← *rA;
      rBits ← rBits + rA;
      rIdx ← rIdx + rOne
    ]
  ]

/-- Phase 5: add `termLogSum ts` to `rBits`, then convert `rBits` from `bitLength` to
`limbWidth = Nat.log 2 bitLength + 1`. -/
@[expose] def finishLimbWidthCode : Code .standard 16 :=
  ram[
    rA ← #3;
    rPtr ← rG + rA;
    rIdx ← rZero;
    while rIdx < rK do [
      rA ← rPtr + rIdx;
      rA ← *rA;
      rA ← rA + rA;
      rA ← rA + rOne;
      rA ← rLogB + rA;
      rA ← *rA;
      rBits ← rBits + rA;
      rIdx ← rIdx + rOne
    ];
    rA ← rBits;
    rBits ← rZero;
    while rOne < rA do [
      rA ← rA >>> rOne;
      rBits ← rBits + rOne
    ];
    rBits ← rBits + rOne
  ]

/-- Complete routine computing `limbWidth` of `essentialFlowInstance adj ts v` into `rBits` in
`O(n + m + k)` instructions. -/
@[expose] def computeLimbWidthCode : Code .standard 16 :=
  ram[
    ⟪buildLogTableCode⟫;
    ⟪initScalarBitsCode⟫;
    ⟪addSplitLogCode⟫;
    ⟪addGraphLogCode⟫;
    ⟪finishLimbWidthCode⟫
  ]

/-- `computeLimbWidthCode` is `rand`-free. -/
theorem isRandFree_computeLimbWidthCode : computeLimbWidthCode.IsRandFree := by
  decide +kernel

/-! ## Specifications of the phases -/

/-- Shared base-register state after `buildLogTableCode`. -/
structure NetBaseRegs (g v fr n k m : ℕ) (d : Data 16) : Prop where
  rZero_eq : d.regs rZero = 0
  rOne_eq : d.regs rOne = 1
  rG_eq : d.regs rG = g
  rV_eq : d.regs rV = v
  rFr_eq : d.regs rFr = fr
  rN_eq : d.regs rN = n
  rK_eq : d.regs rK = k
  rM_eq : d.regs rM = m
  rLogB_eq : d.regs rLogB = fr

/-- `logTable` at `[fr, fr + 2 * n + 2)` holds `Nat.log 2 u` for every `u < 2 * n + 2`. -/
def HoldsLogTable (mem : ℕ → ℕ) (fr n : ℕ) : Prop :=
  ∀ u, u < 2 * n + 2 → mem (fr + u) = Nat.log 2 u

/-- Loop invariant for `buildLogTableCode`. -/
private structure LogTableInv (g v fr n k m : ℕ) (m₀ : ℕ → ℕ) (d : Data 16) : Prop where
  ge2 : 2 ≤ d.regs rIdx
  idx_le : d.regs rIdx ≤ 2 * n + 2
  base : NetBaseRegs g v fr n k m d
  end_eq : d.regs rEnd = 2 * n + 2
  tab : ∀ u, u < d.regs rIdx → d.mem (fr + u) = Nat.log 2 u
  mem_below : ∀ a, a < fr → d.mem a = m₀ a
  mem_above : ∀ a, fr + 2 * n + 2 ≤ a → d.mem a = 0

/-- Single iteration of the log-table loop in `buildLogTableCode`. -/
private theorem buildLogTableBody_step {g v fr w n k m : ℕ} {m₀ : ℕ → ℕ}
    (hfit : Fits w (fr + 2 * n + 2)) {d : Data 16} (hI : LogTableInv g v fr n k m m₀ d)
    (hc : (Cond.lt rIdx rEnd).Holds d) :
    ∃ z, ExecWithin w ram[
        rA ← rIdx >>> rOne; rA ← rLogB + rA; rA ← *rA; rA ← rA + rOne;
        rB ← rLogB + rIdx; *rB ← rA; rIdx ← rIdx + rOne] d z 7 ∧
      LogTableInv g v fr n k m m₀ z ∧ 2 * n + 2 - z.regs rIdx < 2 * n + 2 - d.regs rIdx := by
  have hb := hI.base; have hge2 := hI.ge2
  have hlt : d.regs rIdx < 2 * n + 2 := by simpa only [Cond.holds_lt, hI.end_eq] using hc
  generalize hidx : d.regs rIdx = idx at hge2 hlt ⊢
  have hshr : idx >>> 1 = idx / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hdiv_lt : idx / 2 < idx := Nat.div_lt_self (by omega) (by decide)
  have hmem_div : d.mem (fr + idx / 2) = Nat.log 2 (idx / 2) :=
    hI.tab (idx / 2) (hidx.symm ▸ hdiv_lt)
  have hlog_eq : Nat.log 2 (idx / 2) + 1 = Nat.log 2 idx :=
    (Nat.log_of_one_lt_of_le (by decide) (by omega)).symm
  have hlog_le : Nat.log 2 idx ≤ idx := Nat.log_le_self 2 idx
  have hf_log : Fits w (Nat.log 2 (idx / 2) + 1) := hfit.of_le (by omega)
  have hf_div : Fits w (fr + idx / 2) := hfit.of_le (by omega)
  have hf_cur : Fits w (fr + idx) := hfit.of_le (by omega)
  have hf_next : Fits w (idx + 1) := hfit.of_le (by omega)
  wram_exec [hb.rZero_eq, hb.rOne_eq, hb.rG_eq, hb.rV_eq, hb.rFr_eq, hb.rN_eq, hb.rK_eq,
    hb.rM_eq, hb.rLogB_eq, hI.end_eq, hidx, hshr, hmem_div]
  refine ⟨⟨by wram_simp; omega, by wram_simp; omega,
    ⟨by wram_simp [hb.rZero_eq], by wram_simp [hb.rOne_eq], by wram_simp [hb.rG_eq],
      by wram_simp [hb.rV_eq], by wram_simp [hb.rFr_eq], by wram_simp [hb.rN_eq],
      by wram_simp [hb.rK_eq], by wram_simp [hb.rM_eq], by wram_simp [hb.rLogB_eq]⟩,
    by wram_simp [hI.end_eq], ?_, ?_, ?_⟩, by wram_simp; omega⟩
  · intro u hu
    have hu' : u < idx + 1 := by wram_simp at hu; omega
    by_cases hui : u = idx
    · subst hui; wram_simp [hlog_eq]
    · have hne : fr + u ≠ fr + idx := by omega
      wram_simp [hne]; exact hI.tab u (by omega)
  · intro a ha
    have hne : a ≠ fr + idx := by omega
    wram_simp [hne]; exact hI.mem_below a ha
  · intro a ha
    have hne : a ≠ fr + idx := by omega
    wram_simp [hne]; exact hI.mem_above a ha

/-- Specification of `buildLogTableCode`: `18 * n + 13` instructions. -/
private theorem buildLogTableCode_spec {g v fr w : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x₀ : Data 16} (hg : HoldsGraph x₀.mem g adj ts)
    (hgr : x₀.regs rG = g) (hvr : x₀.regs rV = v) (hfrr : x₀.regs rFr = fr)
    (hle : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hzero : ∀ a, fr ≤ a → x₀.mem a = 0)
    (hfit : Fits w (fr + 2 * adj.length + 2)) :
    ∃ y, ExecWithin w buildLogTableCode x₀ y (18 * adj.length + 13) ∧
      NetBaseRegs g v fr adj.length ts.length (edgeCount adj) y ∧
      y.regs rEnd = 2 * adj.length + 2 ∧
      HoldsLogTable y.mem fr adj.length ∧
      (∀ a, a < fr → y.mem a = x₀.mem a) ∧
      (∀ a, fr + 2 * adj.length + 2 ≤ a → y.mem a = 0) := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  have hf_g2 : Fits w (g + 1 + 1) := hfit.of_le (by unfold graphSize at hle; omega)
  have hf_n : Fits w n := hfit.of_le (by omega)
  have hf_k : Fits w k := hfit.of_le (by unfold graphSize at hle; omega)
  have hf_m : Fits w m := hfit.of_le (by unfold graphSize at hle; omega)
  have hf_2n2 : Fits w (2 * n + 2) := hfit.of_le (by omega)
  have hm_addr : x₀.mem (g + 1 + 1) = m := hg.header_m
  unfold buildLogTableCode; refine WP.exists_execWithin ?_
  wram_exec [hgr, hvr, hfrr, hg.header_n, hg.header_k, hm_addr]
  refine WP.name fun d₀ hd₀ => ?_
  have hI0 : LogTableInv g v fr n k m x₀.mem d₀ := by
    rw [hd₀]
    refine ⟨by wram_simp, by wram_simp,
      ⟨by wram_simp, by wram_simp, by wram_simp [hgr], by wram_simp [hvr], by wram_simp [hfrr],
        by wram_simp; rfl, by wram_simp; rfl, by wram_simp, by wram_simp⟩,
      by wram_simp; omega, ?_, fun _ _ => by wram_simp,
      fun a ha => by wram_simp [hzero a (by omega)]⟩
    intro u hu; have hu2 : u < 2 := by wram_simp at hu; exact hu
    wram_simp [hzero (fr + u) (by omega), Nat.log_of_lt hu2]
  obtain ⟨y, hy, hIy, hnc⟩ := ExecWithin.loop_invariant (T := 7) (LogTableInv g v fr n k m x₀.mem)
    (fun d => 2 * n + 2 - d.regs rIdx) (fun _ hI hc => buildLogTableBody_step hfit hI hc) hI0
  have heq_y : y.regs rIdx = 2 * n + 2 :=
    Nat.le_antisymm hIy.idx_le (by simpa only [Cond.holds_lt, hIy.end_eq, not_lt] using hnc)
  have hr0 : d₀.regs rIdx = 2 := by rw [hd₀]; wram_simp
  exact WP.of_execWithin hy ⟨by rw [hr0]; omega, hIy.base, hIy.end_eq,
    fun u hu => hIy.tab u (by omega), hIy.mem_below, hIy.mem_above⟩

/-- Target scalar value computed by `initScalarBitsCode`. -/
private def scalarBitsVal (n k m v : ℕ) : ℕ :=
  let K := k + 1
  let M := n + 1 + m + k + 1
  (Nat.log 2 (2 * n + 2) + 2) + (Nat.log 2 M + 2) + (4 * n + 4) +
    (10 * n + Nat.log 2 K) +
    (Nat.log 2 (2 * n) + Nat.log 2 (2 * v) + Nat.log 2 K + 10) +
    ((Nat.log 2 K + 10) * m) +
    ((Nat.log 2 (2 * n + 1) + Nat.log 2 K + 10) * k) +
    (Nat.log 2 (2 * n + 1) + Nat.log 2 (2 * n) + Nat.log 2 K + 10)

private theorem scalarBitsVal_le_bitLength (adj : List (List ℕ)) (ts : List ℕ) {v : ℕ}
    (hv : v < adj.length) :
    scalarBitsVal adj.length ts.length (edgeCount adj) v ≤
      (essentialFlowInstance adj ts v).bitLength := by
  rw [essentialFlowInstance_bitLength_eq adj ts hv]
  dsimp only [scalarBitsVal]
  omega

/-- Helper: `M = n + 1 + m + k + 1` fits in `w` bits when `I.bitLength` does. -/
private theorem fits_M_of_fits_bitLength {w v : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    (hfit_bits : Fits w (essentialFlowInstance adj ts v).bitLength) :
    Fits w (adj.length + 1 + edgeCount adj + ts.length + 1) := by
  have hm : (essentialFlowInstance adj ts v).edges.length =
      adj.length + 1 + edgeCount adj + ts.length + 1 := essentialFlowInstance_m adj ts v
  have hsum : ∀ l : List Edge, 10 * l.length ≤ (l.map Edge.bits).sum := by
    intro l; induction l with
    | nil => simp only [List.length_nil, Nat.mul_zero, List.map_nil, List.sum_nil, le_refl]
    | cons e es ih =>
      have := edgeBits_ge_ten e; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have := hsum (essentialFlowInstance adj ts v).edges
  exact hfit_bits.of_le (by unfold Instance.bitLength; omega)

/-- First two log-loops of `initScalarLogsCode`: compute `rLogK = log₂ K` and
`rBits = log₂ (2n + 2)`. -/
private theorem initScalarLogs_part1 {g v fr w : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 16} (hb : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) x)
    (hend : x.regs rEnd = 2 * adj.length + 2)
    (hf_K : Fits w (ts.length + 1)) (hf_2n2 : Fits w (2 * adj.length + 2)) :
    ∃ d₄, ExecWithin w ram[
        rA ← rK + rOne; rLogK ← rZero;
        while rOne < rA do [ rA ← rA >>> rOne; rLogK ← rLogK + rOne ];
        rA ← rEnd; rBits ← rZero;
        while rOne < rA do [ rA ← rA >>> rOne; rBits ← rBits + rOne ]] x d₄
        (4 * Nat.log 2 (ts.length + 1) + 4 * Nat.log 2 (2 * adj.length + 2) + 8) ∧
      d₄.mem = x.mem ∧ d₄.regs rLogK = Nat.log 2 (ts.length + 1) ∧
      d₄.regs rBits = Nat.log 2 (2 * adj.length + 2) ∧
      ∀ i : Fin 16, i ≠ rA → i ≠ rLogK → i ≠ rBits → d₄.regs i = x.regs i := by
  refine WP.exists_execWithin ?_
  wram_exec [hb.rZero_eq, hb.rOne_eq, hb.rK_eq]
  refine WP.name fun d₁ hd₁ => ?_
  obtain ⟨d₂, hd₂, hm₂, hlogK₂, hfr₂⟩ :=
    Cslib.Algorithms.WordRAM.NatLog.shiftLoop_exec (r := 16) (w := w) (n := ts.length + 1)
      (one := rOne) (rem := rA) (idx := rLogK) (by decide) (by decide) (by decide)
      (x := d₁) (by omega) (by rw [hd₁]; wram_simp [hb.rOne_eq])
      (by rw [hd₁]; wram_simp) (by rw [hd₁]; wram_simp) hf_K (hf_K.of_le (Nat.log_le_self 2 _))
  refine WP.of_execWithin hd₂ ?_
  have h2_0 : d₂.regs rZero = 0 :=
    (hfr₂ rZero (by decide) (by decide)).trans (by rw [hd₁]; wram_simp [hb.rZero_eq])
  have h2_1 : d₂.regs rOne = 1 :=
    (hfr₂ rOne (by decide) (by decide)).trans (by rw [hd₁]; wram_simp [hb.rOne_eq])
  have h2_end : d₂.regs rEnd = 2 * adj.length + 2 :=
    (hfr₂ rEnd (by decide) (by decide)).trans (by rw [hd₁]; wram_simp [hend])
  wram_exec [h2_0, h2_1, h2_end]
  refine WP.name fun d₃ hd₃ => ?_
  obtain ⟨d₄, hd₄, hm₄, hlog2n2₄, hfr₄⟩ :=
    Cslib.Algorithms.WordRAM.NatLog.shiftLoop_exec (r := 16) (w := w) (n := 2 * adj.length + 2)
      (one := rOne) (rem := rA) (idx := rBits) (by decide) (by decide) (by decide)
      (x := d₃) (by omega) (by rw [hd₃]; wram_simp [h2_1])
      (by rw [hd₃]; wram_simp) (by rw [hd₃]; wram_simp) hf_2n2
      (hf_2n2.of_le (Nat.log_le_self 2 (2 * adj.length + 2)))
  exact WP.of_execWithin hd₄ ⟨by omega, by rw [hm₄, hd₃]; wram_simp [hm₂, hd₁],
    (hfr₄ rLogK (by decide) (by decide)).trans (by rw [hd₃]; wram_simp [hlogK₂]), hlog2n2₄,
    fun i hia hik hib => by
      rw [hfr₄ i hia hib, hd₃]; wram_simp [hia, hib]
      rw [hfr₂ i hia hik, hd₁]; wram_simp [hia, hik]⟩

/-- Second half of `initScalarLogsCode`: finishes `rBits` and computes `rB = Nat.log 2 M`. -/
private theorem initScalarLogs_part2 {g v fr w n k m : ℕ} {x d₄ : Data 16}
    (hb : NetBaseRegs g v fr n k m x)
    (hm₄ : d₄.mem = x.mem) (h4_logK : d₄.regs rLogK = Nat.log 2 (k + 1))
    (hlog2n2₄ : d₄.regs rBits = Nat.log 2 (2 * n + 2))
    (h4_reg : ∀ i : Fin 16, i ≠ rA → i ≠ rLogK → i ≠ rBits → d₄.regs i = x.regs i)
    (hf_M : Fits w (n + 1 + m + k + 1)) (hf_b1 : Fits w (Nat.log 2 (2 * n + 2) + 2)) :
    ∃ d₆, ExecWithin w ram[
        rA ← #2; rBits ← rBits + rA;
        rA ← rN + rM; rA ← rA + rK; rB ← #2; rA ← rA + rB; rB ← rZero;
        while rOne < rA do [ rA ← rA >>> rOne; rB ← rB + rOne ]]
        d₄ d₆ (4 * Nat.log 2 (n + 1 + m + k + 1) + 9) ∧
      NetBaseRegs g v fr n k m d₆ ∧ d₆.regs rLogK = Nat.log 2 (k + 1) ∧
      d₆.regs rBits = Nat.log 2 (2 * n + 2) + 2 ∧
      d₆.regs rB = Nat.log 2 (n + 1 + m + k + 1) ∧ d₆.mem = x.mem := by
  set M := n + 1 + m + k + 1
  have h4_0 : d₄.regs rZero = 0 :=
    (h4_reg rZero (by decide) (by decide) (by decide)).trans hb.rZero_eq
  have h4_1 : d₄.regs rOne = 1 := (h4_reg rOne (by decide) (by decide) (by decide)).trans hb.rOne_eq
  have h4_n : d₄.regs rN = n := (h4_reg rN (by decide) (by decide) (by decide)).trans hb.rN_eq
  have h4_k : d₄.regs rK = k := (h4_reg rK (by decide) (by decide) (by decide)).trans hb.rK_eq
  have h4_m : d₄.regs rM = m := (h4_reg rM (by decide) (by decide) (by decide)).trans hb.rM_eq
  have hf_nm : Fits w (n + m) := hf_M.of_le (by omega)
  have hf_nmk : Fits w (n + m + k) := hf_M.of_le (by omega)
  have hf_nmk2 : Fits w (n + m + k + 2) := hf_M.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [h4_0, h4_1, h4_n, h4_k, h4_m, hlog2n2₄]
  refine WP.name fun d₅ hd₅ => ?_
  have hM_eq : n + m + k + 2 = M := by omega
  obtain ⟨d₆, hd₆, hm₆, hlogM₆, hfr₆⟩ :=
    Cslib.Algorithms.WordRAM.NatLog.shiftLoop_exec (r := 16) (w := w) (n := M)
      (one := rOne) (rem := rA) (idx := rB) (by decide) (by decide) (by decide)
      (x := d₅) (by omega) (by rw [hd₅]; wram_simp [h4_1])
      (by rw [hd₅]; wram_simp [hM_eq]) (by rw [hd₅]; wram_simp) hf_M
      (hf_M.of_le (Nat.log_le_self 2 M))
  have h6_reg : ∀ i : Fin 16, i ≠ rA → i ≠ rB → i ≠ rLogK → i ≠ rBits → d₆.regs i = x.regs i :=
    fun i hia hib hik hibt => by
      rw [hfr₆ i hia hib, hd₅]; wram_simp [hia, hib, hibt]; exact h4_reg i hia hik hibt
  exact WP.of_execWithin hd₆ ⟨by omega,
    ⟨(h6_reg rZero (by decide) (by decide) (by decide) (by decide)).trans hb.rZero_eq,
      (h6_reg rOne (by decide) (by decide) (by decide) (by decide)).trans hb.rOne_eq,
      (h6_reg rG (by decide) (by decide) (by decide) (by decide)).trans hb.rG_eq,
      (h6_reg rV (by decide) (by decide) (by decide) (by decide)).trans hb.rV_eq,
      (h6_reg rFr (by decide) (by decide) (by decide) (by decide)).trans hb.rFr_eq,
      (h6_reg rN (by decide) (by decide) (by decide) (by decide)).trans hb.rN_eq,
      (h6_reg rK (by decide) (by decide) (by decide) (by decide)).trans hb.rK_eq,
      (h6_reg rM (by decide) (by decide) (by decide) (by decide)).trans hb.rM_eq,
      (h6_reg rLogB (by decide) (by decide) (by decide) (by decide)).trans hb.rLogB_eq⟩,
    (hfr₆ rLogK (by decide) (by decide)).trans (by rw [hd₅]; wram_simp [h4_logK]),
    (hfr₆ rBits (by decide) (by decide)).trans (by rw [hd₅]; wram_simp),
    hlogM₆, by rw [hm₆, hd₅]; wram_simp [hm₄]⟩

/-- Specification of `initScalarLogsCode`: computes `rLogK`, `rBits`, and `rB` in
`12 * n + 4 * m + 8 * k + 47` instructions. -/
private theorem initScalarLogsCode_spec {g v fr w : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 16} (hv : v < adj.length)
    (hb : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) x)
    (hend : x.regs rEnd = 2 * adj.length + 2)
    (hfit_addr : Fits w (fr + 2 * adj.length + 2))
    (hfit_bits : Fits w (essentialFlowInstance adj ts v).bitLength) :
    ∃ y, ExecWithin w initScalarLogsCode x y
        (12 * adj.length + 4 * edgeCount adj + 8 * ts.length + 47) ∧
      NetBaseRegs g v fr adj.length ts.length (edgeCount adj) y ∧
      y.regs rLogK = Nat.log 2 (ts.length + 1) ∧
      y.regs rBits = Nat.log 2 (2 * adj.length + 2) + 2 ∧
      y.regs rB = Nat.log 2 (adj.length + 1 + edgeCount adj + ts.length + 1) ∧
      y.mem = x.mem := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set K := k + 1; set M := n + 1 + m + k + 1
  have hsb_le := scalarBitsVal_le_bitLength adj ts hv
  have hf_K : Fits w K :=
    hfit_bits.of_le (by have := essentialFlowInstance_bitLength_ge adj ts v; omega)
  have hf_M : Fits w M := fits_M_of_fits_bitLength hfit_bits
  have hf_2n2 : Fits w (2 * n + 2) := hfit_addr.of_le (by omega)
  have hlogK_le : Nat.log 2 K ≤ K := Nat.log_le_self 2 K
  have hlog2n2_le : Nat.log 2 (2 * n + 2) ≤ 2 * n + 2 := Nat.log_le_self 2 _
  have hlogM_le : Nat.log 2 M ≤ M := Nat.log_le_self 2 M
  obtain ⟨d₄, hd₄, hm₄, h4_logK, hlog2n2₄, h4_reg⟩ := initScalarLogs_part1 hb hend hf_K hf_2n2
  have hf_b1 : Fits w (Nat.log 2 (2 * n + 2) + 2) :=
    hfit_bits.of_le
      ((by dsimp only [scalarBitsVal]; omega : _ ≤ scalarBitsVal n k m v).trans hsb_le)
  obtain ⟨d₆, hd₆, h6b, h6k, h6bi, h6B, h6m⟩ :=
    initScalarLogs_part2 hb hm₄ h4_logK hlog2n2₄ h4_reg hf_M hf_b1
  have hcomb : ExecWithin w initScalarLogsCode x d₆ (12 * n + 4 * m + 8 * k + 47) := by
    obtain ⟨_, _, he1⟩ := hd₄; obtain ⟨_, _, he2⟩ := hd₆
    cases he1 with | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with | seq h3 h4 =>
    cases h4 with | seq h4 h5 => cases h5 with | seq h5 h6 =>
    exact ⟨_, by dsimp only [n, k, m, K, M] at *; omega,
      h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq he2)))))⟩
  exact ⟨d₆, hcomb, h6b, h6k, h6bi, h6B, h6m⟩

/-- Specification of `initScalarSum1Code` (19 instructions). -/
private theorem initScalarSum1Code_spec {g v fr w : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {d₆ : Data 16} (hv : v < adj.length)
    (hb : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) d₆)
    (h6_logK : d₆.regs rLogK = Nat.log 2 (ts.length + 1))
    (h6_bits : d₆.regs rBits = Nat.log 2 (2 * adj.length + 2) + 2)
    (hlogM₆ : d₆.regs rB = Nat.log 2 (adj.length + 1 + edgeCount adj + ts.length + 1))
    (htab : HoldsLogTable d₆.mem fr adj.length)
    (hfit_addr : Fits w (fr + 2 * adj.length + 2))
    (hfit_bits : Fits w (essentialFlowInstance adj ts v).bitLength) :
    let n := adj.length; let k := ts.length; let m := edgeCount adj
    let K := k + 1; let M := n + 1 + m + k + 1
    ∃ y, ExecWithin w initScalarSum1Code d₆ y 19 ∧
      NetBaseRegs g v fr n k m y ∧
      y.regs rLogK = Nat.log 2 K ∧
      y.regs rA = Nat.log 2 (2 * n + 1) ∧
      y.regs rBits = Nat.log 2 (2 * n + 2) + 2 + Nat.log 2 M + 2 + n * 4 + 4 + n * 10 +
        Nat.log 2 K + Nat.log 2 (2 * n) + Nat.log 2 (2 * n) + Nat.log 2 (2 * n + 1) ∧
      y.mem = d₆.mem := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set K := k + 1; set M := n + 1 + m + k + 1
  have hsb_le := scalarBitsVal_le_bitLength adj ts hv
  have hf_sb' : ∀ z, z ≤ scalarBitsVal n k m v → Fits w z :=
    fun z hz => hfit_bits.of_le (hz.trans hsb_le)
  have hsb_def : scalarBitsVal n k m v =
      (Nat.log 2 (2 * n + 2) + 2) + (Nat.log 2 M + 2) + (4 * n + 4) +
      (10 * n + Nat.log 2 K) +
      (Nat.log 2 (2 * n) + Nat.log 2 (2 * v) + Nat.log 2 K + 10) +
      ((Nat.log 2 K + 10) * m) +
      ((Nat.log 2 (2 * n + 1) + Nat.log 2 K + 10) * k) +
      (Nat.log 2 (2 * n + 1) + Nat.log 2 (2 * n) + Nat.log 2 K + 10) := rfl
  have htab2n : d₆.mem (fr + (n + n)) = Nat.log 2 (2 * n) := by
    rw [show n + n = 2 * n by omega]; exact htab (2 * n) (by omega)
  have htab2n1 : d₆.mem (fr + (n + n) + 1) = Nat.log 2 (2 * n + 1) := by
    rw [show fr + (n + n) + 1 = fr + (2 * n + 1) by omega]; exact htab (2 * n + 1) (by omega)
  have hf_fr2n1 : Fits w (fr + (n + n) + 1) := hfit_addr.of_le (by omega)
  have hf_4n : Fits w (n * 4) := hf_sb' _ (by omega)
  have hf_10n : Fits w (n * 10) := hf_sb' _ (by omega)
  have hf_s1 : Fits w (Nat.log 2 (2 * n + 2) + 2 + Nat.log 2 M + 2 + n * 4 + 4 + n * 10 +
      Nat.log 2 K + Nat.log 2 (2 * n) + Nat.log 2 (2 * n) + Nat.log 2 (2 * n + 1)) :=
    hf_sb' _ (by omega)
  unfold initScalarSum1Code
  wram_exec [hb.rZero_eq, hb.rOne_eq, hb.rG_eq, hb.rV_eq, hb.rFr_eq, hb.rN_eq, hb.rK_eq,
    hb.rM_eq, hb.rLogB_eq, h6_logK, h6_bits, hlogM₆, htab2n, htab2n1]
  refine ⟨⟨by wram_simp [hb.rZero_eq], by wram_simp [hb.rOne_eq], by wram_simp [hb.rG_eq],
      by wram_simp [hb.rV_eq], by wram_simp [hb.rFr_eq], by wram_simp [hb.rN_eq],
      by wram_simp [hb.rK_eq], by wram_simp [hb.rM_eq], by wram_simp [hb.rLogB_eq]⟩,
    by wram_simp [h6_logK]; rfl, by wram_simp, by wram_simp; rfl, by wram_simp⟩

/-- Specification of `initScalarSum2Code` (15 instructions) with abstract starting accumulator
`b₀`. -/
private theorem initScalarSum2Code_spec {g v fr w b₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {d₇ : Data 16} (hv : v < adj.length)
    (hb : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) d₇)
    (hlogK : d₇.regs rLogK = Nat.log 2 (ts.length + 1))
    (hrA : d₇.regs rA = Nat.log 2 (2 * adj.length + 1))
    (hbits : d₇.regs rBits = b₀)
    (htab : HoldsLogTable d₇.mem fr adj.length)
    (hfit_addr : Fits w (fr + 2 * adj.length + 2))
    (hfit_tk1 : Fits w (Nat.log 2 (2 * adj.length + 1) + (Nat.log 2 (ts.length + 1) + 10)))
    (hfit_tot : Fits w (b₀ + Nat.log 2 (2 * v) + Nat.log 2 (ts.length + 1) +
      Nat.log 2 (ts.length + 1) + 20 + (Nat.log 2 (ts.length + 1) + 10) * edgeCount adj +
      (Nat.log 2 (2 * adj.length + 1) + (Nat.log 2 (ts.length + 1) + 10)) * ts.length)) :
    let n := adj.length; let k := ts.length; let m := edgeCount adj; let K := k + 1
    ∃ y, ExecWithin w initScalarSum2Code d₇ y 15 ∧
      NetBaseRegs g v fr n k m y ∧
      y.regs rLogK = Nat.log 2 K ∧
      y.regs rBits = b₀ + Nat.log 2 (2 * v) + Nat.log 2 K + Nat.log 2 K + 20 +
        (Nat.log 2 K + 10) * m + (Nat.log 2 (2 * n + 1) + (Nat.log 2 K + 10)) * k ∧
      y.mem = d₇.mem := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj; set K := k + 1
  have htab2v : d₇.mem (fr + (v + v)) = Nat.log 2 (2 * v) := by
    rw [show v + v = 2 * v by omega]; exact htab (2 * v) (by omega)
  have hf_20 : Fits w 20 := hfit_tot.of_le (by omega)
  have hf_fr2v : Fits w (fr + (v + v)) := hfit_addr.of_le (by omega)
  have hf_logK10 : Fits w (Nat.log 2 K + 10) := hfit_tot.of_le (by omega)
  have hf_gm : Fits w ((Nat.log 2 K + 10) * m) := hfit_tot.of_le (by omega)
  have hf_tk : Fits w ((Nat.log 2 (2 * n + 1) + (Nat.log 2 K + 10)) * k) :=
    hfit_tot.of_le (by omega)
  unfold initScalarSum2Code
  wram_exec [hb.rZero_eq, hb.rOne_eq, hb.rG_eq, hb.rV_eq, hb.rFr_eq, hb.rN_eq, hb.rK_eq,
    hb.rM_eq, hb.rLogB_eq, hlogK, hrA, hbits, htab2v]
  refine ⟨⟨by wram_simp [hb.rZero_eq], by wram_simp [hb.rOne_eq], by wram_simp [hb.rG_eq],
      by wram_simp [hb.rV_eq], by wram_simp [hb.rFr_eq], by wram_simp [hb.rN_eq],
      by wram_simp [hb.rK_eq], by wram_simp [hb.rM_eq], by wram_simp [hb.rLogB_eq]⟩,
    by wram_simp [hlogK]; rfl, by wram_simp; rfl, by wram_simp⟩

/-- Specification of `initScalarBitsCode`: computes `rLogK = Nat.log 2 (k + 1)` and `rBits =
scalarBitsVal n k m v`, leaving memory untouched, in `12 * n + 4 * m + 8 * k + 81` instructions. -/
private theorem initScalarBitsCode_spec {g v fr w : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 16} (hv : v < adj.length)
    (hb : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) x)
    (hend : x.regs rEnd = 2 * adj.length + 2)
    (htab : HoldsLogTable x.mem fr adj.length)
    (hfit_addr : Fits w (fr + 2 * adj.length + 2))
    (hfit_bits : Fits w (essentialFlowInstance adj ts v).bitLength) :
    ∃ y, ExecWithin w initScalarBitsCode x y
        (12 * adj.length + 4 * edgeCount adj + 8 * ts.length + 81) ∧
      NetBaseRegs g v fr adj.length ts.length (edgeCount adj) y ∧
      y.regs rLogK = Nat.log 2 (ts.length + 1) ∧
      y.regs rBits = scalarBitsVal adj.length ts.length (edgeCount adj) v ∧
      y.mem = x.mem := by
  obtain ⟨d₁, hd₁, hb₁, hlogK₁, hbits₁, hB₁, hmem₁⟩ :=
    initScalarLogsCode_spec hv hb hend hfit_addr hfit_bits
  obtain ⟨d₂, hd₂, hb₂, hlogK₂, hrA₂, hbits₂, hmem₂⟩ :=
    initScalarSum1Code_spec hv hb₁ hlogK₁ hbits₁ hB₁ (hmem₁ ▸ htab) hfit_addr hfit_bits
  have hsum_eq :
      (Nat.log 2 (2 * adj.length + 2) + 2 +
        Nat.log 2 (adj.length + 1 + edgeCount adj + ts.length + 1) + 2 + adj.length * 4 + 4 +
        adj.length * 10 + Nat.log 2 (ts.length + 1) + Nat.log 2 (2 * adj.length) +
        Nat.log 2 (2 * adj.length) + Nat.log 2 (2 * adj.length + 1)) +
      Nat.log 2 (2 * v) + Nat.log 2 (ts.length + 1) + Nat.log 2 (ts.length + 1) + 20 +
      (Nat.log 2 (ts.length + 1) + 10) * edgeCount adj +
      (Nat.log 2 (2 * adj.length + 1) + (Nat.log 2 (ts.length + 1) + 10)) * ts.length =
      scalarBitsVal adj.length ts.length (edgeCount adj) v := by
    dsimp only [scalarBitsVal]
    have htk : (Nat.log 2 (2 * adj.length + 1) + (Nat.log 2 (ts.length + 1) + 10)) * ts.length =
        (Nat.log 2 (2 * adj.length + 1) + Nat.log 2 (ts.length + 1) + 10) * ts.length := by ring
    omega
  have hfit_tk1 : Fits w (Nat.log 2 (2 * adj.length + 1) + (Nat.log 2 (ts.length + 1) + 10)) :=
    hfit_bits.of_le (by
      have h1 := scalarBitsVal_le_bitLength adj ts hv
      dsimp only [scalarBitsVal] at h1; omega)
  have hfit_tot : Fits w _ :=
    hfit_bits.of_le (hsum_eq.le.trans (scalarBitsVal_le_bitLength adj ts hv))
  obtain ⟨d₃, hd₃, hb₃, hlogK₃, hbits₃, hmem₃⟩ :=
    initScalarSum2Code_spec hv hb₂ hlogK₂ hrA₂ hbits₂ (hmem₂ ▸ hmem₁ ▸ htab) hfit_addr
      hfit_tk1 hfit_tot
  exact ⟨d₃, (hd₁.seq (hd₂.seq hd₃)).mono (by omega), hb₃, hlogK₃, hbits₃.trans hsum_eq,
    hmem₃.trans (hmem₂.trans hmem₁)⟩

/-- Loop invariant for `addSplitLogCode`. -/
private structure SplitLogInv (g v fr n k m b0 : ℕ) (m₀ : ℕ → ℕ) (d : Data 16) : Prop where
  idx_le : d.regs rIdx ≤ 2 * n
  base : NetBaseRegs g v fr n k m d
  end_eq : d.regs rEnd = 2 * n
  bits_eq : d.regs rBits = b0 + ((List.range (d.regs rIdx)).map (Nat.log 2)).sum
  mem_eq : d.mem = m₀

/-- Single iteration of the loop in `addSplitLogCode`. -/
private theorem addSplitLogBody_step {g v fr w n k m b0 : ℕ} {m₀ : ℕ → ℕ}
    (htab : HoldsLogTable m₀ fr n) (hfit_addr : Fits w (fr + 2 * n + 2))
    (hfit_sum : Fits w (b0 + splitLogSum n))
    {d : Data 16} (hI : SplitLogInv g v fr n k m b0 m₀ d) (hc : (Cond.lt rIdx rEnd).Holds d) :
    ∃ z, ExecWithin w ram[
        rA ← rLogB + rIdx; rA ← *rA; rBits ← rBits + rA; rIdx ← rIdx + rOne] d z 4 ∧
      SplitLogInv g v fr n k m b0 m₀ z ∧ 2 * n - z.regs rIdx < 2 * n - d.regs rIdx := by
  have hdb := hI.base
  have hlt : d.regs rIdx < 2 * n := by simpa only [Cond.holds_lt, hI.end_eq] using hc
  generalize hidx : d.regs rIdx = idx at hlt ⊢
  have hdbits : d.regs rBits = b0 + ((List.range idx).map (Nat.log 2)).sum := hidx ▸ hI.bits_eq
  have hval : d.mem (fr + idx) = Nat.log 2 idx := by rw [hI.mem_eq]; exact htab idx (by omega)
  have hsum_succ : ((List.range (idx + 1)).map (Nat.log 2)).sum =
      ((List.range idx).map (Nat.log 2)).sum + Nat.log 2 idx := by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hpre : ((List.range (idx + 1)).map (Nat.log 2)).sum ≤ splitLogSum n := by
    rw [splitLogSum_eq_range_two_mul]
    have htake : List.range (idx + 1) = (List.range (2 * n)).take (idx + 1) :=
      List.ext_getElem (by simp only [List.length_range, List.length_take]; omega)
        fun _ _ _ => by simp only [List.getElem_range, List.getElem_take]
    conv_rhs =>
      rw [← List.take_append_drop (idx + 1) (List.range (2 * n)), List.map_append, List.sum_append]
    rw [htake]; exact Nat.le_add_right _ _
  have hf_s : Fits w (b0 + ((List.range idx).map (Nat.log 2)).sum + Nat.log 2 idx) :=
    hfit_sum.of_le (by omega)
  have hf_a : Fits w (fr + idx) := hfit_addr.of_le (by omega)
  have hf_i1 : Fits w (idx + 1) := hfit_addr.of_le (by omega)
  wram_exec [hdb.rOne_eq, hdb.rLogB_eq, hidx, hdbits, hval]
  exact ⟨⟨by wram_simp; omega,
    ⟨by wram_simp [hdb.rZero_eq], by wram_simp [hdb.rOne_eq], by wram_simp [hdb.rG_eq],
      by wram_simp [hdb.rV_eq], by wram_simp [hdb.rFr_eq], by wram_simp [hdb.rN_eq],
      by wram_simp [hdb.rK_eq], by wram_simp [hdb.rM_eq], by wram_simp [hdb.rLogB_eq]⟩,
    by wram_simp [hI.end_eq], by wram_simp [hsum_succ]; omega, by wram_simp [hI.mem_eq]⟩,
    by wram_simp; omega⟩

/-- Specification of `addSplitLogCode`: adds `splitLogSum n` to `rBits` in `12 * n + 4`
instructions, preserving memory. -/
private theorem addSplitLogCode_spec {g v fr w b0 : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 16}
    (hb : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) x)
    (hbits : x.regs rBits = b0)
    (htab : HoldsLogTable x.mem fr adj.length)
    (hfit_addr : Fits w (fr + 2 * adj.length + 2))
    (hfit_sum : Fits w (b0 + splitLogSum adj.length)) :
    ∃ y, ExecWithin w addSplitLogCode x y (12 * adj.length + 4) ∧
      NetBaseRegs g v fr adj.length ts.length (edgeCount adj) y ∧
      y.regs rBits = b0 + splitLogSum adj.length ∧
      y.mem = x.mem := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  unfold addSplitLogCode; refine WP.exists_execWithin ?_
  wram_exec [hb.rZero_eq, hb.rN_eq]
  refine WP.name fun d₀ hd₀ => ?_
  have hI0 : SplitLogInv g v fr n k m b0 x.mem d₀ := by
    rw [hd₀]
    exact ⟨by wram_simp; exact Nat.zero_le _,
      ⟨by wram_simp [hb.rZero_eq], by wram_simp [hb.rOne_eq], by wram_simp [hb.rG_eq],
        by wram_simp [hb.rV_eq], by wram_simp [hb.rFr_eq], by wram_simp [hb.rN_eq],
        by wram_simp [hb.rK_eq], by wram_simp [hb.rM_eq], by wram_simp [hb.rLogB_eq]⟩,
      by wram_simp; omega,
      by wram_simp [hbits, List.range_zero, List.map_nil, List.sum_nil], by wram_simp⟩
  obtain ⟨y, hy, hIy, hnc⟩ := ExecWithin.loop_invariant (T := 4) (SplitLogInv g v fr n k m b0 x.mem)
    (fun d => 2 * n - d.regs rIdx)
    (fun _ hI hc => addSplitLogBody_step htab hfit_addr hfit_sum hI hc) hI0
  have heq_y : y.regs rIdx = 2 * n :=
    Nat.le_antisymm hIy.idx_le (by simpa only [Cond.holds_lt, hIy.end_eq, not_lt] using hnc)
  have hr0 : d₀.regs rIdx = 0 := by rw [hd₀]; wram_simp
  refine WP.of_execWithin hy ⟨by rw [hr0]; omega, hIy.base, ?_, hIy.mem_eq⟩
  rw [hIy.bits_eq, heq_y, ← splitLogSum_eq_range_two_mul]

/-- Loop 1 invariant for `addGraphLogCode` (vertex-degree weighted tail logs). -/
private structure GraphLog1Inv (g v fr b0 : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (m₀ : ℕ → ℕ) (d : Data 16) : Prop where
  idx_le : d.regs rIdx ≤ adj.length
  base : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) d
  ptr_eq : d.regs rPtr = offAddr g adj.length ts.length
  bits_eq : d.regs rBits = b0 +
    ((List.range (d.regs rIdx)).map fun u => (adj.getD u []).length * Nat.log 2 (2 * u + 1)).sum
  mem_eq : d.mem = m₀

/-- Prefix monotonicity for `List.range` sums of nonnegative terms. -/
private theorem sum_range_mono {u n : ℕ} (hle : u ≤ n) (f : ℕ → ℕ) :
    ((List.range u).map f).sum ≤ ((List.range n).map f).sum := by
  have htake : List.range u = (List.range n).take u :=
    List.ext_getElem (by simp only [List.length_range, List.length_take]; omega)
      fun _ _ _ => by simp only [List.getElem_range, List.getElem_take]
  conv_rhs => rw [← List.take_append_drop u (List.range n), List.map_append, List.sum_append]
  rw [htake]; exact Nat.le_add_right _ _

/-- Single iteration of Loop 1 in `addGraphLogCode`. -/
private theorem addGraphLogLoop1_step {g v fr w b0 : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (hg : HoldsGraph m₀ g adj ts) (htab : HoldsLogTable m₀ fr adj.length)
    (hle : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit_addr : Fits w (fr + 2 * adj.length + 2))
    (hfit_S1 : Fits w (b0 + ((List.range adj.length).map fun u =>
      (adj.getD u []).length * Nat.log 2 (2 * u + 1)).sum))
    {d : Data 16} (hI : GraphLog1Inv g v fr b0 adj ts m₀ d) (hc : (Cond.lt rIdx rN).Holds d) :
    ∃ z, ExecWithin w ram[
        rA ← rPtr + rIdx; rB ← *rA; rA ← rA + rOne; rA ← *rA; rA ← rA - rB;
        rB ← rIdx + rIdx; rB ← rB + rOne; rB ← rLogB + rB; rB ← *rB;
        rA ← rA * rB; rBits ← rBits + rA; rIdx ← rIdx + rOne] d z 12 ∧
      GraphLog1Inv g v fr b0 adj ts m₀ z ∧ adj.length - z.regs rIdx < adj.length - d.regs rIdx := by
  have hgs : graphSize adj.length ts.length (edgeCount adj) =
      4 + ts.length + 2 * adj.length + edgeCount adj := rfl
  have hdb := hI.base
  have hlt : d.regs rIdx < adj.length := by simpa only [Cond.holds_lt, hdb.rN_eq] using hc
  generalize hidx : d.regs rIdx = u at hlt ⊢
  have hdbits := hidx ▸ hI.bits_eq
  have ho1 : d.mem (offAddr g adj.length ts.length + u) = fwdOffset adj u := by
    rw [hI.mem_eq]; exact hg.offsets u (by omega)
  have ho2 : d.mem (offAddr g adj.length ts.length + u + 1) = fwdOffset adj (u + 1) := by
    rw [hI.mem_eq, show offAddr g adj.length ts.length + u + 1 =
      offAddr g adj.length ts.length + (u + 1) by omega]
    exact hg.offsets (u + 1) (by omega)
  have hdeg : fwdOffset adj (u + 1) - fwdOffset adj u = (adj.getD u []).length := by
    rw [fwdOffset_succ hlt, Nat.add_sub_cancel_left]
    simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hfle : fwdOffset adj u ≤ fwdOffset adj (u + 1) := fwdOffset_mono adj (by omega)
  have hlog : d.mem (fr + (u + u + 1)) = Nat.log 2 (2 * u + 1) := by
    rw [hI.mem_eq, show u + u + 1 = 2 * u + 1 by omega]; exact htab (2 * u + 1) (by omega)
  have hsum_succ : ((List.range (u + 1)).map fun q =>
        (adj.getD q []).length * Nat.log 2 (2 * q + 1)).sum =
      ((List.range u).map fun q => (adj.getD q []).length * Nat.log 2 (2 * q + 1)).sum +
        (adj.getD u []).length * Nat.log 2 (2 * u + 1) := by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hpre := sum_range_mono (by omega : u + 1 ≤ adj.length)
    (fun q => (adj.getD q []).length * Nat.log 2 (2 * q + 1))
  have hf_offu1 : Fits w (offAddr g adj.length ts.length + u + 1) :=
    hfit_addr.of_le (by unfold offAddr; omega)
  have hf_fo : Fits w (fwdOffset adj (u + 1)) :=
    hfit_addr.of_le (by have := fwdOffset_le_edgeCount adj (u + 1); omega)
  have hf_u1 : Fits w (u + 1) := hfit_addr.of_le (by omega)
  have hf_fr2u1 : Fits w (fr + (u + u + 1)) := hfit_addr.of_le (by omega)
  have hf_prod : Fits w ((fwdOffset adj (u + 1) - fwdOffset adj u) * Nat.log 2 (2 * u + 1)) :=
    hfit_S1.of_le (by rw [hdeg]; omega)
  have hf_add : Fits w (b0 + ((List.range u).map fun q =>
      (adj.getD q []).length * Nat.log 2 (2 * q + 1)).sum +
      (fwdOffset adj (u + 1) - fwdOffset adj u) * Nat.log 2 (2 * u + 1)) :=
    hfit_S1.of_le (by rw [hdeg]; omega)
  wram_exec [hdb.rOne_eq, hdb.rLogB_eq, hidx, hI.ptr_eq, hdbits, ho1, ho2, hlog]
  exact ⟨⟨by wram_simp; omega,
    ⟨by wram_simp [hdb.rZero_eq], by wram_simp [hdb.rOne_eq], by wram_simp [hdb.rG_eq],
      by wram_simp [hdb.rV_eq], by wram_simp [hdb.rFr_eq], by wram_simp [hdb.rN_eq],
      by wram_simp [hdb.rK_eq], by wram_simp [hdb.rM_eq], by wram_simp [hdb.rLogB_eq]⟩,
    by wram_simp [hI.ptr_eq], by wram_simp [hdeg, hsum_succ]; omega, by wram_simp [hI.mem_eq]⟩,
    by wram_simp; omega⟩

/-- Loop 2 invariant for `addGraphLogCode` (target-vertex logs over `0 .. m - 1`). -/
private structure GraphLog2Inv (g v fr b1 : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (m₀ : ℕ → ℕ) (d : Data 16) : Prop where
  idx_le : d.regs rIdx ≤ edgeCount adj
  base : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) d
  ptr_eq : d.regs rPtr = tgtAddr g adj.length ts.length
  bits_eq : d.regs rBits = b1 +
    ((adj.flatten.take (d.regs rIdx)).map fun y => Nat.log 2 (2 * y)).sum
  mem_eq : d.mem = m₀

/-- Single iteration of Loop 2 in `addGraphLogCode`. -/
private theorem addGraphLogLoop2_step {g v fr w b1 : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (hg : HoldsGraph m₀ g adj ts) (hval : GraphValid adj ts)
    (htab : HoldsLogTable m₀ fr adj.length)
    (hle : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit_addr : Fits w (fr + 2 * adj.length + 2))
    (hfit_tot : Fits w (b1 + (adj.flatten.map fun y => Nat.log 2 (2 * y)).sum))
    {d : Data 16} (hI : GraphLog2Inv g v fr b1 adj ts m₀ d) (hc : (Cond.lt rIdx rM).Holds d) :
    ∃ z, ExecWithin w ram[
        rA ← rPtr + rIdx; rA ← *rA; rA ← rA + rA; rA ← rLogB + rA; rA ← *rA;
        rBits ← rBits + rA; rIdx ← rIdx + rOne] d z 7 ∧
      GraphLog2Inv g v fr b1 adj ts m₀ z ∧
      edgeCount adj - z.regs rIdx < edgeCount adj - d.regs rIdx := by
  have hgs : graphSize adj.length ts.length (edgeCount adj) =
      4 + ts.length + 2 * adj.length + edgeCount adj := rfl
  have hdb := hI.base
  have hlt : d.regs rIdx < edgeCount adj := by simpa only [Cond.holds_lt, hdb.rM_eq] using hc
  generalize hidx : d.regs rIdx = e at hlt ⊢
  have hdbits := hidx ▸ hI.bits_eq
  have heflat : e < adj.flatten.length := by rw [length_flatten_eq_edgeCount]; exact hlt
  have htgt : d.mem (tgtAddr g adj.length ts.length + e) = adj.flatten[e] := by
    rw [hI.mem_eq]; exact hg.targets e heflat
  have hylt : adj.flatten[e] < adj.length := by
    obtain ⟨row, hrow, hu⟩ := List.mem_flatten.mp (List.getElem_mem heflat)
    exact hval.adj_lt row hrow _ hu
  have hlog : d.mem (fr + (adj.flatten[e] + adj.flatten[e])) = Nat.log 2 (2 * adj.flatten[e]) := by
    rw [hI.mem_eq, show adj.flatten[e] + adj.flatten[e] = 2 * adj.flatten[e] by omega]
    exact htab (2 * adj.flatten[e]) (by omega)
  have hsum_succ : ((adj.flatten.take (e + 1)).map fun y => Nat.log 2 (2 * y)).sum =
      ((adj.flatten.take e).map fun y => Nat.log 2 (2 * y)).sum +
        Nat.log 2 (2 * adj.flatten[e]) := by
    rw [List.take_succ_eq_append_getElem heflat, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
  have hpre : ((adj.flatten.take (e + 1)).map fun y => Nat.log 2 (2 * y)).sum ≤
      (adj.flatten.map fun y => Nat.log 2 (2 * y)).sum := by
    conv_rhs => rw [← List.take_append_drop (e + 1) adj.flatten, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have hf_te : Fits w (tgtAddr g adj.length ts.length + e) :=
    hfit_addr.of_le (by unfold tgtAddr; omega)
  have hf_2y : Fits w (fr + (adj.flatten[e] + adj.flatten[e])) := hfit_addr.of_le (by omega)
  have hf_e1 : Fits w (e + 1) := hfit_addr.of_le (by omega)
  have hf_add : Fits w (b1 + ((adj.flatten.take e).map fun y => Nat.log 2 (2 * y)).sum +
      Nat.log 2 (2 * adj.flatten[e])) := hfit_tot.of_le (by omega)
  wram_exec [hdb.rOne_eq, hdb.rLogB_eq, hidx, hI.ptr_eq, hdbits, htgt, hlog]
  exact ⟨⟨by wram_simp; omega,
    ⟨by wram_simp [hdb.rZero_eq], by wram_simp [hdb.rOne_eq], by wram_simp [hdb.rG_eq],
      by wram_simp [hdb.rV_eq], by wram_simp [hdb.rFr_eq], by wram_simp [hdb.rN_eq],
      by wram_simp [hdb.rK_eq], by wram_simp [hdb.rM_eq], by wram_simp [hdb.rLogB_eq]⟩,
    by wram_simp [hI.ptr_eq], by wram_simp [hsum_succ]; omega, by wram_simp [hI.mem_eq]⟩,
    by wram_simp; omega⟩

/-- Initial `GraphLog1Inv` after setting `rPtr ← offAddr` and `rIdx ← 0`. -/
private theorem graphLog1Inv_init {g v fr b0 : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x d₀ : Data 16} (hb : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) x)
    (hbits : x.regs rBits = b0)
    (hd₀ : d₀ = ((((x.set rA 3).set rPtr (g + 3)).set rPtr (g + 3 + ts.length)).set
      rPtr (g + 3 + ts.length + adj.length)).set rIdx 0) :
    GraphLog1Inv g v fr b0 adj ts x.mem d₀ := by
  rw [hd₀]
  exact ⟨by wram_simp; exact Nat.zero_le _,
    ⟨by wram_simp [hb.rZero_eq], by wram_simp [hb.rOne_eq], by wram_simp [hb.rG_eq],
      by wram_simp [hb.rV_eq], by wram_simp [hb.rFr_eq], by wram_simp [hb.rN_eq],
      by wram_simp [hb.rK_eq], by wram_simp [hb.rM_eq], by wram_simp [hb.rLogB_eq]⟩,
    by wram_simp; rfl, by wram_simp [hbits, List.range_zero, List.map_nil, List.sum_nil],
    by wram_simp⟩

/-- Specification of `addGraphLogCode`: adds `graphEdgeLogSum adj` to `rBits` in
`14 * n + 9 * m + 12` instructions, preserving memory. -/
private theorem addGraphLogCode_spec {g v fr w b0 : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 16} (hg : HoldsGraph x.mem g adj ts) (hval : GraphValid adj ts)
    (hb : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) x)
    (hbits : x.regs rBits = b0) (htab : HoldsLogTable x.mem fr adj.length)
    (hle : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit_addr : Fits w (fr + 2 * adj.length + 2))
    (hfit_sum : Fits w (b0 + graphEdgeLogSum adj)) :
    ∃ y, ExecWithin w addGraphLogCode x y (14 * adj.length + 9 * edgeCount adj + 12) ∧
      NetBaseRegs g v fr adj.length ts.length (edgeCount adj) y ∧
      y.regs rBits = b0 + graphEdgeLogSum adj ∧
      y.mem = x.mem := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  have hgs : graphSize n k m = 4 + k + 2 * n + m := rfl
  have hsplit := graphEdgeLogSum_eq_split adj
  set S1 := ((List.range n).map fun u => (adj.getD u []).length * Nat.log 2 (2 * u + 1)).sum
  set S2 := (adj.flatten.map fun y => Nat.log 2 (2 * y)).sum
  unfold addGraphLogCode; refine WP.exists_execWithin ?_
  have hf_off : Fits w (g + 3 + k + n) := hfit_addr.of_le (by omega)
  wram_exec [hb.rZero_eq, hb.rG_eq, hb.rK_eq, hb.rN_eq]
  refine WP.name fun d₀ hd₀ => ?_
  have hI10 : GraphLog1Inv g v fr b0 adj ts x.mem d₀ := graphLog1Inv_init hb hbits hd₀
  have hf_S1 : Fits w (b0 + ((List.range adj.length).map fun u =>
      (adj.getD u []).length * Nat.log 2 (2 * u + 1)).sum) :=
    hfit_sum.of_le (by dsimp only [n, S1, S2] at hsplit ⊢; omega)
  obtain ⟨d₁, hd₁, hI1, hnc₁⟩ := ExecWithin.loop_invariant (T := 12)
    (GraphLog1Inv g v fr b0 adj ts x.mem) (fun d => n - d.regs rIdx)
    (fun _ hI hc => addGraphLogLoop1_step hg htab hle hfit_addr hf_S1 hI hc) hI10
  have heq₁ : d₁.regs rIdx = n :=
    Nat.le_antisymm hI1.idx_le (by simpa only [Cond.holds_lt, hI1.base.rN_eq, not_lt] using hnc₁)
  refine WP.of_execWithin hd₁ ?_
  have hf_tgt : Fits w (offAddr g n k + n + 1) := hfit_addr.of_le (by unfold offAddr; omega)
  wram_exec [hI1.base.rZero_eq, hI1.base.rOne_eq, hI1.base.rN_eq, hI1.ptr_eq]
  refine WP.name fun d₂ hd₂ => ?_
  have hI20 : GraphLog2Inv g v fr (b0 + S1) adj ts x.mem d₂ := by
    rw [hd₂]
    exact ⟨by wram_simp; exact Nat.zero_le _,
      ⟨by wram_simp [hI1.base.rZero_eq], by wram_simp [hI1.base.rOne_eq],
        by wram_simp [hI1.base.rG_eq], by wram_simp [hI1.base.rV_eq],
        by wram_simp [hI1.base.rFr_eq], by wram_simp [hI1.base.rN_eq],
        by wram_simp [hI1.base.rK_eq], by wram_simp [hI1.base.rM_eq],
        by wram_simp [hI1.base.rLogB_eq]⟩,
      by wram_simp; unfold offAddr tgtAddr; omega,
      by wram_simp [hI1.bits_eq, heq₁, List.take_zero, List.map_nil, List.sum_nil]; rfl,
      by wram_simp [hI1.mem_eq]⟩
  obtain ⟨y, hy, hI2, hnc₂⟩ := ExecWithin.loop_invariant (T := 7)
    (GraphLog2Inv g v fr (b0 + S1) adj ts x.mem) (fun d => m - d.regs rIdx)
    (fun _ hI hc => addGraphLogLoop2_step hg hval htab hle hfit_addr
      (hfit_sum.of_le (by omega)) hI hc) hI20
  have heq₂ : y.regs rIdx = m :=
    Nat.le_antisymm hI2.idx_le (by simpa only [Cond.holds_lt, hI2.base.rM_eq, not_lt] using hnc₂)
  have hr0 : d₀.regs rIdx = 0 := by rw [hd₀]; wram_simp
  have hr2 : d₂.regs rIdx = 0 := by rw [hd₂]; wram_simp
  refine WP.of_execWithin hy ⟨by rw [hr0, hr2]; omega, hI2.base, ?_, hI2.mem_eq⟩
  rw [hI2.bits_eq, heq₂, show m = adj.flatten.length from (length_flatten_eq_edgeCount adj).symm,
    List.take_length, hsplit]; omega

/-- Loop invariant for the terminal-log loop in `finishLimbWidthCode`. -/
private structure TermLogInv (g v fr b0 : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (m₀ : ℕ → ℕ) (d : Data 16) : Prop where
  idx_le : d.regs rIdx ≤ ts.length
  base : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) d
  ptr_eq : d.regs rPtr = termAddr g
  bits_eq : d.regs rBits = b0 + ((ts.take (d.regs rIdx)).map fun t => Nat.log 2 (2 * t + 1)).sum
  mem_eq : d.mem = m₀

/-- Single iteration of the terminal-log loop in `finishLimbWidthCode`. -/
private theorem finishLimbWidthBody_step {g v fr w b0 : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (hg : HoldsGraph m₀ g adj ts) (hval : GraphValid adj ts)
    (htab : HoldsLogTable m₀ fr adj.length)
    (hle : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hbit_eq : b0 + termLogSum ts = (essentialFlowInstance adj ts v).bitLength)
    (hfit_addr : Fits w (fr + 2 * adj.length + 2))
    (hfit_bits : Fits w (essentialFlowInstance adj ts v).bitLength)
    {d : Data 16} (hI : TermLogInv g v fr b0 adj ts m₀ d) (hc : (Cond.lt rIdx rK).Holds d) :
    ∃ z, ExecWithin w ram[
        rA ← rPtr + rIdx; rA ← *rA; rA ← rA + rA; rA ← rA + rOne; rA ← rLogB + rA; rA ← *rA;
        rBits ← rBits + rA; rIdx ← rIdx + rOne] d z 8 ∧
      TermLogInv g v fr b0 adj ts m₀ z ∧ ts.length - z.regs rIdx < ts.length - d.regs rIdx := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  have hgs : graphSize n k m = 4 + k + 2 * n + m := rfl
  have hdb := hI.base
  have hlt : d.regs rIdx < k := by simpa only [Cond.holds_lt, hdb.rK_eq] using hc
  generalize hidx : d.regs rIdx = i at hlt ⊢
  have hdbits := hidx ▸ hI.bits_eq
  have ht_eq : d.mem (termAddr g + i) = ts[i] := by rw [hI.mem_eq]; exact hg.terms i hlt
  have ht_lt : ts[i] < n := hval.terminals_lt _ (List.getElem_mem hlt)
  have hlog : d.mem (fr + (ts[i] + ts[i] + 1)) = Nat.log 2 (2 * ts[i] + 1) := by
    rw [hI.mem_eq, show ts[i] + ts[i] + 1 = 2 * ts[i] + 1 by omega]
    exact htab (2 * ts[i] + 1) (by omega)
  have hsum_succ : ((ts.take (i + 1)).map fun t => Nat.log 2 (2 * t + 1)).sum =
      ((ts.take i).map fun t => Nat.log 2 (2 * t + 1)).sum + Nat.log 2 (2 * ts[i] + 1) := by
    rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
  have hpre : ((ts.take (i + 1)).map fun t => Nat.log 2 (2 * t + 1)).sum ≤ termLogSum ts := by
    conv_rhs => rw [termLogSum, ← List.take_append_drop (i + 1) ts,
      List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have hf_ti : Fits w (termAddr g + i) := hfit_addr.of_le (by unfold termAddr; omega)
  have hf_2t1 : Fits w (fr + (ts[i] + ts[i] + 1)) := hfit_addr.of_le (by omega)
  have hf_i1 : Fits w (i + 1) := hfit_addr.of_le (by omega)
  have hf_add : Fits w (b0 + ((ts.take i).map fun t => Nat.log 2 (2 * t + 1)).sum +
      Nat.log 2 (2 * ts[i] + 1)) := hfit_bits.of_le (by omega)
  wram_exec [hdb.rOne_eq, hdb.rLogB_eq, hidx, hI.ptr_eq, hdbits, ht_eq, hlog]
  exact ⟨⟨by wram_simp; omega,
    ⟨by wram_simp [hdb.rZero_eq], by wram_simp [hdb.rOne_eq], by wram_simp [hdb.rG_eq],
      by wram_simp [hdb.rV_eq], by wram_simp [hdb.rFr_eq], by wram_simp [hdb.rN_eq],
      by wram_simp [hdb.rK_eq], by wram_simp [hdb.rM_eq], by wram_simp [hdb.rLogB_eq]⟩,
    by wram_simp [hI.ptr_eq], by wram_simp [hsum_succ]; omega, by wram_simp [hI.mem_eq]⟩,
    by wram_simp; omega⟩

/-- Base-register preservation when only `rA` and `rBits` were modified. -/
private theorem netBaseRegs_of_ne_rA_rBits {g v fr n k m : ℕ} {d₁ d₃ : Data 16}
    (hb : NetBaseRegs g v fr n k m d₁)
    (hreg : ∀ i : Fin 16, i ≠ rA → i ≠ rBits → d₃.regs i = d₁.regs i) :
    NetBaseRegs g v fr n k m d₃ :=
  ⟨(hreg rZero (by decide) (by decide)).trans hb.rZero_eq,
   (hreg rOne (by decide) (by decide)).trans hb.rOne_eq,
   (hreg rG (by decide) (by decide)).trans hb.rG_eq,
   (hreg rV (by decide) (by decide)).trans hb.rV_eq,
   (hreg rFr (by decide) (by decide)).trans hb.rFr_eq,
   (hreg rN (by decide) (by decide)).trans hb.rN_eq,
   (hreg rK (by decide) (by decide)).trans hb.rK_eq,
   (hreg rM (by decide) (by decide)).trans hb.rM_eq,
   (hreg rLogB (by decide) (by decide)).trans hb.rLogB_eq⟩

/-- Specification of `finishLimbWidthCode`: adds `termLogSum ts` and computes `limbWidth` in
`8 * n + 8 * m + 18 * k + 60` instructions, preserving memory. -/
private theorem finishLimbWidthCode_spec {g v fr w b0 : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 16} (hg : HoldsGraph x.mem g adj ts) (hval : GraphValid adj ts) (hv : v < adj.length)
    (hb : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) x)
    (hbits : x.regs rBits = b0)
    (hbit_eq : b0 + termLogSum ts = (essentialFlowInstance adj ts v).bitLength)
    (htab : HoldsLogTable x.mem fr adj.length)
    (hle : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit_addr : Fits w (fr + 2 * adj.length + 2))
    (hfit_bits : Fits w (essentialFlowInstance adj ts v).bitLength) :
    ∃ y, ExecWithin w finishLimbWidthCode x y
        (8 * adj.length + 8 * edgeCount adj + 18 * ts.length + 60) ∧
      NetBaseRegs g v fr adj.length ts.length (edgeCount adj) y ∧
      y.regs rBits = (essentialFlowInstance adj ts v).limbWidth ∧
      y.mem = x.mem := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set B := (essentialFlowInstance adj ts v).bitLength
  have hgs : graphSize n k m = 4 + k + 2 * n + m := rfl
  have hB_ge := essentialFlowInstance_bitLength_ge adj ts v
  have hlogB_le := log_essentialFlowInstance_bitLength_le hval hv
  unfold finishLimbWidthCode; refine WP.exists_execWithin ?_
  have hf_term : Fits w (g + 3) := hfit_addr.of_le (by omega)
  wram_exec [hb.rZero_eq, hb.rG_eq]
  refine WP.name fun d₀ hd₀ => ?_
  have hI0 : TermLogInv g v fr b0 adj ts x.mem d₀ := by
    rw [hd₀]
    exact ⟨by wram_simp; exact Nat.zero_le _,
      ⟨by wram_simp [hb.rZero_eq], by wram_simp [hb.rOne_eq], by wram_simp [hb.rG_eq],
        by wram_simp [hb.rV_eq], by wram_simp [hb.rFr_eq], by wram_simp [hb.rN_eq]; rfl,
        by wram_simp [hb.rK_eq]; rfl, by wram_simp [hb.rM_eq]; rfl, by wram_simp [hb.rLogB_eq]⟩,
      by wram_simp; rfl, by wram_simp [hbits, List.take_zero, List.map_nil, List.sum_nil],
      by wram_simp⟩
  obtain ⟨d₁, hd₁, hI1, hnc₁⟩ := ExecWithin.loop_invariant (T := 8)
    (TermLogInv g v fr b0 adj ts x.mem) (fun d => k - d.regs rIdx)
    (fun _ hI hc => finishLimbWidthBody_step hg hval htab hle hbit_eq hfit_addr hfit_bits hI hc) hI0
  have heq₁ : d₁.regs rIdx = k :=
    Nat.le_antisymm hI1.idx_le (by simpa only [Cond.holds_lt, hI1.base.rK_eq, not_lt] using hnc₁)
  have hbits_B : d₁.regs rBits = B := by rw [hI1.bits_eq, heq₁, List.take_length]; exact hbit_eq
  refine WP.of_execWithin hd₁ ?_
  wram_exec [hI1.base.rZero_eq, hbits_B]
  refine WP.name fun d₂ hd₂ => ?_
  have hf_logB : Fits w (Nat.log 2 B) := hfit_bits.of_le (Nat.log_le_self 2 B)
  obtain ⟨d₃, hd₃, hm₃, hlogB₃, hfr₃⟩ :=
    Cslib.Algorithms.WordRAM.NatLog.shiftLoop_exec (r := 16) (w := w) (n := B)
      (one := rOne) (rem := rA) (idx := rBits) (by decide) (by decide) (by decide)
      (x := d₂) (by omega) (by rw [hd₂]; wram_simp [hI1.base.rOne_eq])
      (by rw [hd₂]; wram_simp) (by rw [hd₂]; wram_simp) hfit_bits hf_logB
  refine WP.of_execWithin hd₃ ?_
  have h3_base := netBaseRegs_of_ne_rA_rBits hI1.base fun i hia hib => by
    rw [hfr₃ i hia hib, hd₂]; wram_simp [hia, hib]
  have hf_lw : Fits w (Nat.log 2 B + 1) := hfit_bits.of_le (by
    have h1 : Nat.log 2 B < B := Nat.log_lt_self 2 (by omega); omega)
  wram_exec [h3_base.rOne_eq, hlogB₃]
  have hr0 : d₀.regs rIdx = 0 := by rw [hd₀]; wram_simp
  exact ⟨by rw [hr0, Nat.sub_zero]; dsimp only [B, n, m, k] at *; omega,
    netBaseRegs_of_ne_rA_rBits h3_base fun i _ hib => by wram_simp [hib],
    by wram_simp; rfl, by wram_simp [hm₃, hd₂, hI1.mem_eq]⟩

/-- Postcondition of `computeLimbWidthCode`: preserves the base registers and memory below `fr`,
writes `(essentialFlowInstance adj ts v).limbWidth` into `rBits`, and leaves memory at or above
`fr + 2 * n + 2` zero. -/
structure ComputeLimbWidthPost (g v fr : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (x₀ y : Data 16) : Prop where
  /-- Base registers hold the graph layout parameters. -/
  base_regs : NetBaseRegs g v fr adj.length ts.length (edgeCount adj) y
  /-- Register `rBits` equals the instance limb width. -/
  regs_rBits_eq : y.regs rBits = (essentialFlowInstance adj ts v).limbWidth
  /-- Every memory cell below `fr` is unchanged. -/
  frame_below : ∀ a, a < fr → y.mem a = x₀.mem a
  /-- Every memory cell at or above `fr + 2 * n + 2` is `0`. -/
  zero_above : ∀ a, fr + 2 * adj.length + 2 ≤ a → y.mem a = 0

/-- Combined specification of `computeLimbWidthCode`: computes
`(essentialFlowInstance adj ts v).limbWidth` into `rBits` in `64 * n + 21 * m + 26 * k + 170`
instructions, touching only `[fr, fr + 2 * n + 2)`. -/
theorem computeLimbWidthCode_spec {g v fr w : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x₀ : Data 16} (hg : HoldsGraph x₀.mem g adj ts) (hval : GraphValid adj ts)
    (hv : v < adj.length)
    (hgr : x₀.regs rG = g) (hvr : x₀.regs rV = v) (hfrr : x₀.regs rFr = fr)
    (hle : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hzero : ∀ a, fr ≤ a → x₀.mem a = 0)
    (hfit_addr : Fits w (fr + 2 * adj.length + 2))
    (hfit_bits : Fits w (essentialFlowInstance adj ts v).bitLength) :
    ∃ y, ExecWithin w computeLimbWidthCode x₀ y
        (64 * adj.length + 21 * edgeCount adj + 26 * ts.length + 170) ∧
      ComputeLimbWidthPost g v fr adj ts x₀ y := by
  obtain ⟨d₁, hd₁, hb₁, hend₁, htab₁, hbel₁, habv₁⟩ :=
    buildLogTableCode_spec hg hgr hvr hfrr hle hzero hfit_addr
  obtain ⟨d₂, hd₂, hb₂, _, hbits₂, hmem₂⟩ :=
    initScalarBitsCode_spec hv hb₁ hend₁ htab₁ hfit_addr hfit_bits
  have htab₂ : HoldsLogTable d₂.mem fr adj.length := hmem₂ ▸ htab₁
  have hfit_split : Fits w (scalarBitsVal adj.length ts.length (edgeCount adj) v +
      splitLogSum adj.length) := hfit_bits.of_le (by
    rw [essentialFlowInstance_bitLength_eq adj ts hv]; dsimp only [scalarBitsVal]; omega)
  obtain ⟨d₃, hd₃, hb₃, hbits₃, hmem₃⟩ :=
    addSplitLogCode_spec hb₂ hbits₂ htab₂ hfit_addr hfit_split
  have hg₃ : HoldsGraph d₃.mem g adj ts :=
    hg.frame_below hle fun a ha => by rw [hmem₃, hmem₂]; exact hbel₁ a ha
  have htab₃ : HoldsLogTable d₃.mem fr adj.length := hmem₃ ▸ htab₂
  have hfit_graph : Fits w (scalarBitsVal adj.length ts.length (edgeCount adj) v +
      splitLogSum adj.length + graphEdgeLogSum adj) := hfit_bits.of_le (by
    rw [essentialFlowInstance_bitLength_eq adj ts hv]; dsimp only [scalarBitsVal]; omega)
  obtain ⟨d₄, hd₄, hb₄, hbits₄, hmem₄⟩ :=
    addGraphLogCode_spec hg₃ hval hb₃ hbits₃ htab₃ hle hfit_addr hfit_graph
  have hg₄ : HoldsGraph d₄.mem g adj ts := hmem₄ ▸ hg₃
  have htab₄ : HoldsLogTable d₄.mem fr adj.length := hmem₄ ▸ htab₃
  have hbit_eq : scalarBitsVal adj.length ts.length (edgeCount adj) v +
      splitLogSum adj.length + graphEdgeLogSum adj + termLogSum ts =
      (essentialFlowInstance adj ts v).bitLength := by
    rw [essentialFlowInstance_bitLength_eq adj ts hv]; dsimp only [scalarBitsVal]; omega
  obtain ⟨d₅, hd₅, hb₅, hbits₅, hmem₅⟩ :=
    finishLimbWidthCode_spec hg₄ hval hv hb₄ hbits₄ hbit_eq htab₄ hle hfit_addr hfit_bits
  exact ⟨d₅, (hd₁.seq (hd₂.seq (hd₃.seq (hd₄.seq hd₅)))).mono (by omega),
    ⟨hb₅, hbits₅,
      fun a ha => by rw [hmem₅, hmem₄, hmem₃, hmem₂]; exact hbel₁ a ha,
      fun a ha => by rw [hmem₅, hmem₄, hmem₃, hmem₂]; exact habv₁ a ha⟩⟩

end Papers.arxiv_2608_30945.RAM

end
