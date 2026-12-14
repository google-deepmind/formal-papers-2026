/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.SafeEdge.FillEss
public import Papers.arxiv_2608_30945.RAM.SafeEdge.ComputeCrt

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Papers.arxiv_2608_30945.Flow.EssentialSpec

/-!
# Essentiality tables and criticality costs on the word RAM

This file implements `Criticality`, which computes the essential-terminal `0/1` table for `G`,
the essential-terminal `0/1` table for each `G ∖ e_i` (`e_i ∈ E`), and the exact criticality-cost
table `crt_v(t) = S.criticalityCost E v t` (Proposition 5.9, third operation) by combining
`BuildIndexArrays`, `BuildCompactGraph`, `FillEssTable`, and `ComputeCrt`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SafeEdge

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib
open Papers.arxiv_2608_30945.RAM.Weighted

namespace Criticality

/-- Register count for `Criticality EC`: 22 caller registers plus disjoint banks for
`BuildIndexArrays` (16), `BuildCompactGraph` (24), `FillEssTable EC` (`27 + EC.regs`),
and `ComputeCrt` (14). -/
abbrev regs (EC : EssCallee) : ℕ := 103 + EC.regs

/-- Input: header address `st` of `HoldsState` (preserved). -/
abbrev rSt {EC : EssCallee} : Fin (regs EC) := ⟨0, by dsimp only [regs]; omega⟩
/-- Input: base address `eBase` of `HoldsPairs` for `E` (preserved). -/
abbrev rEBase {EC : EssCallee} : Fin (regs EC) := ⟨1, by dsimp only [regs]; omega⟩
/-- Input: `E.length` (preserved). -/
abbrev rELen {EC : EssCallee} : Fin (regs EC) := ⟨2, by dsimp only [regs]; omega⟩
/-- Input/output frontier address `fr`. -/
abbrev rFr {EC : EssCallee} : Fin (regs EC) := ⟨3, by dsimp only [regs]; omega⟩
/-- Output: `aliveIdx` base address. -/
abbrev rAliveIdx {EC : EssCallee} : Fin (regs EC) := ⟨4, by dsimp only [regs]; omega⟩
/-- Output: `termIdx` base address. -/
abbrev rTermIdx {EC : EssCallee} : Fin (regs EC) := ⟨5, by dsimp only [regs]; omega⟩
/-- Output: `nonterm` base address. -/
abbrev rNtBase {EC : EssCallee} : Fin (regs EC) := ⟨6, by dsimp only [regs]; omega⟩
/-- Output: `nonterm.length`. -/
abbrev rNtLen {EC : EssCallee} : Fin (regs EC) := ⟨7, by dsimp only [regs]; omega⟩
/-- Output: `essG` table base address. -/
abbrev rEssG {EC : EssCallee} : Fin (regs EC) := ⟨8, by dsimp only [regs]; omega⟩
/-- Output: `essDel` table base address. -/
abbrev rEssDel {EC : EssCallee} : Fin (regs EC) := ⟨9, by dsimp only [regs]; omega⟩
/-- Output: `crt` table base address. -/
abbrev rCrt {EC : EssCallee} : Fin (regs EC) := ⟨10, by dsimp only [regs]; omega⟩
/-- Vertex count `n = S.adj.length`. -/
abbrev rN {EC : EssCallee} : Fin (regs EC) := ⟨11, by dsimp only [regs]; omega⟩
/-- Terminal count `k = S.terminals.length`. -/
abbrev rK {EC : EssCallee} : Fin (regs EC) := ⟨12, by dsimp only [regs]; omega⟩
/-- `aliveBase st`. -/
abbrev rAlivePtr {EC : EssCallee} : Fin (regs EC) := ⟨13, by dsimp only [regs]; omega⟩
/-- Table size `cells = ntLen * k`. -/
abbrev rCells {EC : EssCallee} : Fin (regs EC) := ⟨14, by dsimp only [regs]; omega⟩
/-- Edge loop counter `i`. -/
abbrev rI {EC : EssCallee} : Fin (regs EC) := ⟨15, by dsimp only [regs]; omega⟩
/-- Current `essDel` slice pointer `essDel + i * cells`. -/
abbrev rSlicePtr {EC : EssCallee} : Fin (regs EC) := ⟨16, by dsimp only [regs]; omega⟩
/-- Current secondary-edge pointer `eBase + 2 * i`. -/
abbrev rEPtr {EC : EssCallee} : Fin (regs EC) := ⟨17, by dsimp only [regs]; omega⟩
/-- Constant `1`. -/
abbrev rOne {EC : EssCallee} : Fin (regs EC) := ⟨18, by dsimp only [regs]; omega⟩
/-- Constant `2`. -/
abbrev rTwo {EC : EssCallee} : Fin (regs EC) := ⟨19, by dsimp only [regs]; omega⟩
/-- Scratch / deleted arc tail `delA`. -/
abbrev rDelA {EC : EssCallee} : Fin (regs EC) := ⟨20, by dsimp only [regs]; omega⟩
/-- Scratch / deleted arc head `delB`. -/
abbrev rDelB {EC : EssCallee} : Fin (regs EC) := ⟨21, by dsimp only [regs]; omega⟩

/-- Register bank for `BuildIndexArrays` (`22 .. 37`). -/
@[expose] def iaBank (EC : EssCallee) (j : Fin 16) : Fin (regs EC) :=
  ⟨22 + j.val, by dsimp only [regs]; omega⟩
/-- Register bank for `BuildCompactGraph` (`38 .. 61`). -/
@[expose] def cgBank (EC : EssCallee) (j : Fin 24) : Fin (regs EC) :=
  ⟨38 + j.val, by dsimp only [regs]; omega⟩
/-- Register bank for `FillEssTable EC` (`62 .. 88 + EC.regs`). -/
@[expose] def feBank (EC : EssCallee) (j : Fin (FillEssTable.regs EC)) : Fin (regs EC) :=
  ⟨62 + j.val, by dsimp only [regs, FillEssTable.regs]; omega⟩
/-- Register bank for `ComputeCrt` (`89 + EC.regs .. 102 + EC.regs`). -/
@[expose] def ccBank (EC : EssCallee) (j : Fin 14) : Fin (regs EC) :=
  ⟨89 + EC.regs + j.val, by dsimp only [regs]; omega⟩

/-- `iaBank EC` is injective. -/
private theorem iaBank_inj (EC : EssCallee) : (iaBank EC).Injective :=
  fun _ _ h => Fin.ext (by simp only [iaBank, Fin.mk.injEq] at h; omega)

/-- `cgBank EC` is injective. -/
private theorem cgBank_inj (EC : EssCallee) : (cgBank EC).Injective :=
  fun _ _ h => Fin.ext (by simp only [cgBank, Fin.mk.injEq] at h; omega)

/-- `feBank EC` is injective. -/
private theorem feBank_inj (EC : EssCallee) : (feBank EC).Injective :=
  fun _ _ h => Fin.ext (by simp only [feBank, Fin.mk.injEq] at h; omega)

/-- `ccBank EC` is injective. -/
private theorem ccBank_inj (EC : EssCallee) : (ccBank EC).Injective :=
  fun _ _ h => Fin.ext (by simp only [ccBank, Fin.mk.injEq] at h; omega)

/-- Edge loop body: build `G ∖ E[i]` and fill slice `i` of `essDel`. -/
@[expose] def edgeBody (EC : EssCallee) : Code .standard (regs EC) :=
  let cgSt := cgBank EC BuildCompactGraph.rSt
  let cgAi := cgBank EC BuildCompactGraph.rAliveIdx
  let cgDa := cgBank EC BuildCompactGraph.rDelA
  let cgDb := cgBank EC BuildCompactGraph.rDelB
  let cgFr := cgBank EC BuildCompactGraph.rFr
  let cgG := cgBank EC BuildCompactGraph.rG
  let feG := feBank EC FillEssTable.rG
  let feAp := feBank EC FillEssTable.rAlivePtr
  let feAi := feBank EC FillEssTable.rAliveIdx
  let feTi := feBank EC FillEssTable.rTermIdx
  let feNtb := feBank EC FillEssTable.rNtBase
  let feNtl := feBank EC FillEssTable.rNtLen
  let feK := feBank EC FillEssTable.rK
  let feDst := feBank EC FillEssTable.rDst
  let feFr := feBank EC FillEssTable.rFr
  ram[
    rDelA ← *rEPtr;
    rDelB ← rEPtr + rOne;
    rDelB ← *rDelB;
    cgSt ← rSt;
    cgAi ← rAliveIdx;
    cgDa ← rDelA;
    cgDb ← rDelB;
    cgFr ← rFr;
    ⟪BuildCompactGraph.program.rename (cgBank EC)⟫;
    rFr ← cgFr;
    feG ← cgG;
    feAp ← rAlivePtr;
    feAi ← rAliveIdx;
    feTi ← rTermIdx;
    feNtb ← rNtBase;
    feNtl ← rNtLen;
    feK ← rK;
    feDst ← rSlicePtr;
    feFr ← rFr;
    ⟪(FillEssTable.program EC).rename (feBank EC)⟫;
    rFr ← feFr;
    rSlicePtr ← rSlicePtr + rCells;
    rEPtr ← rEPtr + rTwo;
    rI ← rI + rOne ]

/-- Allocation phase of `Criticality`: builds index arrays, loads header fields, and
reserves zeroed `essG`, `essDel`, and `crt` tables. -/
@[expose] def allocCode (EC : EssCallee) : Code .standard (regs EC) :=
  let iaSt := iaBank EC BuildIndexArrays.rSt
  let iaFr := iaBank EC BuildIndexArrays.rFr
  let iaAi := iaBank EC BuildIndexArrays.rAliveIdx
  let iaTi := iaBank EC BuildIndexArrays.rTermIdx
  let iaNtb := iaBank EC BuildIndexArrays.rNtBase
  let iaNtl := iaBank EC BuildIndexArrays.rNtLen
  ram[
    iaSt ← rSt;
    iaFr ← rFr;
    ⟪BuildIndexArrays.program.rename (iaBank EC)⟫;
    rAliveIdx ← iaAi;
    rTermIdx ← iaTi;
    rNtBase ← iaNtb;
    rNtLen ← iaNtl;
    rFr ← iaFr;
    rOne ← #1;
    rTwo ← #2;
    rN ← *rSt;
    rDelA ← #3;
    rDelA ← rSt + rDelA;
    rAlivePtr ← *rDelA;
    rDelA ← #5;
    rDelA ← rSt + rDelA;
    rK ← *rDelA;
    rCells ← rNtLen * rK;
    rEssG ← rFr;
    rEssDel ← rEssG + rCells;
    rDelA ← rELen * rCells;
    rCrt ← rEssDel + rDelA;
    rFr ← rCrt + rCells ]

/-- Graph-`G` phase of `Criticality`: builds compacted `G`, fills `essG`, and initializes
the edge-loop registers. -/
@[expose] def graphGCode (EC : EssCallee) : Code .standard (regs EC) :=
  let cgSt := cgBank EC BuildCompactGraph.rSt
  let cgAi := cgBank EC BuildCompactGraph.rAliveIdx
  let cgDa := cgBank EC BuildCompactGraph.rDelA
  let cgDb := cgBank EC BuildCompactGraph.rDelB
  let cgFr := cgBank EC BuildCompactGraph.rFr
  let cgG := cgBank EC BuildCompactGraph.rG
  let feG := feBank EC FillEssTable.rG
  let feAp := feBank EC FillEssTable.rAlivePtr
  let feAi := feBank EC FillEssTable.rAliveIdx
  let feTi := feBank EC FillEssTable.rTermIdx
  let feNtb := feBank EC FillEssTable.rNtBase
  let feNtl := feBank EC FillEssTable.rNtLen
  let feK := feBank EC FillEssTable.rK
  let feDst := feBank EC FillEssTable.rDst
  let feFr := feBank EC FillEssTable.rFr
  ram[
    cgSt ← rSt;
    cgAi ← rAliveIdx;
    cgDa ← rN;
    cgDb ← #0;
    cgFr ← rFr;
    ⟪BuildCompactGraph.program.rename (cgBank EC)⟫;
    rFr ← cgFr;
    feG ← cgG;
    feAp ← rAlivePtr;
    feAi ← rAliveIdx;
    feTi ← rTermIdx;
    feNtb ← rNtBase;
    feNtl ← rNtLen;
    feK ← rK;
    feDst ← rEssG;
    feFr ← rFr;
    ⟪(FillEssTable.program EC).rename (feBank EC)⟫;
    rFr ← feFr;
    rI ← #0;
    rSlicePtr ← rEssDel;
    rEPtr ← rEBase ]

/-- Full routine `Criticality.program EC`: builds index arrays, allocates zeroed `essG`,
`essDel`, `crt`, fills `essG` for `G`, fills `essDel` for every `G ∖ e_i`, and computes `crt`. -/
@[expose] def program (EC : EssCallee) : Code .standard (regs EC) :=
  let ccELen := ccBank EC ComputeCrt.rELen
  let ccCells := ccBank EC ComputeCrt.rCells
  let ccEssG := ccBank EC ComputeCrt.rEssG
  let ccEssDel := ccBank EC ComputeCrt.rEssDel
  let ccCrt := ccBank EC ComputeCrt.rCrt
  ram[
    ⟪allocCode EC⟫;
    ⟪graphGCode EC⟫;
    while rI < rELen do [ ⟪edgeBody EC⟫ ];
    ccELen ← rELen;
    ccCells ← rCells;
    ccEssG ← rEssG;
    ccEssDel ← rEssDel;
    ccCrt ← rCrt;
    ⟪ComputeCrt.program.rename (ccBank EC)⟫ ]

/-- `Criticality.program EC` is `rand`-free whenever `EC` is `rand`-free. -/
theorem isRandFree {EC : EssCallee} (hEC : EC.code.IsRandFree) :
    (program EC).IsRandFree := by
  unfold program allocCode graphGCode edgeBody
  refine ⟨⟨trivial, trivial, isRandFree_rename BuildIndexArrays.isRandFree, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial, trivial, isRandFree_rename BuildCompactGraph.isRandFree,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      isRandFree_rename (FillEssTable.isRandFree hEC), trivial, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      isRandFree_rename BuildCompactGraph.isRandFree, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, isRandFree_rename (FillEssTable.isRandFree hEC),
      trivial, trivial, trivial, trivial⟩,
    trivial, trivial, trivial, trivial, trivial, isRandFree_rename ComputeCrt.isRandFree⟩

/-- Postcondition of `Criticality.program EC`: holds the non-terminal list, index arrays,
essentiality tables for `G` and every `G ∖ e_i`, and exact criticality costs
`S.criticalityCost E`, while preserving `HoldsState` and `ZeroAbove`. -/
structure Spec (EC : EssCallee) (x y : Data (regs EC)) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) : Prop where
  /-- `rSt` is preserved. -/
  st_eq : y.regs rSt = x.regs rSt
  /-- `rEBase` is preserved. -/
  eBase_eq : y.regs rEBase = x.regs rEBase
  /-- `rELen` is preserved. -/
  eLen_eq : y.regs rELen = E.length
  /-- `rAliveIdx` points to `f₀`. -/
  alive_idx_eq : y.regs rAliveIdx = x.regs rFr
  /-- `rTermIdx` points to `f₀ + n`. -/
  term_idx_eq : y.regs rTermIdx = x.regs rFr + S.adj.length
  /-- `rNtBase` points to `f₀ + 2 * n`. -/
  nt_base_eq : y.regs rNtBase = x.regs rFr + 2 * S.adj.length
  /-- `rNtLen` holds `S.nonterminals.length`. -/
  nt_len_eq : y.regs rNtLen = S.nonterminals.length
  /-- `rEssG` points to `f₀ + 2 * n + ntLen`. -/
  essG_eq : y.regs rEssG = x.regs rFr + 2 * S.adj.length + S.nonterminals.length
  /-- `rEssDel` follows `essG`. -/
  essDel_eq : y.regs rEssDel =
    y.regs rEssG + S.nonterminals.length * S.terminals.length
  /-- `rCrt` follows `essDel`. -/
  crt_eq : y.regs rCrt =
    y.regs rEssDel + E.length * (S.nonterminals.length * S.terminals.length)
  /-- `crt` lies below the final frontier. -/
  crt_le_fr : y.regs rCrt + S.nonterminals.length * S.terminals.length ≤ y.regs rFr
  /-- Final frontier does not exceed `f₀ + critMemBound EC S E`. -/
  fr_le : y.regs rFr ≤ x.regs rFr + critMemBound EC S E
  /-- `nonterm` holds `S.nonterminals`. -/
  nonterms : Block.HoldsList (y.regs rNtBase) S.nonterminals y.mem
  /-- `essG` holds the essentiality table of `G`. -/
  holds_essG : HoldsEssTable y.mem (y.regs rEssG) S.nonterminals S.terminals
    (fun v t => Algorithm.isEssential S.adj S.terminals t v)
  /-- `essDel` holds the essentiality tables of every `G ∖ e_i`. -/
  holds_essDel : HoldsEssDelTable y.mem (y.regs rEssDel) E S.nonterminals S.terminals
    (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v)
  /-- `crt` holds `S.criticalityCost E` exactly. -/
  crt : HoldsCrtTable y.mem (y.regs rCrt) S.nonterminals S.terminals (S.criticalityCost E)
  /-- Memory outside `[f₀, fr')` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs rFr) (y.regs rFr)
  /-- Memory at or above `fr'` is zero. -/
  zero : ZeroAbove y.mem (y.regs rFr)

/-- Fixed caller registers preserved across `graphGCode` and every iteration of `edgeBody`. -/
private structure FixedRegs (EC : EssCallee) (st eBase f₀ : ℕ) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) (s : Data (regs EC)) : Prop where
  st_eq : s.regs rSt = st
  eBase_eq : s.regs rEBase = eBase
  eLen_eq : s.regs rELen = E.length
  alive_idx_eq : s.regs rAliveIdx = f₀
  term_idx_eq : s.regs rTermIdx = f₀ + S.adj.length
  nt_base_eq : s.regs rNtBase = f₀ + 2 * S.adj.length
  nt_len_eq : s.regs rNtLen = S.nonterminals.length
  essG_eq : s.regs rEssG = f₀ + 2 * S.adj.length + S.nonterminals.length
  essDel_eq : s.regs rEssDel =
    f₀ + 2 * S.adj.length + S.nonterminals.length + S.nonterminals.length * S.terminals.length
  crt_eq : s.regs rCrt =
    f₀ + 2 * S.adj.length + S.nonterminals.length +
      (E.length + 1) * (S.nonterminals.length * S.terminals.length)
  n_eq : s.regs rN = S.adj.length
  k_eq : s.regs rK = S.terminals.length
  alive_ptr_eq : s.regs rAlivePtr = aliveBase st
  cells_eq : s.regs rCells = S.nonterminals.length * S.terminals.length
  one_eq : s.regs rOne = 1
  two_eq : s.regs rTwo = 2

/-- Preserves `FixedRegs` whenever caller registers `< 20` other than `rFr, rI, rSlicePtr, rEPtr`
are unchanged. -/
private theorem FixedRegs.of_eq {EC : EssCallee} {st eBase f₀ : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {s s' : Data (regs EC)}
    (h : FixedRegs EC st eBase f₀ S E s)
    (heq : ∀ r : Fin (regs EC), r.val < 20 → r.val ≠ 3 → r.val ≠ 15 → r.val ≠ 16 → r.val ≠ 17 →
      s'.regs r = s.regs r) :
    FixedRegs EC st eBase f₀ S E s' := by
  have e (r : Fin (regs EC)) (h0 : r.val < 20 := by dsimp only; decide)
      (h3 : r.val ≠ 3 := by dsimp only; decide) (h15 : r.val ≠ 15 := by dsimp only; decide)
      (h16 : r.val ≠ 16 := by dsimp only; decide) (h17 : r.val ≠ 17 := by dsimp only; decide) :=
    heq r h0 h3 h15 h16 h17
  exact ⟨(e rSt).trans h.st_eq, (e rEBase).trans h.eBase_eq, (e rELen).trans h.eLen_eq,
    (e rAliveIdx).trans h.alive_idx_eq, (e rTermIdx).trans h.term_idx_eq,
    (e rNtBase).trans h.nt_base_eq, (e rNtLen).trans h.nt_len_eq, (e rEssG).trans h.essG_eq,
    (e rEssDel).trans h.essDel_eq, (e rCrt).trans h.crt_eq, (e rN).trans h.n_eq,
    (e rK).trans h.k_eq, (e rAlivePtr).trans h.alive_ptr_eq, (e rCells).trans h.cells_eq,
    (e rOne).trans h.one_eq, (e rTwo).trans h.two_eq⟩

/-- Base memory invariants below `f₁ = f₀ + 2 * n + ntLen`: index arrays, nonterminals, and
preservation below `f₀`. -/
private structure BaseMem (f₀ : ℕ) (S : Algorithm.GLWState) (m₀ mem : ℕ → ℕ) : Prop where
  alive_idx_vals : ∀ v ∈ S.alive, mem (f₀ + v) = S.alive.idxOf v
  term_idx_vals : ∀ t ∈ S.terminals, mem (f₀ + S.adj.length + t) = S.terminals.idxOf t
  nonterms : Block.HoldsList (f₀ + 2 * S.adj.length) S.nonterminals mem
  mem_below : ∀ a < f₀, mem a = m₀ a

/-- Preserves `BaseMem` whenever memory below `f₀ + 2 * S.adj.length + S.nonterminals.length` is
unchanged. -/
private theorem BaseMem.frame {f₀ : ℕ} {S : Algorithm.GLWState} {m₀ mem mem' : ℕ → ℕ}
    (hwf : StateWellFormed S) (h : BaseMem f₀ S m₀ mem)
    (heq : ∀ p < f₀ + 2 * S.adj.length + S.nonterminals.length, mem' p = mem p) :
    BaseMem f₀ S m₀ mem' where
  alive_idx_vals v hv :=
    (heq _ (by have := hwf.alive_lt v hv; omega)).trans (h.alive_idx_vals v hv)
  term_idx_vals t ht :=
    (heq _ (by have := hwf.terminals_lt t ht; omega)).trans (h.term_idx_vals t ht)
  nonterms := h.nonterms.frame fun p _ hp => heq p (by omega)
  mem_below a ha := (heq a (by omega)).trans (h.mem_below a ha)

/-- Loop invariant across secondary edges `0..i` when filling `essDel` tables for `G \ e_j`. -/
private structure EdgeLoopInv (EC : EssCallee) (st eBase f₀ : ℕ) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) (m₀ : ℕ → ℕ) (i : ℕ) (s : Data (regs EC)) : Prop where
  fixed : FixedRegs EC st eBase f₀ S E s
  base_mem : BaseMem f₀ S m₀ s.mem
  i_eq : s.regs rI = i
  slice_eq : s.regs rSlicePtr =
    f₀ + 2 * S.adj.length + S.nonterminals.length +
      (i + 1) * (S.nonterminals.length * S.terminals.length)
  ePtr_eq : s.regs rEPtr = eBase + 2 * i
  fr_ge : f₀ + 2 * S.adj.length + S.nonterminals.length +
      (E.length + 2) * (S.nonterminals.length * S.terminals.length) ≤ s.regs rFr
  fr_le : s.regs rFr ≤
    f₀ + 2 * S.adj.length + S.nonterminals.length +
      (E.length + 2) * (S.nonterminals.length * S.terminals.length) +
      (i + 1) * graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj) +
      essGraphMem EC S.adj S.alive S.terminals S.nonterminals +
      ((E.take i).map fun e => essGraphMem EC (Algorithm.deleteArc S.adj e.1 e.2)
        S.alive S.terminals S.nonterminals).sum
  holds_essG : HoldsEssTable s.mem (f₀ + 2 * S.adj.length + S.nonterminals.length)
    S.nonterminals S.terminals (fun v t => Algorithm.isEssential S.adj S.terminals t v)
  holds_essDel : ∀ j, j < i → (hj : j < E.length) →
    HoldsEssTable s.mem
      (f₀ + 2 * S.adj.length + S.nonterminals.length +
        (j + 1) * (S.nonterminals.length * S.terminals.length))
      S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential (Algorithm.deleteArc S.adj E[j].1 E[j].2) S.terminals t v)
  zero_rem : ∀ a,
    f₀ + 2 * S.adj.length + S.nonterminals.length +
      (i + 1) * (S.nonterminals.length * S.terminals.length) ≤ a →
    a < f₀ + 2 * S.adj.length + S.nonterminals.length +
      (E.length + 2) * (S.nonterminals.length * S.terminals.length) →
    s.mem a = 0
  zero_above : ZeroAbove s.mem (s.regs rFr)

/-- Summing `f x + c` over `l` splits into `(l.map f).sum + c * l.length`. -/
private theorem sum_map_add_const {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => f x + c).sum = (l.map f).sum + l.length * c := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Helper unpacking the 5 `BuildCompactGraph` arguments written into `cgBank EC`. -/
private structure CGArgs (EC : EssCallee) (a : Data (regs EC))
    (st ai da db fr : ℕ) : Prop where
  rSt_eq : (a.comap (cgBank EC)).regs BuildCompactGraph.rSt = st
  rAi_eq : (a.comap (cgBank EC)).regs BuildCompactGraph.rAliveIdx = ai
  rDa_eq : (a.comap (cgBank EC)).regs BuildCompactGraph.rDelA = da
  rDb_eq : (a.comap (cgBank EC)).regs BuildCompactGraph.rDelB = db
  rFr_eq : (a.comap (cgBank EC)).regs BuildCompactGraph.rFr = fr

/-- Extracts the 5 input registers copied into `cgBank EC` before invoking `BuildCompactGraph`. -/
private theorem cgArgs_of_set {EC : EssCallee} (s : Data (regs EC)) (st ai da db fr : ℕ) :
    CGArgs EC (((((s.set (cgBank EC BuildCompactGraph.rSt) st).set
      (cgBank EC BuildCompactGraph.rAliveIdx) ai).set
      (cgBank EC BuildCompactGraph.rDelA) da).set
      (cgBank EC BuildCompactGraph.rDelB) db).set
      (cgBank EC BuildCompactGraph.rFr) fr) st ai da db fr := by
  have h := cgBank_inj EC
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [Data.comap_set h]; wram_simp)

/-- Helper unpacking the 9 `FillEssTable` arguments written into `feBank EC`. -/
private structure FEArgs (EC : EssCallee) (c : Data (regs EC))
    (g ap ai ti ntb ntl k dst fr : ℕ) : Prop where
  rG_eq : (c.comap (feBank EC)).regs FillEssTable.rG = g
  rAp_eq : (c.comap (feBank EC)).regs FillEssTable.rAlivePtr = ap
  rAi_eq : (c.comap (feBank EC)).regs FillEssTable.rAliveIdx = ai
  rTi_eq : (c.comap (feBank EC)).regs FillEssTable.rTermIdx = ti
  rNtb_eq : (c.comap (feBank EC)).regs FillEssTable.rNtBase = ntb
  rNtl_eq : (c.comap (feBank EC)).regs FillEssTable.rNtLen = ntl
  rK_eq : (c.comap (feBank EC)).regs FillEssTable.rK = k
  rDst_eq : (c.comap (feBank EC)).regs FillEssTable.rDst = dst
  rFr_eq : (c.comap (feBank EC)).regs FillEssTable.rFr = fr

/-- Setting register `j` preserves register `i` whenever `i.val < j.val`. -/
private theorem set_regs_ne_of_lt {r : ℕ} {s : Data r} {i j : Fin r} {v : ℕ}
    (h : j.val < i.val) : (s.set i v).regs j = s.regs j :=
  Function.update_of_ne (Fin.ne_of_val_ne (by omega)) _ _

/-- Extracts the input registers copied into `feBank EC` before invoking `FillEssTable`. -/
private theorem feArgs_of_set {EC : EssCallee} (b : Data (regs EC))
    (g ap ai ti ntb ntl k dst fr : ℕ) :
    FEArgs EC ((((((((((b.set rFr fr).set
      (feBank EC FillEssTable.rG) g).set
      (feBank EC FillEssTable.rAlivePtr) ap).set
      (feBank EC FillEssTable.rAliveIdx) ai).set
      (feBank EC FillEssTable.rTermIdx) ti).set
      (feBank EC FillEssTable.rNtBase) ntb).set
      (feBank EC FillEssTable.rNtLen) ntl).set
      (feBank EC FillEssTable.rK) k).set
      (feBank EC FillEssTable.rDst) dst).set
      (feBank EC FillEssTable.rFr) fr) g ap ai ti ntb ntl k dst fr := by
  have h := feBank_inj EC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Data.comap_set h]
     repeat rw [set_regs_ne_of_lt (by
       dsimp only [FillEssTable.rG, FillEssTable.rAlivePtr, FillEssTable.rAliveIdx,
         FillEssTable.rTermIdx, FillEssTable.rNtBase, FillEssTable.rNtLen,
         FillEssTable.rK, FillEssTable.rDst, FillEssTable.rFr]
       decide)]
     simp only [Data.set, Function.update_self])

/-- Helper unpacking the 5 `ComputeCrt` arguments written into `ccBank EC`. -/
private structure CCArgs (EC : EssCallee) (p : Data (regs EC))
    (eLen cells essG essDel crt : ℕ) : Prop where
  rELen_eq : (p.comap (ccBank EC)).regs ComputeCrt.rELen = eLen
  rCells_eq : (p.comap (ccBank EC)).regs ComputeCrt.rCells = cells
  rEssG_eq : (p.comap (ccBank EC)).regs ComputeCrt.rEssG = essG
  rEssDel_eq : (p.comap (ccBank EC)).regs ComputeCrt.rEssDel = essDel
  rCrt_eq : (p.comap (ccBank EC)).regs ComputeCrt.rCrt = crt

/-- Extracts the input registers copied into `ccBank EC` before invoking `ComputeCrt`. -/
private theorem ccArgs_of_set {EC : EssCallee} (v : Data (regs EC))
    (eLen cells essG essDel crt : ℕ) :
    CCArgs EC (((((v.set (ccBank EC ComputeCrt.rELen) eLen).set
      (ccBank EC ComputeCrt.rCells) cells).set
      (ccBank EC ComputeCrt.rEssG) essG).set
      (ccBank EC ComputeCrt.rEssDel) essDel).set
      (ccBank EC ComputeCrt.rCrt) crt) eLen cells essG essDel crt := by
  have h := ccBank_inj EC
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [Data.comap_set h]; wram_simp)

/-- Shared helper: executes `BuildCompactGraph.program.rename (cgBank EC)` from a staged state. -/
private theorem run_compactGraph {EC : EssCallee} {w st ℓ capE f₀ delA delB fr : ℕ}
    {S : Algorithm.GLWState} {m₀ : ℕ → ℕ} {a : Data (regs EC)}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hS : HoldsState m₀ st ℓ capE f₀ S) (hbm : BaseMem f₀ S m₀ a.mem)
    (hfr_ge : f₀ + S.adj.length ≤ fr) (hzero : ZeroAbove a.mem fr)
    (hcg : CGArgs EC a st f₀ delA delB fr)
    (hfit_cg : Fits w
      (fr + graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj))) :
    ∃ b, ExecWithin w (BuildCompactGraph.program.rename (cgBank EC)) a b
        (11 * S.terminals.length + 13 * S.alive.length + 20 * Algorithm.numEdges S.adj + 45) ∧
      ∃ y_cg, b.comap (cgBank EC) = y_cg ∧
        (∀ r, (∀ j, cgBank EC j ≠ r) → b.regs r = a.regs r) ∧
        BuildCompactGraph.Spec (a.comap (cgBank EC)) y_cg S delA delB := by
  have ha_S : HoldsState (a.comap (cgBank EC)).mem st ℓ capE fr S := by
    rw [Data.comap_mem]
    exact hS.frame_above_fr hwf (by omega) hbm.mem_below hzero
  obtain ⟨y_cg, he_cg, hspec_cg⟩ :=
    BuildCompactGraph.exec (a.comap (cgBank EC)) hwf hV (by rw [hcg.rFr_eq]; exact ha_S)
      (by rw [Data.comap_mem]; exact hbm.alive_idx_vals) (by rw [hcg.rFr_eq]; omega)
      hcg.rSt_eq hcg.rAi_eq hcg.rDa_eq hcg.rDb_eq (by rw [hcg.rFr_eq]; exact hfit_cg)
  obtain ⟨b, hb_exec, hb_eq, hreg_b⟩ :=
    ExecWithin.rename_post (cgBank_inj EC) (Q := fun y => y = y_cg) ⟨y_cg, he_cg, rfl⟩
  exact ⟨b, hb_exec, y_cg, hb_eq, hreg_b, hspec_cg⟩

/-- Shared helper: executes `(FillEssTable.program EC).rename (feBank EC)` from a staged state. -/
private theorem run_fillEssTable {EC : EssCallee} {w st ℓ capE f₀ gBase dst fr : ℕ}
    {S : Algorithm.GLWState} {adj' : List (List ℕ)} {m₀ : ℕ → ℕ} {c : Data (regs EC)}
    (hEC : EssCalleeSpec EC) (hw : 2 ≤ w)
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hLive : IsLiveAdj adj' S.alive) (hLen : adj'.length = S.adj.length)
    (hTerm : ∀ t ∈ S.terminals, adj'.getD t [] = [])
    (hS : HoldsState m₀ st ℓ capE f₀ S) (hbm : BaseMem f₀ S m₀ c.mem)
    (hGraph : HoldsGraph c.mem gBase (compactAdj adj' S.alive)
      (compactTerminals S.alive S.terminals))
    (hZero_dst : ∀ p, dst ≤ p → p < dst + S.nonterminals.length * S.terminals.length → c.mem p = 0)
    (hZero_fr : ZeroAbove c.mem fr)
    (hf1_le_dst : f₀ + 2 * S.adj.length + S.nonterminals.length ≤ dst)
    (hdst_le_g : dst + S.nonterminals.length * S.terminals.length ≤ gBase)
    (hfr_eq : fr = gBase + graphSize S.alive.length S.terminals.length
      (edgeCount (compactAdj adj' S.alive)))
    (hc_fe : FEArgs EC c gBase (aliveBase st) f₀ (f₀ + S.adj.length) (f₀ + 2 * S.adj.length)
      S.nonterminals.length S.terminals.length dst fr)
    (hc_fit : Fits w (fr + essGraphMem EC adj' S.alive S.terminals S.nonterminals)) :
    ∃ d, ExecWithin w ((FillEssTable.program EC).rename (feBank EC)) c d
        (essGraphTime EC adj' S.alive S.terminals S.nonterminals +
          (11 * S.terminals.length + 22) * S.nonterminals.length + 5) ∧
      ∃ y_fe, d.comap (feBank EC) = y_fe ∧
        (∀ r, (∀ j, feBank EC j ≠ r) → d.regs r = c.regs r) ∧
        FillEssTable.Spec EC (c.comap (feBank EC)) y_fe S adj' := by
  have hse := hS.state_end_le
  have hal_le := hwf.alive_length_le
  obtain ⟨y_fe, he_fe, hspec_fe⟩ :=
    FillEssTable.exec (c.comap (feBank EC)) hEC hw hwf hV hLive hLen hTerm
      (by rw [Data.comap_mem]; exact hGraph)
      (by rw [Data.comap_mem]
          exact hS.alive.frame fun p _ hp =>
            hbm.mem_below p (by unfold aliveBase stateEnd at *; omega))
      (by rw [Data.comap_mem]; exact hbm.alive_idx_vals)
      (by rw [Data.comap_mem]; exact hbm.term_idx_vals)
      (by rw [Data.comap_mem]; exact hbm.nonterms)
      (fun p hp1 hp2 => by rw [Data.comap_mem]; exact hZero_dst p hp1 hp2)
      (by rw [Data.comap_mem, hc_fe.rFr_eq]; exact hZero_fr)
      (by unfold aliveBase stateEnd at *; omega)
      (by omega) (by omega) (by omega) hdst_le_g
      (by rw [hc_fe.rFr_eq, hfr_eq])
      hc_fe.rG_eq hc_fe.rAp_eq hc_fe.rAi_eq hc_fe.rTi_eq hc_fe.rNtb_eq hc_fe.rNtl_eq
      hc_fe.rK_eq hc_fe.rDst_eq (by rw [hc_fe.rFr_eq]; exact hc_fit)
  obtain ⟨d, hd_exec, hd_eq, hreg_d⟩ :=
    ExecWithin.rename_post (feBank_inj EC) (Q := fun y => y = y_fe) ⟨y_fe, he_fe, rfl⟩
  exact ⟨d, hd_exec, y_fe, hd_eq, hreg_d, hspec_fe⟩

/-- Helper: preserves caller registers `< 20` (except `rFr`) across `feArgs_of_set` and a
`FillEssTable` call in `feBank EC`. -/
private theorem caller_eq_after_fe {EC : EssCallee} {s b c d : Data (regs EC)}
    {g ap ai ti ntb ntl k dst fr : ℕ}
    (hb_caller : ∀ r : Fin (regs EC), r.val < 20 → b.regs r = s.regs r)
    (hc : c = ((((((((((b.set rFr fr).set (feBank EC FillEssTable.rG) g).set
      (feBank EC FillEssTable.rAlivePtr) ap).set (feBank EC FillEssTable.rAliveIdx) ai).set
      (feBank EC FillEssTable.rTermIdx) ti).set (feBank EC FillEssTable.rNtBase) ntb).set
      (feBank EC FillEssTable.rNtLen) ntl).set (feBank EC FillEssTable.rK) k).set
      (feBank EC FillEssTable.rDst) dst).set (feBank EC FillEssTable.rFr) fr))
    (hreg_d : ∀ r, (∀ j, feBank EC j ≠ r) → d.regs r = c.regs r) :
    ∀ r : Fin (regs EC), r.val < 20 → r.val ≠ 3 → d.regs r = s.regs r := by
  intro r hr hne3
  rw [hreg_d r (fun j h => by have := congrArg Fin.val h; simp only [feBank] at this; omega), hc]
  have hne : ∀ j : Fin (FillEssTable.regs EC), r ≠ feBank EC j := fun j h => by
    have := congrArg Fin.val h; simp only [feBank] at this; omega
  simp only [Data.set, Function.update_of_ne (hne _),
    Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [rFr]; exact hne3) : r ≠ rFr)]
  exact hb_caller r hr

/-- Helper: runs `FillEssTable` on `G ∖ E[i]` inside `edgeBody_step`. -/
private theorem edgeBody_fe_call {EC : EssCallee} {w st ℓ capE eBase f₀ i fr_cg : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ} {s b c : Data (regs EC)}
    (hEC : EssCalleeSpec EC) (hw : 2 ≤ w) (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hS : HoldsState m₀ st ℓ capE f₀ S) (hfit : Fits w (f₀ + critMemBound EC S E))
    (hs : EdgeLoopInv EC st eBase f₀ S E m₀ i s) (hi : i < E.length)
    (hGraph : HoldsGraph b.mem (s.regs rFr)
      (compactAdj (Algorithm.deleteArc S.adj E[i].1 E[i].2) S.alive)
      (compactTerminals S.alive S.terminals))
    (hZero_b : ZeroAbove b.mem fr_cg) (hc_mem : c.mem = b.mem)
    (hb_fr : fr_cg = s.regs rFr + graphSize S.alive.length S.terminals.length
      (edgeCount (compactAdj (Algorithm.deleteArc S.adj E[i].1 E[i].2) S.alive)))
    (hb_lt_sfr : ∀ p < s.regs rFr, b.mem p = s.mem p)
    (hc_fe : FEArgs EC c (s.regs rFr) (aliveBase st) f₀ (f₀ + S.adj.length)
      (f₀ + 2 * S.adj.length) S.nonterminals.length S.terminals.length
      (f₀ + 2 * S.adj.length + S.nonterminals.length +
        (i + 1) * (S.nonterminals.length * S.terminals.length)) fr_cg) :
    ∃ d, ExecWithin w ((FillEssTable.program EC).rename (feBank EC)) c d
        (essGraphTime EC (Algorithm.deleteArc S.adj E[i].1 E[i].2)
          S.alive S.terminals S.nonterminals +
          (11 * S.terminals.length + 22) * S.nonterminals.length + 5) ∧
      ∃ y_fe, d.comap (feBank EC) = y_fe ∧
        (∀ r, (∀ j, feBank EC j ≠ r) → d.regs r = c.regs r) ∧
        FillEssTable.Spec EC (c.comap (feBank EC)) y_fe S
          (Algorithm.deleteArc S.adj E[i].1 E[i].2) := by
  set adj' := Algorithm.deleteArc S.adj E[i].1 E[i].2
  set cells := S.nonterminals.length * S.terminals.length
  set gSize := graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj)
  set f₁ := f₀ + 2 * S.adj.length + S.nonterminals.length; set f₂ := f₁ + (E.length + 2) * cells
  have hs_fr_ge : f₂ ≤ s.regs rFr := hs.fr_ge
  have hslice_hi : f₁ + (i + 1) * cells + cells ≤ f₂ := by
    have h1 : (i + 2) * cells ≤ (E.length + 2) * cells := Nat.mul_le_mul_right cells (by omega)
    rw [show i + 2 = (i + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul] at h1; omega
  have hc_fit : Fits w (fr_cg + essGraphMem EC adj' S.alive S.terminals S.nonterminals) := by
    have hcm_le : edgeCount (compactAdj adj' S.alive) ≤ Algorithm.numEdges S.adj := by
      rw [edgeCount_compactAdj (hV.isLiveAdj.deleteArc E[i].1 E[i].2) hwf.alive_nodup
        (fun u hu => by rw [Algorithm.length_deleteArc]; exact hwf.alive_lt u hu)]
      exact numEdges_deleteArc_le S.adj E[i].1 E[i].2
    have hgs_le : graphSize S.alive.length S.terminals.length (edgeCount (compactAdj adj' S.alive))
        ≤ gSize := by unfold gSize graphSize; omega
    have h1 : (i + 2) * gSize ≤ (E.length + 1) * gSize := Nat.mul_le_mul_right gSize (by omega)
    rw [show i + 2 = (i + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul] at h1
    have hmem_take : ((E.take (i + 1)).map fun e => essGraphMem EC
        (Algorithm.deleteArc S.adj e.1 e.2) S.alive S.terminals S.nonterminals).sum =
        ((E.take i).map fun e => essGraphMem EC (Algorithm.deleteArc S.adj e.1 e.2)
          S.alive S.terminals S.nonterminals).sum +
        essGraphMem EC adj' S.alive S.terminals S.nonterminals := by
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    have hmem_le := sum_map_take_le E (fun e => essGraphMem EC (Algorithm.deleteArc S.adj e.1 e.2)
      S.alive S.terminals S.nonterminals) (i + 1)
    have hle := hs.fr_le
    exact hfit.of_le (by rw [hb_fr]; dsimp only [gSize] at hgs_le h1 ⊢
                         unfold critMemBound essAllMem; omega)
  have hbm_c : BaseMem f₀ S m₀ c.mem :=
    hs.base_mem.frame hwf fun p hp => by rw [hc_mem, hb_lt_sfr p (by omega)]
  exact run_fillEssTable hEC hw hwf hV (hV.isLiveAdj.deleteArc E[i].1 E[i].2)
    (Algorithm.length_deleteArc S.adj E[i].1 E[i].2)
    (Algorithm.deleteArc_term_no_out hV.terminals_empty E[i].1 E[i].2)
    hS hbm_c (hc_mem ▸ hGraph)
    (fun p hp1 hp2 => by
      rw [hc_mem, hb_lt_sfr p (by dsimp only [f₂, f₁, cells] at hs_fr_ge hslice_hi hp2 ⊢; omega)]
      exact hs.zero_rem p hp1 (by dsimp only [f₂, f₁, cells] at hslice_hi hp2 ⊢; omega))
    (hc_mem ▸ hZero_b) (by omega)
    (by dsimp only [f₂, f₁, cells] at hs_fr_ge hslice_hi ⊢; omega) hb_fr hc_fe hc_fit

/-- Helper: bounds the new frontier after `FillEssTable` finishes on `G ∖ E[i]`. -/
private theorem edgeBody_post_fr_le {EC : EssCallee} {st eBase f₀ i : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ}
    {s b c : Data (regs EC)} {y_fe : Data (FillEssTable.regs EC)}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hs : EdgeLoopInv EC st eBase f₀ S E m₀ i s) (hi : i < E.length)
    (hb_fr : b.regs (cgBank EC BuildCompactGraph.rFr) =
      s.regs rFr + graphSize S.alive.length S.terminals.length
        (edgeCount (compactAdj (Algorithm.deleteArc S.adj E[i].1 E[i].2) S.alive)))
    (hc_fe_fr : (c.comap (feBank EC)).regs FillEssTable.rFr =
      b.regs (cgBank EC BuildCompactGraph.rFr))
    (hspec_fe : FillEssTable.Spec EC (c.comap (feBank EC)) y_fe S
      (Algorithm.deleteArc S.adj E[i].1 E[i].2)) :
    y_fe.regs FillEssTable.rFr ≤
      f₀ + 2 * S.adj.length + S.nonterminals.length +
        (E.length + 2) * (S.nonterminals.length * S.terminals.length) +
        (i + 2) * graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj) +
        essGraphMem EC S.adj S.alive S.terminals S.nonterminals +
        ((E.take (i + 1)).map fun e => essGraphMem EC (Algorithm.deleteArc S.adj e.1 e.2)
          S.alive S.terminals S.nonterminals).sum := by
  set adj' := Algorithm.deleteArc S.adj E[i].1 E[i].2
  set gSize := graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj)
  have h1 := hspec_fe.fr_le; rw [hc_fe_fr, hb_fr] at h1
  have hcm_le : edgeCount (compactAdj adj' S.alive) ≤ Algorithm.numEdges S.adj := by
    rw [edgeCount_compactAdj (hV.isLiveAdj.deleteArc E[i].1 E[i].2) hwf.alive_nodup
      (fun u hu => by rw [Algorithm.length_deleteArc]; exact hwf.alive_lt u hu)]
    exact numEdges_deleteArc_le S.adj E[i].1 E[i].2
  have hgs_le : graphSize S.alive.length S.terminals.length (edgeCount (compactAdj adj' S.alive))
      ≤ gSize := by unfold gSize graphSize; omega
  have hmul : (i + 2) * gSize = (i + 1) * gSize + gSize := by
    rw [show i + 2 = (i + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]
  have hle := hs.fr_le
  dsimp only [gSize, adj'] at h1 hgs_le hmul ⊢; omega

/-- Helper: re-establishes `EdgeLoopInv` at `i + 1` after `FillEssTable` finishes on `G ∖ E[i]`. -/
private theorem edgeBody_post_inv {EC : EssCallee} {st eBase f₀ i : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ}
    {s b c d : Data (regs EC)} {y_fe : Data (FillEssTable.regs EC)}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hs : EdgeLoopInv EC st eBase f₀ S E m₀ i s) (hi : i < E.length)
    (hc_mem : c.mem = b.mem) (hd_eq : d.comap (feBank EC) = y_fe)
    (hb_fr : b.regs (cgBank EC BuildCompactGraph.rFr) =
      s.regs rFr + graphSize S.alive.length S.terminals.length
        (edgeCount (compactAdj (Algorithm.deleteArc S.adj E[i].1 E[i].2) S.alive)))
    (hb_lt_sfr : ∀ p < s.regs rFr, b.mem p = s.mem p)
    (hc_fe_dst : (c.comap (feBank EC)).regs FillEssTable.rDst =
      f₀ + 2 * S.adj.length + S.nonterminals.length +
        (i + 1) * (S.nonterminals.length * S.terminals.length))
    (hc_fe_fr : (c.comap (feBank EC)).regs FillEssTable.rFr =
      b.regs (cgBank EC BuildCompactGraph.rFr))
    (hspec_fe : FillEssTable.Spec EC (c.comap (feBank EC)) y_fe S
      (Algorithm.deleteArc S.adj E[i].1 E[i].2))
    (hd_caller : ∀ r : Fin (regs EC), r.val < 20 → r.val ≠ 3 → d.regs r = s.regs r) :
    let f₁ := f₀ + 2 * S.adj.length + S.nonterminals.length
    let cells := S.nonterminals.length * S.terminals.length
    EdgeLoopInv EC st eBase f₀ S E m₀ (i + 1)
      ((((d.set rFr (d.regs (feBank EC FillEssTable.rFr))).set rSlicePtr
        (f₁ + (i + 1) * cells + cells)).set rEPtr (eBase + 2 * i + 2)).set rI (i + 1)) := by
  intro f₁ cells
  set f₂ := f₁ + (E.length + 2) * cells
  have hd_mem_eq : d.mem = y_fe.mem := congrArg Data.mem hd_eq
  have hd_fe_reg : ∀ j, d.regs (feBank EC j) = y_fe.regs j := fun j =>
    congrFun (congrArg Data.regs hd_eq) j
  have hs_fr_ge : f₂ ≤ s.regs rFr := hs.fr_ge
  have hslice_hi : f₁ + (i + 1) * cells + cells ≤ f₂ := by
    have h1 : (i + 2) * cells ≤ (E.length + 2) * cells := Nat.mul_le_mul_right cells (by omega)
    rw [show i + 2 = (i + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul] at h1; omega
  have hd_lt_dst : ∀ p < f₁ + (i + 1) * cells, d.mem p = s.mem p := fun p hp => by
    rw [hd_mem_eq, hspec_fe.mem_below p (by rw [hc_fe_dst]; exact hp), Data.comap_mem, hc_mem,
      hb_lt_sfr p (by omega)]
  have hd_mid : ∀ p, f₁ + (i + 1) * cells + cells ≤ p → p < f₂ → d.mem p = s.mem p :=
    fun p hp1 hp2 => by
      rw [hd_mem_eq, hspec_fe.mem_mid p (by rw [hc_fe_dst]; exact hp1)
        (by rw [hc_fe_fr, hb_fr]; omega), Data.comap_mem, hc_mem, hb_lt_sfr p (by omega)]
  refine ⟨hs.fixed.of_eq fun r hr h3 h15 h16 h17 => by
      simp only [Data.set,
        Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [rI]; exact h15) : r ≠ rI),
        Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [rEPtr]; exact h17) : r ≠ rEPtr),
        Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [rSlicePtr]; exact h16) :
          r ≠ rSlicePtr),
        Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [rFr]; exact h3) : r ≠ rFr)]
      exact hd_caller r hr h3,
    hs.base_mem.frame hwf fun p hp => hd_lt_dst p (by omega),
    by wram_simp,
    by wram_simp; dsimp only [f₁, cells]; rw [Nat.add_assoc, ← Nat.succ_mul],
    by wram_simp; omega,
    by wram_simp [hd_fe_reg]; have h1 := hspec_fe.fr_ge; rw [hc_fe_fr, hb_fr] at h1
       dsimp only [f₂, f₁, cells] at hs_fr_ge h1 ⊢; omega,
    by wram_simp [hd_fe_reg]; exact edgeBody_post_fr_le hwf hV hs hi hb_fr hc_fe_fr hspec_fe,
    hs.holds_essG.frame fun p _ hp => hd_lt_dst p (by
      have h1 : 1 * cells ≤ (i + 1) * cells := Nat.mul_le_mul_right cells (by omega)
      rw [Nat.one_mul] at h1; dsimp only [f₁, cells] at h1 ⊢; omega),
    fun j hj hjl => ?_, fun p hp1 hp2 => ?_,
    by wram_simp [hd_fe_reg]; rw [hd_mem_eq]; exact hspec_fe.zero⟩
  · by_cases hji : j = i
    · subst hji; wram_simp [hd_mem_eq]; simpa only [hc_fe_dst] using hspec_fe.table
    · refine (hs.holds_essDel j (by omega) hjl).frame fun p _ hp => hd_lt_dst p (by
        have h1 : (j + 2) * cells ≤ (i + 1) * cells := Nat.mul_le_mul_right cells (by omega)
        rw [show j + 2 = (j + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul] at h1
        dsimp only [f₁, cells] at h1 ⊢; omega)
  · have hge : f₁ + (i + 1) * cells + cells ≤ p := by
      dsimp only [f₁, cells] at hp1 ⊢
      rw [show i + 1 + 1 = (i + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul] at hp1; omega
    wram_simp [hd_mid p hge hp2]
    exact hs.zero_rem p (by dsimp only [f₁, cells] at hge ⊢; omega) hp2

/-- Helper: invokes `BuildCompactGraph` on `G ∖ E[i]` inside `edgeBody_step`. -/
private theorem edgeBody_cg_call {EC : EssCallee} {w st ℓ capE eBase f₀ i : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ} {s a : Data (regs EC)}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hS : HoldsState m₀ st ℓ capE f₀ S) (hfit : Fits w (f₀ + critMemBound EC S E))
    (hs : EdgeLoopInv EC st eBase f₀ S E m₀ i s) (hi : i < E.length)
    (ha : a = (((((((s.set rDelA E[i].1).set rDelB (eBase + 2 * i + 1)).set rDelB E[i].2).set
      (cgBank EC BuildCompactGraph.rSt) st).set
      (cgBank EC BuildCompactGraph.rAliveIdx) f₀).set
      (cgBank EC BuildCompactGraph.rDelA) E[i].1).set
      (cgBank EC BuildCompactGraph.rDelB) E[i].2).set
      (cgBank EC BuildCompactGraph.rFr) (s.regs rFr)) :
    ∃ b, ExecWithin w (BuildCompactGraph.program.rename (cgBank EC)) a b
        (11 * S.terminals.length + 13 * S.alive.length + 20 * Algorithm.numEdges S.adj + 45) ∧
      ∃ y_cg, b.comap (cgBank EC) = y_cg ∧
        (∀ r : Fin (regs EC), r.val < 20 → b.regs r = s.regs r) ∧
        BuildCompactGraph.Spec (a.comap (cgBank EC)) y_cg S E[i].1 E[i].2 := by
  set gSize := graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj)
  have ha_mem : a.mem = s.mem := by rw [ha]; wram_simp
  have ha_fit_cg : Fits w (s.regs rFr + gSize) := hfit.of_le (by
    have h1 : (i + 2) * gSize ≤ (E.length + 1) * gSize := Nat.mul_le_mul_right gSize (by omega)
    rw [show i + 2 = (i + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul] at h1
    have h2 := sum_map_take_le E (fun e =>
      essGraphMem EC (Algorithm.deleteArc S.adj e.1 e.2) S.alive S.terminals S.nonterminals) i
    have hle := hs.fr_le; dsimp only [gSize] at h1 ⊢; unfold critMemBound essAllMem; omega)
  have ha_cg : CGArgs EC a st f₀ E[i].1 E[i].2 (s.regs rFr) := by
    rw [ha]; exact cgArgs_of_set _ st f₀ E[i].1 E[i].2 (s.regs rFr)
  obtain ⟨b, hb_exec, y_cg, hb_eq, hreg_b, hspec_cg⟩ :=
    run_compactGraph hwf hV hS (ha_mem ▸ hs.base_mem) (by have := hs.fr_ge; omega)
      (ha_mem ▸ hs.zero_above) ha_cg ha_fit_cg
  refine ⟨b, hb_exec, y_cg, hb_eq, fun r hr => ?_, hspec_cg⟩
  rw [hreg_b r (fun j h => by have := congrArg Fin.val h; simp only [cgBank] at this; omega), ha]
  have hne : ∀ j : Fin 24, r ≠ cgBank EC j := fun j h => by
    have := congrArg Fin.val h; simp only [cgBank] at this; omega
  simp only [Data.set, Function.update_of_ne (hne _),
    Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [rDelA]; omega) : r ≠ rDelA),
    Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [rDelB]; omega) : r ≠ rDelB)]

/-- One iteration of the secondary-edge loop builds `G \ e_i` and populates its essentiality
slice `essDel[i]`. -/
private theorem edgeBody_step {EC : EssCallee} {w st ℓ capE eBase f₀ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ}
    (hEC : EssCalleeSpec EC) (hw : 2 ≤ w)
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hS : HoldsState m₀ st ℓ capE f₀ S)
    (hE : HoldsPairs m₀ eBase E) (hE_le : eBase + 2 * E.length ≤ f₀)
    (hfit : Fits w (f₀ + critMemBound EC S E))
    {s : Data (regs EC)} {i : ℕ}
    (hs : EdgeLoopInv EC st eBase f₀ S E m₀ i s) (hi : i < E.length) :
    ∃ z, ExecWithin w (edgeBody EC) s z
        (essGraphTime EC (Algorithm.deleteArc S.adj E[i].1 E[i].2)
          S.alive S.terminals S.nonterminals +
          20 * Algorithm.numEdges S.adj + 13 * S.alive.length + 11 * S.terminals.length +
          (11 * S.terminals.length + 22) * S.nonterminals.length + 72) ∧
      EdgeLoopInv EC st eBase f₀ S E m₀ (i + 1) z := by
  set n := S.adj.length; set k := S.terminals.length; set ntLen := S.nonterminals.length
  set cells := ntLen * k; set f₁ := f₀ + 2 * n + ntLen
  refine WP.exists_execWithin ?_; unfold edgeBody
  wram_exec [hs.ePtr_eq, hs.fixed.one_eq, hs.fixed.st_eq, hs.fixed.alive_idx_eq,
    (hs.base_mem.mem_below _ (by omega)).trans (hE.fst i hi),
    (hs.base_mem.mem_below _ (by omega)).trans (hE.snd i hi),
    hfit.of_le (u := eBase + 2 * i + 1) (by omega)]
  refine WP.name fun a ha => ?_
  have ha_fr : (a.comap (cgBank EC)).regs BuildCompactGraph.rFr = s.regs rFr := by
    rw [ha]; exact (cgArgs_of_set _ st f₀ E[i].1 E[i].2 (s.regs rFr)).rFr_eq
  refine WP.of_spec (edgeBody_cg_call hwf hV hS hfit hs hi ha)
    fun b ⟨y_cg, hb_eq, hb_caller, hspec_cg⟩ => ?_
  have hb_mem_eq : b.mem = y_cg.mem := congrArg Data.mem hb_eq
  have hb_cg_reg (j : Fin 24) : b.regs (cgBank EC j) = y_cg.regs j :=
    congrFun (congrArg Data.regs hb_eq) j
  have hb_fr : b.regs (cgBank EC BuildCompactGraph.rFr) = s.regs rFr +
      graphSize S.alive.length k (edgeCount (compactAdj (Algorithm.deleteArc S.adj E[i].1 E[i].2)
        S.alive)) := by rw [hb_cg_reg, hspec_cg.fr_eq, ha_fr]
  have hb_lt_sfr : ∀ p < s.regs rFr, b.mem p = s.mem p := fun p hp => by
    rw [hb_mem_eq, hspec_cg.frame.eq_of_lt (by simpa only [ha_fr] using hp), Data.comap_mem, ha]
    wram_simp
  have b_r (r : Fin (regs EC)) (h0 : r.val < 20 := by dsimp only; decide) := hb_caller r h0
  wram_exec [hb_fr, (hb_cg_reg BuildCompactGraph.rG).trans (by rw [hspec_cg.g_eq, ha_fr]),
    (b_r rAlivePtr).trans hs.fixed.alive_ptr_eq, (b_r rAliveIdx).trans hs.fixed.alive_idx_eq,
    (b_r rTermIdx).trans hs.fixed.term_idx_eq, (b_r rNtBase).trans hs.fixed.nt_base_eq,
    (b_r rNtLen).trans hs.fixed.nt_len_eq, (b_r rK).trans hs.fixed.k_eq,
    (b_r rSlicePtr).trans hs.slice_eq]
  refine WP.name fun c hc => ?_
  have hc_fe : FEArgs EC c (s.regs rFr) (aliveBase st) f₀ (f₀ + n) (f₀ + 2 * n) ntLen k
      (f₁ + (i + 1) * cells) (b.regs (cgBank EC BuildCompactGraph.rFr)) := by
    rw [hc, ← hb_fr]
    exact feArgs_of_set b (s.regs rFr) (aliveBase st) f₀ (f₀ + n) (f₀ + 2 * n) ntLen k
      (f₁ + (i + 1) * cells) (b.regs (cgBank EC BuildCompactGraph.rFr))
  refine WP.of_spec (edgeBody_fe_call hEC hw hwf hV hS hfit hs hi
      (by rw [hb_mem_eq]; simpa only [hspec_cg.g_eq, ha_fr] using hspec_cg.holdsGraph)
      (by rw [hb_mem_eq, hb_cg_reg]; exact hspec_cg.zero_above)
      (by rw [hc]; wram_simp) hb_fr hb_lt_sfr hc_fe) fun d ⟨y_fe, hd_eq, hreg_d, hspec_fe⟩ => ?_
  have hd_caller := caller_eq_after_fe hb_caller hc hreg_d
  have d_r (r : Fin (regs EC)) (h0 : r.val < 20 := by dsimp only; decide)
      (h3 : r.val ≠ 3 := by dsimp only; decide) := hd_caller r h0 h3
  have hf_sl : Fits w (f₁ + (i + 1) * cells + cells) := hfit.of_le (by
    have h1 := Nat.mul_le_mul_right cells (show i + 2 ≤ E.length + 2 by omega)
    rw [show i + 2 = (i + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul] at h1
    dsimp only [f₁, cells, ntLen, k, n] at h1 ⊢; unfold critMemBound; omega)
  wram_exec [(d_r rSlicePtr).trans hs.slice_eq, (d_r rCells).trans hs.fixed.cells_eq,
    (d_r rEPtr).trans hs.ePtr_eq, (d_r rTwo).trans hs.fixed.two_eq, (d_r rI).trans hs.i_eq,
    (d_r rOne).trans hs.fixed.one_eq, hf_sl, hfit.of_le (u := eBase + 2 * i + 2) (by omega),
    hfit.of_le (u := i + 1) (by omega)]
  refine ⟨by dsimp only [k, ntLen]; omega, edgeBody_post_inv hwf hV hs hi (by rw [hc]; wram_simp)
    hd_eq hb_fr hb_lt_sfr hc_fe.rDst_eq hc_fe.rFr_eq hspec_fe hd_caller⟩

/-- Specification of the full secondary-edge loop populating `essDel[i]` for every `i < |E|`. -/
private theorem edgeLoop_exec {EC : EssCallee} {w st ℓ capE eBase f₀ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ}
    (hEC : EssCalleeSpec EC) (hw : 2 ≤ w)
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hS : HoldsState m₀ st ℓ capE f₀ S)
    (hE : HoldsPairs m₀ eBase E) (hE_le : eBase + 2 * E.length ≤ f₀)
    (hfit : Fits w (f₀ + critMemBound EC S E))
    {s : Data (regs EC)} (hs : EdgeLoopInv EC st eBase f₀ S E m₀ 0 s) :
    ∃ z, ExecWithin w (.loop (.lt rI rELen) (edgeBody EC)) s z
        ((E.map fun e => essGraphTime EC (Algorithm.deleteArc S.adj e.1 e.2)
            S.alive S.terminals S.nonterminals).sum +
          E.length * (20 * Algorithm.numEdges S.adj + 13 * S.alive.length +
            11 * S.terminals.length + (11 * S.terminals.length + 22) * S.nonterminals.length + 74) +
          2) ∧
      EdgeLoopInv EC st eBase f₀ S E m₀ E.length z := by
  let C := 20 * Algorithm.numEdges S.adj + 13 * S.alive.length + 11 * S.terminals.length +
    (11 * S.terminals.length + 22) * S.nonterminals.length + 74
  let I (t : Data (regs EC)) : Prop :=
    ∃ i ≤ E.length, EdgeLoopInv EC st eBase f₀ S E m₀ i t
  let pot (t : Data (regs EC)) : ℕ :=
    ((E.drop (t.regs rI)).map fun e =>
      essGraphTime EC (Algorithm.deleteArc S.adj e.1 e.2)
        S.alive S.terminals S.nonterminals + C).sum
  have hstep : ∀ t, I t → (Cond.lt rI rELen).Holds t →
      ∃ z T, ExecWithin w (edgeBody EC) t z T ∧ I z ∧ T + 2 + pot z ≤ pot t := by
    intro t ⟨i, hile, hinv⟩ hc
    have hilt : i < E.length := by
      have hlt : t.regs rI < t.regs rELen := Cond.holds_lt.mp hc
      rw [hinv.i_eq, hinv.fixed.eLen_eq] at hlt; exact hlt
    obtain ⟨z, hz, hinv'⟩ := edgeBody_step hEC hw hwf hV hS hE hE_le hfit hinv hilt
    refine ⟨z, _, hz, ⟨i + 1, by omega, hinv'⟩, ?_⟩
    dsimp only [pot, C]
    rw [hinv.i_eq, hinv'.i_eq, List.drop_eq_getElem_cons hilt, List.map_cons, List.sum_cons]
    omega
  obtain ⟨z, hz, ⟨i, hile, hinv⟩, hstop⟩ :=
    ExecWithin.loop_potential I pot hstep ⟨0, Nat.zero_le _, hs⟩
  have hieq : i = E.length := by
    have hge : ¬ z.regs rI < z.regs rELen := fun h => hstop (Cond.holds_lt.mpr h)
    rw [hinv.i_eq, hinv.fixed.eLen_eq] at hge; omega
  subst hieq
  have hpot0 : pot s =
      (E.map fun e => essGraphTime EC (Algorithm.deleteArc S.adj e.1 e.2)
        S.alive S.terminals S.nonterminals).sum + E.length * C := by
    dsimp only [pot]
    rw [hs.i_eq, List.drop_zero]
    exact sum_map_add_const E _ C
  exact ⟨z, hz.mono (by rw [hpot0]), hinv⟩

/-- Invariant holding immediately after `allocCode` reserves `essG`, `essDel`, and `crt`. -/
private structure AllocInv (EC : EssCallee) (st eBase f₀ : ℕ) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) (m₀ : ℕ → ℕ) (s : Data (regs EC)) : Prop where
  fixed : FixedRegs EC st eBase f₀ S E s
  base_mem : BaseMem f₀ S m₀ s.mem
  fr_eq : s.regs rFr =
    f₀ + 2 * S.adj.length + S.nonterminals.length +
      (E.length + 2) * (S.nonterminals.length * S.terminals.length)
  zero_f1 : ZeroAbove s.mem (f₀ + 2 * S.adj.length + S.nonterminals.length)

/-- Helper: runs `BuildIndexArrays` via `iaBank` inside `allocCode_exec`. -/
private theorem allocCode_ia_call {EC : EssCallee} {w st ℓ capE : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {x a : Data (regs EC)}
    (hwf : StateWellFormed S)
    (hS : HoldsState x.mem st ℓ capE (x.regs rFr) S)
    (hfit : Fits w (x.regs rFr + critMemBound EC S E))
    (ha : a = (x.set (iaBank EC BuildIndexArrays.rSt) st).set
      (iaBank EC BuildIndexArrays.rFr) (x.regs rFr)) :
    ∃ b, ExecWithin w (BuildIndexArrays.program.rename (iaBank EC)) a b
        (14 * S.alive.length + 7 * S.terminals.length + 29) ∧
      ∃ y_ia, b.comap (iaBank EC) = y_ia ∧
        (∀ r, (∀ j, iaBank EC j ≠ r) → b.regs r = a.regs r) ∧
        BuildIndexArrays.Spec (a.comap (iaBank EC)) y_ia S := by
  have hia_ne : ∀ p q : Fin 16, p ≠ q → iaBank EC p ≠ iaBank EC q :=
    fun _ _ h heq => h (iaBank_inj EC heq)
  have ha_mem : a.mem = x.mem := by rw [ha]; wram_simp
  have ha_ia_st : (a.comap (iaBank EC)).regs BuildIndexArrays.rSt = st := by
    rw [ha, Data.comap_regs]
    simp only [Data.set,
      Function.update_of_ne (hia_ne BuildIndexArrays.rSt BuildIndexArrays.rFr (by decide)),
      Function.update_self]
  have ha_ia_fr : (a.comap (iaBank EC)).regs BuildIndexArrays.rFr = x.regs rFr := by
    rw [ha, Data.comap_regs]; simp only [Data.set, Function.update_self]
  have hf_ia : Fits w (x.regs rFr + 2 * S.adj.length + S.nonterminals.length) :=
    hfit.of_le (by unfold critMemBound; omega)
  obtain ⟨y_ia, he_ia, hspec_ia⟩ :=
    BuildIndexArrays.exec (a.comap (iaBank EC)) hwf
      (by rw [Data.comap_mem, ha_mem, ha_ia_fr]; exact hS) ha_ia_st
      (by rw [ha_ia_fr]; exact hf_ia)
  obtain ⟨b, hb_exec, hb_eq, hreg_b⟩ :=
    ExecWithin.rename_post (iaBank_inj EC) (Q := fun y => y = y_ia) ⟨y_ia, he_ia, rfl⟩
  exact ⟨b, hb_exec, y_ia, hb_eq, hreg_b, hspec_ia⟩

/-- Helper: word-width bounds for the arithmetic instructions after `BuildIndexArrays` in
`allocCode_exec`. -/
private theorem allocCode_fits {EC : EssCallee} {w st capE f₀ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)}
    (hse : stateEnd st S.adj.length capE ≤ f₀)
    (hfit : Fits w (f₀ + critMemBound EC S E)) :
    let cells := S.nonterminals.length * S.terminals.length
    let f₁ := f₀ + 2 * S.adj.length + S.nonterminals.length
    Fits w (st + 5) ∧ Fits w 2 ∧ Fits w cells ∧ Fits w (f₁ + cells) ∧
    Fits w (E.length * cells) ∧ Fits w (f₁ + cells + E.length * cells) ∧
    Fits w (f₁ + (E.length + 2) * cells) := by
  intro cells f₁
  have hgs_pos : 4 ≤ (E.length + 1) * graphSize S.alive.length S.terminals.length
      (Algorithm.numEdges S.adj) := by
    have h1 := Nat.mul_le_mul_right
      (graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj))
      (show 1 ≤ E.length + 1 by omega)
    rw [Nat.one_mul] at h1
    have h2 : 4 ≤ graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj) := by
      unfold graphSize; omega
    omega
  have h1c : cells ≤ (E.length + 2) * cells := by
    have h := Nat.mul_le_mul_right cells (show 1 ≤ E.length + 2 by omega)
    rwa [Nat.one_mul] at h
  have hec : E.length * cells ≤ (E.length + 2) * cells :=
    Nat.mul_le_mul_right cells (by omega)
  have he1c : cells + E.length * cells ≤ (E.length + 2) * cells := by
    have h := Nat.mul_le_mul_right cells (show E.length + 1 ≤ E.length + 2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at h; omega
  refine ⟨hfit.of_le (by unfold stateEnd at hse; omega),
    hfit.of_le (by unfold critMemBound; omega),
    hfit.of_le (by dsimp only [cells] at h1c ⊢; unfold critMemBound; omega),
    hfit.of_le (by dsimp only [f₁, cells] at h1c ⊢; unfold critMemBound; omega),
    hfit.of_le (by dsimp only [cells] at hec ⊢; unfold critMemBound; omega),
    hfit.of_le (by dsimp only [f₁, cells] at he1c ⊢; unfold critMemBound; omega),
    hfit.of_le (by dsimp only [f₁, cells]; unfold critMemBound; omega)⟩

/-- Helper: constructs `AllocInv` from `BuildIndexArrays.Spec` after the allocation tail of
`allocCode`. -/
private theorem allocCode_post_inv {EC : EssCallee} {st eBase f₀ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ}
    {a b : Data (regs EC)} {y_ia : Data 16}
    (hb_st : b.regs rSt = st) (hb_eBase : b.regs rEBase = eBase) (hb_eLen : b.regs rELen = E.length)
    (hb_mem_eq : b.mem = y_ia.mem) (hb_lt_f0 : ∀ p < f₀, b.mem p = m₀ p)
    (ha_ia_fr : (a.comap (iaBank EC)).regs BuildIndexArrays.rFr = f₀)
    (hspec_ia : BuildIndexArrays.Spec (a.comap (iaBank EC)) y_ia S) :
    let n := S.adj.length; let k := S.terminals.length; let ntLen := S.nonterminals.length
    let cells := ntLen * k; let f₁ := f₀ + 2 * n + ntLen; let f₂ := f₁ + (E.length + 2) * cells
    AllocInv EC st eBase f₀ S E m₀
      ((((((((((((((((((b.set rAliveIdx f₀).set rTermIdx (f₀ + n)).set rNtBase (f₀ + 2 * n)).set
        rNtLen ntLen).set rFr f₁).set rOne 1).set rTwo 2).set rN n).set rDelA 3).set
        rDelA (st + 3)).set rAlivePtr (aliveBase st)).set rDelA 5).set rDelA (st + 5)).set
        rK k).set rCells cells).set rEssG f₁).set rEssDel (f₁ + cells)).set
        rDelA (E.length * cells) |>.set rCrt (f₁ + cells + E.length * cells) |>.set rFr f₂) := by
  intro n k ntLen cells f₁ f₂
  refine ⟨⟨by wram_simp [hb_st], by wram_simp [hb_eBase], by wram_simp [hb_eLen],
      by wram_simp, by wram_simp; rfl, by wram_simp; rfl, by wram_simp; rfl,
      by wram_simp; rfl, by wram_simp; rfl,
      by wram_simp; dsimp only [f₁, cells, ntLen, k, n]; rw [Nat.add_mul, Nat.one_mul]; omega,
      by wram_simp; rfl, by wram_simp; rfl, by wram_simp, by wram_simp; rfl,
      by wram_simp, by wram_simp⟩,
    ⟨fun v hv => by
        wram_simp [hb_mem_eq]
        simpa only [hspec_ia.alive_idx_eq, ha_ia_fr] using hspec_ia.alive_idx_val v hv,
      fun t ht => by
        wram_simp [hb_mem_eq]
        simpa only [hspec_ia.term_idx_eq, ha_ia_fr] using hspec_ia.term_idx_val t ht,
      by wram_simp [hb_mem_eq]; simpa only [hspec_ia.nt_base_eq, ha_ia_fr] using hspec_ia.nonterms,
      fun p hp => by wram_simp; exact hb_lt_f0 p hp⟩,
    by wram_simp; rfl,
    fun p hp => by
      wram_simp [hb_mem_eq]
      exact hspec_ia.zero_above p (by rw [hspec_ia.fr_eq, ha_ia_fr]; exact hp)⟩

/-- Specification of `allocCode`: builds index arrays and allocates the `essG`, `essDel`, and
`crt` tables. -/
private theorem allocCode_exec {EC : EssCallee} {w st ℓ capE eBase : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} (x : Data (regs EC))
    (hwf : StateWellFormed S)
    (hS : HoldsState x.mem st ℓ capE (x.regs rFr) S)
    (hst : x.regs rSt = st) (heBase : x.regs rEBase = eBase) (heLen : x.regs rELen = E.length)
    (hfit : Fits w (x.regs rFr + critMemBound EC S E)) :
    ∃ c, ExecWithin w (allocCode EC) x c
        (14 * S.alive.length + 7 * S.terminals.length + 51) ∧
      AllocInv EC st eBase (x.regs rFr) S E x.mem c := by
  set f₀ := x.regs rFr with hf₀_def
  set n := S.adj.length; set k := S.terminals.length; set ntLen := S.nonterminals.length
  set cells := ntLen * k; set f₁ := f₀ + 2 * n + ntLen; set f₂ := f₁ + (E.length + 2) * cells
  refine WP.exists_execWithin ?_; unfold allocCode
  wram_exec [hst, ← hf₀_def]
  refine WP.name fun a ha => ?_
  have ha_mem : a.mem = x.mem := by rw [ha]; wram_simp
  have ha_ia_fr : (a.comap (iaBank EC)).regs BuildIndexArrays.rFr = f₀ := by
    rw [ha, Data.comap_regs]; simp only [Data.set, Function.update_self]
  refine WP.of_spec (allocCode_ia_call hwf hS hfit ha) fun b ⟨y_ia, hb_eq, hreg_b, hspec_ia⟩ => ?_
  have hb_mem_eq : b.mem = y_ia.mem := congrArg Data.mem hb_eq
  have hb_ia_reg : ∀ j, b.regs (iaBank EC j) = y_ia.regs j := fun j =>
    congrFun (congrArg Data.regs hb_eq) j
  have hb_caller : ∀ r : Fin (regs EC), r.val < 22 → b.regs r = x.regs r := fun r hr => by
    rw [hreg_b r (fun j h => by have := congrArg Fin.val h; simp only [iaBank] at this; omega), ha]
    have hne : ∀ j : Fin 16, r ≠ iaBank EC j := fun j h => by
      have := congrArg Fin.val h; simp only [iaBank] at this; omega
    simp only [Data.set, Function.update_of_ne (hne _)]
  have b_r (r : Fin (regs EC)) (h0 : r.val < 22 := by dsimp only; decide) := hb_caller r h0
  have hb_st : b.regs rSt = st := (b_r rSt).trans hst
  have hb_eBase : b.regs rEBase = eBase := (b_r rEBase).trans heBase
  have hb_eLen : b.regs rELen = E.length := (b_r rELen).trans heLen
  have hb_lt_f0 : ∀ p < f₀, b.mem p = x.mem p := fun p hp => by
    rw [hb_mem_eq, hspec_ia.frame.eq_of_lt (by rw [ha_ia_fr]; exact hp), Data.comap_mem, ha_mem]
  have hse : stateEnd st n capE ≤ f₀ := hS.state_end_le
  have hf_f2_eq : f₁ + ntLen * k + E.length * (ntLen * k) + ntLen * k = f₂ := by
    dsimp only [f₂, cells]; rw [Nat.add_mul]; omega
  obtain ⟨hf_5, hf_2, hf_c, hf_f1c, hf_ec, hf_f1ec, hf_f2⟩ := allocCode_fits hse hfit
  wram_exec [
    (hb_ia_reg BuildIndexArrays.rAliveIdx).trans (by rw [hspec_ia.alive_idx_eq, ha_ia_fr]),
    (hb_ia_reg BuildIndexArrays.rTermIdx).trans (by rw [hspec_ia.term_idx_eq, ha_ia_fr]),
    (hb_ia_reg BuildIndexArrays.rNtBase).trans (by rw [hspec_ia.nt_base_eq, ha_ia_fr]),
    (hb_ia_reg BuildIndexArrays.rNtLen).trans hspec_ia.nt_len_eq,
    (hb_ia_reg BuildIndexArrays.rFr).trans (by rw [hspec_ia.fr_eq, ha_ia_fr]),
    hb_st, hb_eLen,
    (hb_lt_f0 st (by unfold stateEnd at hse; omega)).trans hS.header.n_eq,
    (hb_lt_f0 (st + 3) (by unfold stateEnd at hse; omega)).trans hS.header.alive_ptr_eq,
    (hb_lt_f0 (st + 5) (by unfold stateEnd at hse; omega)).trans hS.header.k_eq,
    hf_5, hf_2, hf_c, hf_f1c, hf_ec, hf_f1ec, hf_f2_eq, hf_f2]
  dsimp only [f₂, f₁, cells, ntLen, k, n] at hf_f2_eq
  simpa only [hf_f2_eq] using
    allocCode_post_inv hb_st hb_eBase hb_eLen hb_mem_eq hb_lt_f0 ha_ia_fr hspec_ia

/-- Helper: runs `FillEssTable` on the original graph `G` inside `graphGCode_exec`. -/
private theorem graphGCode_fe_call {EC : EssCallee} {w st ℓ capE eBase f₀ fr_cg : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ} {c d e : Data (regs EC)}
    (hEC : EssCalleeSpec EC) (hw : 2 ≤ w) (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hS : HoldsState m₀ st ℓ capE f₀ S) (hfit : Fits w (f₀ + critMemBound EC S E))
    (hc : AllocInv EC st eBase f₀ S E m₀ c)
    (hGraph : HoldsGraph d.mem (f₀ + 2 * S.adj.length + S.nonterminals.length +
        (E.length + 2) * (S.nonterminals.length * S.terminals.length))
      (compactAdj S.adj S.alive) (compactTerminals S.alive S.terminals))
    (hZero_d : ZeroAbove d.mem fr_cg) (he_mem : e.mem = d.mem)
    (hd_fr : fr_cg = f₀ + 2 * S.adj.length + S.nonterminals.length +
      (E.length + 2) * (S.nonterminals.length * S.terminals.length) +
      graphSize S.alive.length S.terminals.length (edgeCount (compactAdj S.adj S.alive)))
    (hd_lt_f2 : ∀ p < f₀ + 2 * S.adj.length + S.nonterminals.length +
        (E.length + 2) * (S.nonterminals.length * S.terminals.length), d.mem p = c.mem p)
    (he_fe : FEArgs EC e (f₀ + 2 * S.adj.length + S.nonterminals.length +
        (E.length + 2) * (S.nonterminals.length * S.terminals.length))
      (aliveBase st) f₀ (f₀ + S.adj.length) (f₀ + 2 * S.adj.length) S.nonterminals.length
      S.terminals.length (f₀ + 2 * S.adj.length + S.nonterminals.length) fr_cg) :
    ∃ g, ExecWithin w ((FillEssTable.program EC).rename (feBank EC)) e g
        (essGraphTime EC S.adj S.alive S.terminals S.nonterminals +
          (11 * S.terminals.length + 22) * S.nonterminals.length + 5) ∧
      ∃ y_fe, g.comap (feBank EC) = y_fe ∧
        (∀ r, (∀ j, feBank EC j ≠ r) → g.regs r = e.regs r) ∧
        FillEssTable.Spec EC (e.comap (feBank EC)) y_fe S S.adj := by
  set cells := S.nonterminals.length * S.terminals.length
  set gSize := graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj)
  have hgs_le_all : gSize ≤ (E.length + 1) * gSize := by
    have h1 : 1 * gSize ≤ (E.length + 1) * gSize := Nat.mul_le_mul_right gSize (by omega)
    rwa [Nat.one_mul] at h1
  have h1c : cells ≤ (E.length + 2) * cells := by
    have h1 := Nat.mul_le_mul_right cells (show 1 ≤ E.length + 2 by omega)
    rwa [Nat.one_mul] at h1
  have he_fit_fe : Fits w (fr_cg + essGraphMem EC S.adj S.alive S.terminals S.nonterminals) :=
    hfit.of_le (by
      rw [hd_fr, edgeCount_compactAdj hV.isLiveAdj hwf.alive_nodup hwf.alive_lt]
      dsimp only [gSize, cells] at hgs_le_all ⊢; unfold critMemBound essAllMem; omega)
  have hbm_e : BaseMem f₀ S m₀ e.mem :=
    hc.base_mem.frame hwf fun p hp => by rw [he_mem, hd_lt_f2 p (by omega)]
  exact run_fillEssTable hEC hw hwf hV hV.isLiveAdj rfl hV.terminals_empty
    hS hbm_e (he_mem ▸ hGraph)
    (fun p hp1 hp2 => by rw [he_mem, hd_lt_f2 p (by omega)]; exact hc.zero_f1 p hp1)
    (he_mem ▸ hZero_d) (by omega) (by omega) hd_fr he_fe he_fit_fe

/-- Helper: builds `EdgeLoopInv` at `i = 0` after `graphGCode` fills `essG`. -/
private theorem graphGCode_post_inv {EC : EssCallee} {st eBase f₀ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ}
    {c d e g : Data (regs EC)} {y_fe : Data (FillEssTable.regs EC)}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hc : AllocInv EC st eBase f₀ S E m₀ c)
    (he_mem : e.mem = d.mem) (hg_eq : g.comap (feBank EC) = y_fe)
    (hd_fr : d.regs (cgBank EC BuildCompactGraph.rFr) =
      f₀ + 2 * S.adj.length + S.nonterminals.length +
        (E.length + 2) * (S.nonterminals.length * S.terminals.length) +
        graphSize S.alive.length S.terminals.length (edgeCount (compactAdj S.adj S.alive)))
    (hd_lt_f2 : ∀ p < f₀ + 2 * S.adj.length + S.nonterminals.length +
        (E.length + 2) * (S.nonterminals.length * S.terminals.length), d.mem p = c.mem p)
    (he_fe_dst : (e.comap (feBank EC)).regs FillEssTable.rDst =
      f₀ + 2 * S.adj.length + S.nonterminals.length)
    (he_fe_fr : (e.comap (feBank EC)).regs FillEssTable.rFr =
      d.regs (cgBank EC BuildCompactGraph.rFr))
    (hspec_fe : FillEssTable.Spec EC (e.comap (feBank EC)) y_fe S S.adj)
    (hg_caller : ∀ r : Fin (regs EC), r.val < 20 → r.val ≠ 3 → g.regs r = c.regs r) :
    let f₁ := f₀ + 2 * S.adj.length + S.nonterminals.length
    let cells := S.nonterminals.length * S.terminals.length
    EdgeLoopInv EC st eBase f₀ S E m₀ 0
      ((((g.set rFr (g.regs (feBank EC FillEssTable.rFr))).set rI 0).set rSlicePtr
        (f₁ + cells)).set rEPtr eBase) := by
  intro f₁ cells
  set f₂ := f₁ + (E.length + 2) * cells
  have hg_mem_eq : g.mem = y_fe.mem := congrArg Data.mem hg_eq
  have hg_fe_reg : ∀ j, g.regs (feBank EC j) = y_fe.regs j := fun j =>
    congrFun (congrArg Data.regs hg_eq) j
  have hg_lt_f1 : ∀ p < f₁, g.mem p = c.mem p := fun p hp => by
    rw [hg_mem_eq, hspec_fe.mem_below p (by rw [he_fe_dst]; exact hp), Data.comap_mem, he_mem,
      hd_lt_f2 p (by omega)]
  have hg_mid : ∀ p, f₁ + cells ≤ p → p < f₂ → g.mem p = 0 := fun p hp1 hp2 => by
    rw [hg_mem_eq, hspec_fe.mem_mid p (by rw [he_fe_dst]; exact hp1)
      (by rw [he_fe_fr, hd_fr]; omega), Data.comap_mem, he_mem, hd_lt_f2 p hp2]
    exact hc.zero_f1 p (by omega)
  refine ⟨hc.fixed.of_eq fun r hr h3 h15 h16 h17 => by
      simp only [Data.set,
        Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [rEPtr]; exact h17) : r ≠ rEPtr),
        Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [rSlicePtr]; exact h16) :
          r ≠ rSlicePtr),
        Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [rI]; exact h15) : r ≠ rI),
        Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [rFr]; exact h3) : r ≠ rFr)]
      exact hg_caller r hr h3,
    hc.base_mem.frame hwf fun p hp => hg_lt_f1 p hp,
    by wram_simp, by wram_simp [Nat.one_mul]; rfl, by wram_simp,
    by wram_simp [hg_fe_reg]; have h1 := hspec_fe.fr_ge; rw [he_fe_fr, hd_fr] at h1
       dsimp only [f₂, f₁, cells] at h1 ⊢; omega,
    by wram_simp [hg_fe_reg, List.take_zero, List.map_nil, List.sum_nil, Nat.one_mul]
       have h1 := hspec_fe.fr_le; rw [he_fe_fr, hd_fr] at h1
       rw [edgeCount_compactAdj hV.isLiveAdj hwf.alive_nodup hwf.alive_lt] at h1; exact h1,
    by wram_simp [hg_mem_eq]; simpa only [he_fe_dst] using hspec_fe.table,
    fun _ hj => by omega,
    fun p hp1 hp2 => hg_mid p (by rw [Nat.one_mul] at hp1; exact hp1) hp2,
    by wram_simp [hg_fe_reg]; rw [hg_mem_eq]; exact hspec_fe.zero⟩

/-- Helper: invokes `BuildCompactGraph` on the un-deleted graph `G` inside `graphGCode_exec`. -/
private theorem graphGCode_cg_call {EC : EssCallee} {w st ℓ capE eBase f₀ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ} {c a : Data (regs EC)}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hS : HoldsState m₀ st ℓ capE f₀ S) (hfit : Fits w (f₀ + critMemBound EC S E))
    (hc : AllocInv EC st eBase f₀ S E m₀ c)
    (ha : a = (((((c.set (cgBank EC BuildCompactGraph.rSt) st).set
      (cgBank EC BuildCompactGraph.rAliveIdx) f₀).set
      (cgBank EC BuildCompactGraph.rDelA) S.adj.length).set
      (cgBank EC BuildCompactGraph.rDelB) 0).set
      (cgBank EC BuildCompactGraph.rFr)
        (f₀ + 2 * S.adj.length + S.nonterminals.length +
          (E.length + 2) * (S.nonterminals.length * S.terminals.length)))) :
    ∃ d, ExecWithin w (BuildCompactGraph.program.rename (cgBank EC)) a d
        (11 * S.terminals.length + 13 * S.alive.length + 20 * Algorithm.numEdges S.adj + 45) ∧
      ∃ y_cg, d.comap (cgBank EC) = y_cg ∧
        (∀ r : Fin (regs EC), r.val < 22 → d.regs r = c.regs r) ∧
        BuildCompactGraph.Spec (a.comap (cgBank EC)) y_cg S S.adj.length 0 := by
  set f₂ := f₀ + 2 * S.adj.length + S.nonterminals.length +
    (E.length + 2) * (S.nonterminals.length * S.terminals.length)
  set gSize := graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj)
  have hgs_le_all : gSize ≤ (E.length + 1) * gSize := by
    have h1 : 1 * gSize ≤ (E.length + 1) * gSize := Nat.mul_le_mul_right gSize (by omega)
    rwa [Nat.one_mul] at h1
  have ha_mem : a.mem = c.mem := by rw [ha]; wram_simp
  have ha_cg : CGArgs EC a st f₀ S.adj.length 0 f₂ := by
    rw [ha]; exact cgArgs_of_set c st f₀ S.adj.length 0 f₂
  obtain ⟨d, hd_exec, y_cg, hd_eq, hreg_d, hspec_cg⟩ :=
    run_compactGraph hwf hV hS (ha_mem ▸ hc.base_mem) (by omega)
      (fun p hp => by rw [ha_mem]; exact hc.zero_f1 p (by omega)) ha_cg
      (hfit.of_le (by dsimp only [gSize] at hgs_le_all ⊢; unfold critMemBound; omega))
  refine ⟨d, hd_exec, y_cg, hd_eq, fun r hr => ?_, hspec_cg⟩
  rw [hreg_d r (fun j h => by have := congrArg Fin.val h; simp only [cgBank] at this; omega), ha]
  have hne : ∀ j : Fin 24, r ≠ cgBank EC j := fun j h => by
    have := congrArg Fin.val h; simp only [cgBank] at this; omega
  simp only [Data.set, Function.update_of_ne (hne _)]

/-- Specification of `graphGCode`: compacts the un-deleted graph `G` and populates `essG`. -/
private theorem graphGCode_exec {EC : EssCallee} {w st ℓ capE eBase f₀ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ} (c : Data (regs EC))
    (hEC : EssCalleeSpec EC) (hw : 2 ≤ w)
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hS : HoldsState m₀ st ℓ capE f₀ S)
    (hfit : Fits w (f₀ + critMemBound EC S E))
    (hc : AllocInv EC st eBase f₀ S E m₀ c) :
    ∃ u, ExecWithin w (graphGCode EC) c u
        (essGraphTime EC S.adj S.alive S.terminals S.nonterminals +
          20 * Algorithm.numEdges S.adj + 13 * S.alive.length + 11 * S.terminals.length +
          (11 * S.terminals.length + 22) * S.nonterminals.length + 70) ∧
      EdgeLoopInv EC st eBase f₀ S E m₀ 0 u := by
  set n := S.adj.length; set k := S.terminals.length; set ntLen := S.nonterminals.length
  set cells := ntLen * k; set f₁ := f₀ + 2 * n + ntLen; set f₂ := f₁ + (E.length + 2) * cells
  refine WP.exists_execWithin ?_; unfold graphGCode
  wram_exec [hc.fixed.st_eq, hc.fixed.alive_idx_eq, hc.fixed.n_eq, hc.fr_eq]
  refine WP.name fun a ha => ?_
  have ha_fr : (a.comap (cgBank EC)).regs BuildCompactGraph.rFr = f₂ := by
    rw [ha]; exact (cgArgs_of_set c st f₀ n 0 f₂).rFr_eq
  refine WP.of_spec (graphGCode_cg_call hwf hV hS hfit hc ha)
    fun d ⟨y_cg, hd_eq, hd_caller, hspec_cg⟩ => ?_
  have hd_mem_eq : d.mem = y_cg.mem := congrArg Data.mem hd_eq
  have hd_cg_reg : ∀ j, d.regs (cgBank EC j) = y_cg.regs j := fun j =>
    congrFun (congrArg Data.regs hd_eq) j
  have hd_fr : d.regs (cgBank EC BuildCompactGraph.rFr) =
      f₂ + graphSize S.alive.length k (edgeCount (compactAdj S.adj S.alive)) := by
    rw [hd_cg_reg, hspec_cg.fr_eq, ha_fr, deleteArc_of_ge le_rfl]
  have hd_lt_f2 : ∀ p < f₂, d.mem p = c.mem p := fun p hp => by
    rw [hd_mem_eq, hspec_cg.frame.eq_of_lt (by rw [ha_fr]; exact hp), Data.comap_mem, ha]; wram_simp
  have d_r (r : Fin (regs EC)) (h0 : r.val < 22 := by dsimp only; decide) := hd_caller r h0
  wram_exec [hd_fr, (hd_cg_reg BuildCompactGraph.rG).trans (by rw [hspec_cg.g_eq, ha_fr]),
    (d_r rAlivePtr).trans hc.fixed.alive_ptr_eq, (d_r rAliveIdx).trans hc.fixed.alive_idx_eq,
    (d_r rTermIdx).trans hc.fixed.term_idx_eq, (d_r rNtBase).trans hc.fixed.nt_base_eq,
    (d_r rNtLen).trans hc.fixed.nt_len_eq, (d_r rK).trans hc.fixed.k_eq,
    (d_r rEssG).trans hc.fixed.essG_eq]
  refine WP.name fun e he => ?_
  have he_fe : FEArgs EC e f₂ (aliveBase st) f₀ (f₀ + n) (f₀ + 2 * n) ntLen k f₁
      (d.regs (cgBank EC BuildCompactGraph.rFr)) := by
    rw [he, ← hd_fr]
    exact feArgs_of_set d f₂ (aliveBase st) f₀ (f₀ + n) (f₀ + 2 * n) ntLen k f₁
      (d.regs (cgBank EC BuildCompactGraph.rFr))
  refine WP.of_spec (graphGCode_fe_call hEC hw hwf hV hS hfit hc
      (by rw [hd_mem_eq]
          have hdel : Algorithm.deleteArc S.adj n 0 = S.adj := deleteArc_of_ge le_rfl
          simpa only [hspec_cg.g_eq, ha_fr, hdel, f₂, f₁, cells, ntLen, k, n] using
            hspec_cg.holdsGraph)
      (by rw [hd_mem_eq, hd_cg_reg]; exact hspec_cg.zero_above)
      (by rw [he]; wram_simp) hd_fr hd_lt_f2 he_fe) fun g ⟨y_fe, hg_eq, hreg_g, hspec_fe⟩ => ?_
  have hg_caller := caller_eq_after_fe (fun r hr => hd_caller r (by omega)) he hreg_g
  wram_exec [
    (hg_caller _ (by dsimp only [rEssDel]; decide) (by dsimp only [rEssDel]; decide)).trans
      hc.fixed.essDel_eq,
    (hg_caller _ (by dsimp only [rEBase]; decide) (by dsimp only [rEBase]; decide)).trans
      hc.fixed.eBase_eq]
  exact ⟨by dsimp only [k, ntLen]; omega,
    graphGCode_post_inv hwf hV hc (by rw [he]; wram_simp) hg_eq hd_fr hd_lt_f2 he_fe.rDst_eq
      he_fe.rFr_eq hspec_fe hg_caller⟩

/-- Helper: invokes `ComputeCrt` via `ccBank` on the completed `essG` and `essDel` tables. -/
private theorem exec_cc_call {EC : EssCallee} {w st eBase f₀ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ}
    {v p : Data (regs EC)}
    (hE_le : eBase + 2 * E.length ≤ f₀) (hfit : Fits w (f₀ + critMemBound EC S E))
    (hv : EdgeLoopInv EC st eBase f₀ S E m₀ E.length v)
    (hp : p = (((((v.set (ccBank EC ComputeCrt.rELen) E.length).set
      (ccBank EC ComputeCrt.rCells) (S.nonterminals.length * S.terminals.length)).set
      (ccBank EC ComputeCrt.rEssG) (f₀ + 2 * S.adj.length + S.nonterminals.length)).set
      (ccBank EC ComputeCrt.rEssDel)
        (f₀ + 2 * S.adj.length + S.nonterminals.length +
          S.nonterminals.length * S.terminals.length)).set
      (ccBank EC ComputeCrt.rCrt)
        (f₀ + 2 * S.adj.length + S.nonterminals.length +
          (E.length + 1) * (S.nonterminals.length * S.terminals.length)))) :
    let f₁ := f₀ + 2 * S.adj.length + S.nonterminals.length
    let cells := S.nonterminals.length * S.terminals.length
    ∃ y, ExecWithin w (ComputeCrt.program.rename (ccBank EC)) p y
        ((18 * cells + 7) * E.length + 6) ∧
      ∃ y_cc, y.comap (ccBank EC) = y_cc ∧
        (∀ r, (∀ j, ccBank EC j ≠ r) → y.regs r = p.regs r) ∧
        HoldsCrtTable y_cc.mem (f₁ + (E.length + 1) * cells) S.nonterminals S.terminals
          (S.criticalityCost E) ∧
        MemUnchangedOutside p.mem y_cc.mem (f₁ + (E.length + 1) * cells)
          (f₁ + (E.length + 1) * cells + cells) := by
  intro f₁ cells
  set f₂ := f₁ + (E.length + 2) * cells
  have hp_mem : p.mem = v.mem := by rw [hp]; wram_simp
  have hp_cc : CCArgs EC p E.length cells f₁ (f₁ + cells) (f₁ + (E.length + 1) * cells) := by
    rw [hp]; exact ccArgs_of_set v E.length cells f₁ (f₁ + cells) (f₁ + (E.length + 1) * cells)
  have hdisj_g : f₁ + cells ≤ f₁ + (E.length + 1) * cells := by
    have h1 := Nat.mul_le_mul_right cells (show 1 ≤ E.length + 1 by omega)
    rw [Nat.one_mul] at h1; omega
  have hdisj_d : f₁ + cells + E.length * cells ≤ f₁ + (E.length + 1) * cells := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hcrt_hi : f₁ + (E.length + 1) * cells + cells = f₂ := by
    dsimp only [f₂]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have hf_1 : Fits w 1 := hfit.of_le (by
    have h1 := Nat.mul_le_mul_right
      (graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj))
      (show 1 ≤ E.length + 1 by omega)
    rw [Nat.one_mul] at h1; unfold critMemBound graphSize at *; omega)
  have hp_essDel : HoldsEssDelTable (p.comap (ccBank EC)).mem (f₁ + cells) E
      S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v) := by
    refine ⟨fun j hj => ?_⟩
    rw [Data.comap_mem, hp_mem]
    have heq : f₁ + cells + j * cells = f₁ + (j + 1) * cells := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [heq]; exact hv.holds_essDel j hj hj
  obtain ⟨y_cc, he_cc, hcrt_cc, hframe_cc⟩ :=
    ComputeCrt.exec (p.comap (ccBank EC))
      (by rw [Data.comap_mem, hp_mem]; exact hv.holds_essG) hp_essDel
      (fun q hq1 hq2 => by
        rw [Data.comap_mem, hp_mem]
        exact hv.zero_rem q hq1 (by dsimp only [f₂, f₁, cells] at hcrt_hi hq2 ⊢; omega))
      hdisj_g hdisj_d hp_cc.rELen_eq hp_cc.rCells_eq hp_cc.rEssG_eq hp_cc.rEssDel_eq hp_cc.rCrt_eq
      (by rw [hcrt_hi]
          exact hfit.of_le (by dsimp only [f₂, f₁, cells]; unfold critMemBound; omega))
      (hfit.of_le (by omega)) hf_1
  obtain ⟨y, hy_exec, hy_eq, hreg_y⟩ :=
    ExecWithin.rename_post (ccBank_inj EC) (Q := fun y => y = y_cc) ⟨y_cc, he_cc, rfl⟩
  exact ⟨y, hy_exec, y_cc, hy_eq, hreg_y, hcrt_cc, by simpa only [Data.comap_mem] using hframe_cc⟩

/-- Helper: proves the memory-frame and `ZeroAbove` postconditions of `Criticality.Spec`. -/
private theorem exec_post_frame_zero {EC : EssCallee} {st ℓ capE eBase : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {x v y : Data (regs EC)} {y_cc : Data 14}
    (hS : HoldsState x.mem st ℓ capE (x.regs rFr) S)
    (hv : EdgeLoopInv EC st eBase (x.regs rFr) S E x.mem E.length v)
    (hy_mem_eq : y.mem = y_cc.mem) (hy_fr : y.regs rFr = v.regs rFr)
    (hframe_cc : MemUnchangedOutside v.mem y_cc.mem
      (x.regs rFr + 2 * S.adj.length + S.nonterminals.length +
        (E.length + 1) * (S.nonterminals.length * S.terminals.length))
      (x.regs rFr + 2 * S.adj.length + S.nonterminals.length +
        (E.length + 1) * (S.nonterminals.length * S.terminals.length) +
        S.nonterminals.length * S.terminals.length)) :
    MemUnchangedOutside x.mem y.mem (x.regs rFr) (y.regs rFr) ∧ ZeroAbove y.mem (y.regs rFr) := by
  set f₀ := x.regs rFr; set cells := S.nonterminals.length * S.terminals.length
  set f₁ := f₀ + 2 * S.adj.length + S.nonterminals.length; set f₂ := f₁ + (E.length + 2) * cells
  have hcrt_hi : f₁ + (E.length + 1) * cells + cells = f₂ := by
    dsimp only [f₂]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have hy_ge_f2 : ∀ q, f₂ ≤ q → y.mem q = v.mem q := fun q hq => by
    rw [hy_mem_eq, hframe_cc.eq_of_ge (by dsimp only [f₂, f₁, cells] at hcrt_hi hq ⊢; omega)]
  have hfr := hv.fr_ge
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · by_cases h1 : q < f₀
    · rw [hy_mem_eq, hframe_cc.eq_of_lt (by dsimp only [f₁, cells]; omega)]
      exact hv.base_mem.mem_below q h1
    · have h2 : v.regs rFr ≤ q := by rw [hy_fr] at hq; omega
      have hq_f2 : f₂ ≤ q := by dsimp only [f₂, f₁, cells] at hfr ⊢; omega
      have hz_y : y.mem q = 0 := by rw [hy_ge_f2 q hq_f2]; exact hv.zero_above q h2
      have hz_x : x.mem q = 0 := hS.zero_above q (by dsimp only [f₂, f₁, cells] at hq_f2; omega)
      exact hz_y.trans hz_x.symm
  · rw [hy_fr] at hq
    rw [hy_ge_f2 q (by dsimp only [f₂, f₁, cells] at hfr ⊢; omega)]
    exact hv.zero_above q hq

/-- Helper: constructs `Criticality.Spec` from the `EdgeLoopInv` and `ComputeCrt` postconditions. -/
private theorem exec_post_spec {EC : EssCallee} {st ℓ capE eBase : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {x v y : Data (regs EC)} {y_cc : Data 14}
    (hS : HoldsState x.mem st ℓ capE (x.regs rFr) S)
    (hst : x.regs rSt = st) (heBase : x.regs rEBase = eBase)
    (hv : EdgeLoopInv EC st eBase (x.regs rFr) S E x.mem E.length v)
    (hy_eq : y.comap (ccBank EC) = y_cc)
    (hy_caller : ∀ r : Fin (regs EC), r.val < 22 → y.regs r = v.regs r)
    (hcrt_cc : HoldsCrtTable y_cc.mem
      (x.regs rFr + 2 * S.adj.length + S.nonterminals.length +
        (E.length + 1) * (S.nonterminals.length * S.terminals.length))
      S.nonterminals S.terminals (S.criticalityCost E))
    (hframe_cc : MemUnchangedOutside v.mem y_cc.mem
      (x.regs rFr + 2 * S.adj.length + S.nonterminals.length +
        (E.length + 1) * (S.nonterminals.length * S.terminals.length))
      (x.regs rFr + 2 * S.adj.length + S.nonterminals.length +
        (E.length + 1) * (S.nonterminals.length * S.terminals.length) +
        S.nonterminals.length * S.terminals.length)) :
    Spec EC x y S E := by
  set f₀ := x.regs rFr; set cells := S.nonterminals.length * S.terminals.length
  set f₁ := f₀ + 2 * S.adj.length + S.nonterminals.length; set f₂ := f₁ + (E.length + 2) * cells
  have y_r (r : Fin (regs EC)) (h0 : r.val < 22 := by dsimp only; decide) := hy_caller r h0
  have hy_mem_eq : y.mem = y_cc.mem := congrArg Data.mem hy_eq
  have hy_fr : y.regs rFr = v.regs rFr := y_r rFr
  have hy_crt : y.regs rCrt = f₁ + (E.length + 1) * cells := (y_r rCrt).trans hv.fixed.crt_eq
  have hy_essG : y.regs rEssG = f₁ := (y_r rEssG).trans hv.fixed.essG_eq
  have hy_essDel : y.regs rEssDel = f₁ + cells := (y_r rEssDel).trans hv.fixed.essDel_eq
  have hy_ntBase : y.regs rNtBase = f₀ + 2 * S.adj.length := (y_r rNtBase).trans hv.fixed.nt_base_eq
  have hdisj_g : f₁ + cells ≤ f₁ + (E.length + 1) * cells := by
    have h1 := Nat.mul_le_mul_right cells (show 1 ≤ E.length + 1 by omega)
    rw [Nat.one_mul] at h1; omega
  have hdisj_d : f₁ + cells + E.length * cells ≤ f₁ + (E.length + 1) * cells := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hcrt_hi : f₁ + (E.length + 1) * cells + cells = f₂ := by
    dsimp only [f₂]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have hy_lt_crt : ∀ q < f₁ + (E.length + 1) * cells, y.mem q = v.mem q := fun q hq => by
    rw [hy_mem_eq, hframe_cc.eq_of_lt hq]
  have hv_essDel : HoldsEssDelTable v.mem (f₁ + cells) E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v) := by
    refine ⟨fun j hj => ?_⟩
    have heq : f₁ + cells + j * cells = f₁ + (j + 1) * cells := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [heq]; exact hv.holds_essDel j hj hj
  obtain ⟨hframe, hzero⟩ := exec_post_frame_zero hS hv hy_mem_eq hy_fr hframe_cc
  exact ⟨by rw [y_r rSt, hv.fixed.st_eq, hst], by rw [y_r rEBase, hv.fixed.eBase_eq, heBase],
    by rw [y_r rELen, hv.fixed.eLen_eq], by rw [y_r rAliveIdx, hv.fixed.alive_idx_eq],
    by rw [y_r rTermIdx, hv.fixed.term_idx_eq], hy_ntBase, by rw [y_r rNtLen, hv.fixed.nt_len_eq],
    hy_essG, by rw [hy_essDel, hy_essG],
    by rw [hy_crt, hy_essDel]; dsimp only [f₁, cells]; rw [Nat.add_mul, Nat.one_mul]; omega,
    by rw [hy_crt, hy_fr]; have hfr := hv.fr_ge; dsimp only [f₂, f₁, cells] at hcrt_hi hfr ⊢; omega,
    by rw [hy_fr]; have h1 := hv.fr_le; rw [List.take_length] at h1
       unfold critMemBound essAllMem; omega,
    by rw [hy_ntBase]; exact hv.base_mem.nonterms.frame fun q _ hq =>
         hy_lt_crt q (by dsimp only [f₁, cells] at hq ⊢; omega),
    by rw [hy_essG]; exact hv.holds_essG.frame fun q _ hq =>
         hy_lt_crt q (by dsimp only [f₁, cells] at hdisj_g hq ⊢; omega),
    by rw [hy_essDel]; exact hv_essDel.frame fun q _ hq =>
         hy_lt_crt q (by dsimp only [f₁, cells] at hdisj_d hq ⊢; omega),
    by rw [hy_crt, hy_mem_eq]; exact hcrt_cc, hframe, hzero⟩

/-- Execution specification of `Criticality.program EC`: computes the essential-terminal tables
for `G` and every `G ∖ e_i` (`e_i ∈ E`) and the exact criticality costs `S.criticalityCost E`,
in `critTimeBound EC S E` instructions and `critMemBound EC S E` words of frontier growth. -/
theorem exec {EC : EssCallee} {w st ℓ capE eBase : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} (x : Data (regs EC))
    (hEC : EssCalleeSpec EC) (hw : 2 ≤ w)
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hS : HoldsState x.mem st ℓ capE (x.regs rFr) S)
    (hE : HoldsPairs x.mem eBase E) (hE_le : eBase + 2 * E.length ≤ x.regs rFr)
    (hst : x.regs rSt = st) (heBase : x.regs rEBase = eBase) (heLen : x.regs rELen = E.length)
    (hfit : Fits w (x.regs rFr + critMemBound EC S E)) :
    ∃ y, ExecWithin w (program EC) x y (critTimeBound EC S E) ∧
      Spec EC x y S E := by
  refine WP.exists_execWithin ?_; unfold program
  refine WP.seq (WP.of_spec (allocCode_exec x hwf hS hst heBase heLen hfit) fun c hc =>
    WP.seq (WP.of_spec (graphGCode_exec c hEC hw hwf hV hS hfit hc) fun u hE0 =>
      WP.seq (WP.of_spec (edgeLoop_exec hEC hw hwf hV hS hE hE_le hfit hE0) fun v hv => ?_)))
  wram_exec [hv.fixed.eLen_eq, hv.fixed.cells_eq, hv.fixed.essG_eq, hv.fixed.essDel_eq,
    hv.fixed.crt_eq]
  refine WP.name fun p hp => ?_
  have hp_mem : p.mem = v.mem := by rw [hp]; wram_simp
  refine WP.of_spec (exec_cc_call hE_le hfit hv hp)
    fun y ⟨y_cc, hy_eq, hreg_y, hcrt_cc, hframe_cc⟩ => ?_
  have hy_caller : ∀ r : Fin (regs EC), r.val < 22 → y.regs r = v.regs r := fun r hr => by
    rw [hreg_y r (fun j h => by have := congrArg Fin.val h; simp only [ccBank] at this; omega), hp]
    have hne : ∀ j : Fin 14, r ≠ ccBank EC j := fun j h => by
      have := congrArg Fin.val h; simp only [ccBank] at this; omega
    simp only [Data.set, Function.update_of_ne (hne _)]
  have htime_le : E.length * (20 * Algorithm.numEdges S.adj + 13 * S.alive.length +
      11 * S.terminals.length + (11 * S.terminals.length + 22) * S.nonterminals.length + 74) ≤
      E.length * (20 * Algorithm.numEdges S.adj + 13 * S.alive.length +
        11 * S.terminals.length + (11 * S.terminals.length + 22) * S.nonterminals.length + 75) :=
    Nat.mul_le_mul_left E.length (by omega)
  refine ⟨by unfold critTimeBound essAllTime; rw [Nat.add_mul E.length 1, Nat.one_mul]; omega,
    exec_post_spec hS hst heBase hv hy_eq hy_caller hcrt_cc (by rwa [hp_mem] at hframe_cc)⟩

end Criticality

end Papers.arxiv_2608_30945.RAM.SafeEdge

end
