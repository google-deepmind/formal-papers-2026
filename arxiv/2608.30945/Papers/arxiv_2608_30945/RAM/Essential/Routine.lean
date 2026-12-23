/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Structured
public import Papers.arxiv_2608_30945.RAM.Bridge.Essential
public import Papers.arxiv_2608_30945.RAM.Call.Flow
public import Papers.arxiv_2608_30945.RAM.Essential.Layout
public import Papers.arxiv_2608_30945.RAM.Essential.ReachDecode
import CslibFrontier.Computability.WordRAM.Call
import Papers.arxiv_2608_30945.Cuts.Essential
import Papers.arxiv_2608_30945.RAM.Essential.Network
import Papers.arxiv_2608_30945.RAM.Essential.Reach

/-!
# Word-RAM routine for the essential terminals of a vertex

Combines the three stages of Proposition 3.2 on a graph already held in memory (`HoldsGraph`):
1. `writeEssentialNetworkCode` (`Network.lean`): write `len :: I.encode` for
   `I = essentialFlowInstance adj ts v` at `b = fr + 2 * n + 2` in `O(n + m + k)` instructions.
2. `callFlow F` (`Call/Flow.lean`): run the [BCKLPPSS23] minimum-cost flow program `F.P` in the
   isolated window `[b, b + 2 ^ w_P)` to obtain an integral minimum-cost flow answer.
3. `reachEssentialCode` (`Reach.lean`): decode the flow, run reverse-residual BFS, and write the
   list of essential terminals of `v` at the frontier in `O(n + m + k)` instructions.

This routine is the shared interface for `Proposition.lean` as well as higher-level routines that
query essential terminals across multiple vertices or graphs.

## Main definitions

* `essRoutineRegs F`: register count `flowRegs F + 20`.
* `EssReg.rG`, `EssReg.rV`, `EssReg.rFr`, `EssReg.rOut`: input/output registers.
* `essRoutineFootprint F adj ts v`: scratch space past `fr` needed by one call.
* `essentialRoutineCode F`: the deterministic structured word-RAM routine.
* `EssRoutinePost`: postcondition giving `Nodup`, vertex bounds, `IsEssential` equivalence,
  frontier movement, frame, and zero tail.

## Main results

* `isRandFree_essentialRoutineCode`: `essentialRoutineCode F` uses no `rand` instruction.
* `essentialRoutineCode_spec`, `essentialRoutineCode_spec_rename`: full specification with
  explicit time bound `C_P * (timeBound F.K F.ε I + I.encode.length + 1) + O(n + m + k)`.

## References

* [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg,
  S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*,
  FOCS 2023; arXiv:2309.16629v1.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM MinCostFlow

/-! ## Register layout -/

/-- Total number of registers used by `essentialRoutineCode F`. -/
@[expose] def essRoutineRegs (F : FlowOracle) : ℕ :=
  flowRegs F + 20

namespace EssReg

variable (F : FlowOracle)

/-- Embed a register of `callFlow F` into the lower `flowRegs F` registers. -/
@[expose] def flow (q : Fin (flowRegs F)) : Fin (essRoutineRegs F) :=
  q.castAdd 20

/-- Embed a register of `reachEssentialCode` (`Fin 20`) into the upper 20 registers. -/
@[expose] def reach (q : Fin 20) : Fin (essRoutineRegs F) :=
  ⟨flowRegs F + q.val, by unfold essRoutineRegs; omega⟩

/-- Embed a register of `writeEssentialNetworkCode` (`Fin 16`) into the upper 20 registers. -/
@[expose] def net (q : Fin 16) : Fin (essRoutineRegs F) :=
  ⟨flowRegs F + q.val, by unfold essRoutineRegs; omega⟩

/-- Input/preserved register holding the graph base address `g`. -/
@[expose] def rG : Fin (essRoutineRegs F) := reach F ReachReg.rG

/-- Input/preserved register holding the query vertex `v`. -/
@[expose] def rV : Fin (essRoutineRegs F) := reach F ReachReg.rV

/-- Input/output register holding the memory frontier `fr` (advanced past the output list). -/
@[expose] def rFr : Fin (essRoutineRegs F) := reach F ReachReg.rFr

/-- Output register holding the base address of the length-prefixed essential-terminals list. -/
@[expose] def rOut : Fin (essRoutineRegs F) := reach F ReachReg.rOut

/-- `EssReg.flow F` is injective. -/
theorem flow_injective : Function.Injective (flow F) :=
  Fin.castAdd_injective (flowRegs F) 20

/-- `EssReg.reach F` is injective. -/
theorem reach_injective : Function.Injective (reach F) := by
  intro a b h
  have hv : flowRegs F + a.val = flowRegs F + b.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- `EssReg.net F` is injective. -/
theorem net_injective : Function.Injective (net F) := by
  intro a b h
  have hv : flowRegs F + a.val = flowRegs F + b.val := congrArg Fin.val h
  exact Fin.ext (by omega)

end EssReg

/-! ## Routine code -/

/-- Copy `(rG, rV, rFr)` into `writeEssentialNetworkCode`'s input registers without clobbering. -/
private def essPrepNetCode (F : FlowOracle) : Code Basis.standard (essRoutineRegs F) :=
  .seq (.op (.copy (EssReg.net F NetReg.rFr) (EssReg.rFr F)))
  (.seq (.op (.copy (EssReg.net F NetReg.rV) (EssReg.rV F)))
        (.op (.copy (EssReg.net F NetReg.rG) (EssReg.rG F))))

/-- Restore `(rG, rV)` to the upper bank and copy `b` into `FlowReg.base F`. -/
private def essPrepFlowCode (F : FlowOracle) : Code Basis.standard (essRoutineRegs F) :=
  .seq (.op (.copy (EssReg.rG F) (EssReg.net F NetReg.rG)))
  (.seq (.op (.copy (EssReg.rV F) (EssReg.net F NetReg.rV)))
        (.op (.copy (EssReg.flow F (FlowReg.base F)) (EssReg.net F NetReg.rFr))))

/-- Set `rAns := FlowReg.outAddr F` and advance `rFr := b + (1 <<< w_P)` past the flow window. -/
private def essPrepReachCode (F : FlowOracle) : Code Basis.standard (essRoutineRegs F) :=
  .seq (.op (.copy (EssReg.reach F ReachReg.rAns) (EssReg.flow F (FlowReg.outAddr F))))
  (.seq (.op (.const (EssReg.reach F ReachReg.rA) 1))
  (.seq (.op (.bin .shiftLeft (EssReg.reach F ReachReg.rA)
          (EssReg.reach F ReachReg.rA) (EssReg.flow F (FlowReg.width F))))
        (.op (.bin .add (EssReg.reach F ReachReg.rFr)
          (EssReg.flow F (FlowReg.base F)) (EssReg.reach F ReachReg.rA)))))

/-- Complete word-RAM routine computing the essential terminals of vertex `v` in a held graph
`(adj, ts)` using one call of `callFlow F` and linear-time pre/post-processing. -/
def essentialRoutineCode (F : FlowOracle) : Code Basis.standard (essRoutineRegs F) :=
  .seq (essPrepNetCode F)
  (.seq (writeEssentialNetworkCode.rename (EssReg.net F))
  (.seq (essPrepFlowCode F)
  (.seq ((callFlow F).rename (EssReg.flow F))
  (.seq (essPrepReachCode F)
        (reachEssentialCode.rename (EssReg.reach F))))))

/-- `essentialRoutineCode F` uses no `rand` instruction. -/
theorem isRandFree_essentialRoutineCode (F : FlowOracle) : (essentialRoutineCode F).IsRandFree :=
  ⟨⟨trivial, trivial, trivial⟩,
    isRandFree_rename (EssReg.net F) isRandFree_writeEssentialNetworkCode,
    ⟨trivial, trivial, trivial⟩,
    isRandFree_rename (EssReg.flow F) (isRandFree_callFlow F),
    ⟨trivial, trivial, trivial, trivial⟩,
    isRandFree_rename (EssReg.reach F) isRandFree_reachEssentialCode⟩

/-! ## Footprint, overhead, and postcondition -/

/-- Total scratch and output footprint past `fr` needed by one call of `essentialRoutineCode F`. -/
@[expose] def essRoutineFootprint (F : FlowOracle) (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    ℕ :=
  2 * adj.length + 2 + 2 ^ wordSize F.c (essentialFlowInstance adj ts v).encode +
    reachScratchSize adj.length (edgeCount adj) ts.length + ts.length + 2

/-- Explicit linear overhead `O(n + m + k)` of `essentialRoutineCode F` outside the flow call. -/
@[expose] def essRoutineOverhead (n m k : ℕ) : ℕ :=
  257 * n + 152 * m + 176 * k + 527

/-- Postcondition of `essentialRoutineCode F`: the output list at `EssReg.rOut F` contains the
exact essential terminals of `v` without duplicates, the frontier advances past the output list
within `essRoutineFootprint`, memory below `fr` is preserved, and memory at or above the new
frontier is `0`. -/
structure EssRoutinePost (F : FlowOracle) (adj : List (List ℕ)) (ts : List ℕ)
    (g v fr : ℕ) (hv : v < adj.length) (mem₀ : ℕ → ℕ) (y : Data (essRoutineRegs F)) : Prop where
  /-- The output list contains no duplicate terminals. -/
  out_nodup : (outputList y.mem (y.regs (EssReg.rOut F))).Nodup
  /-- Every entry of the output list is a valid vertex index `< adj.length`. -/
  out_lt : ∀ t ∈ outputList y.mem (y.regs (EssReg.rOut F)), t < adj.length
  /-- Every entry of the output list belongs to `ts`. -/
  out_subset_ts : ∀ t ∈ outputList y.mem (y.regs (EssReg.rOut F)), t ∈ ts
  /-- The output list has length at most `ts.length`. -/
  out_length_le : (outputList y.mem (y.regs (EssReg.rOut F))).length ≤ ts.length
  /-- Membership in the output list characterizes `IsEssential` for `v`. -/
  out_mem_iff : ∀ t : Fin adj.length,
    (t : ℕ) ∈ outputList y.mem (y.regs (EssReg.rOut F)) ↔
      IsEssential (graphOf adj) (terminalSetOf adj.length ts) t ⟨v, hv⟩
  /-- Register `rG` still holds the graph base address `g`. -/
  reg_g : y.regs (EssReg.rG F) = g
  /-- Register `rV` still holds the query vertex `v`. -/
  reg_v : y.regs (EssReg.rV F) = v
  /-- The output list starts at or above the input frontier `fr`. -/
  out_ge : fr ≤ y.regs (EssReg.rOut F)
  /-- Register `rFr` points immediately after the output list. -/
  fr_eq : y.regs (EssReg.rFr F) =
    y.regs (EssReg.rOut F) + 1 + (outputList y.mem (y.regs (EssReg.rOut F))).length
  /-- The new frontier stays within `fr + essRoutineFootprint F adj ts v`. -/
  fr_le : y.regs (EssReg.rFr F) ≤ fr + essRoutineFootprint F adj ts v
  /-- Every memory cell strictly below `fr` is unchanged. -/
  mem_frame : ∀ a, a < fr → y.mem a = mem₀ a
  /-- Every memory cell at or above the new frontier is `0`. -/
  zero_tail : ∀ a, y.regs (EssReg.rFr F) ≤ a → y.mem a = 0

/-! ## Glue-step helper specifications -/

private theorem essReg_ne_of_val {F : FlowOracle} {a b : Fin (essRoutineRegs F)}
    (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem exec_essPrepNet (F : FlowOracle) {W g v fr : ℕ} {x : Data (essRoutineRegs F)}
    (hrG : x.regs (EssReg.rG F) = g) (hrV : x.regs (EssReg.rV F) = v)
    (hrFr : x.regs (EssReg.rFr F) = fr) :
    ∃ y, ExecWithin W (essPrepNetCode F) x y 3 ∧
      y.mem = x.mem ∧
      y.regs (EssReg.net F NetReg.rG) = g ∧
      y.regs (EssReg.net F NetReg.rV) = v ∧
      y.regs (EssReg.net F NetReg.rFr) = fr := by
  let x₁ := x.set (EssReg.net F NetReg.rFr) (x.regs (EssReg.rFr F))
  let x₂ := x₁.set (EssReg.net F NetReg.rV) (x₁.regs (EssReg.rV F))
  let x₃ := x₂.set (EssReg.net F NetReg.rG) (x₂.regs (EssReg.rG F))
  have h1 : ExecWithin (B := Basis.standard) W
      (.op (.copy (EssReg.net F NetReg.rFr) (EssReg.rFr F))) x x₁ 1 := ExecWithin.copy
  have h2 : ExecWithin (B := Basis.standard) W
      (.op (.copy (EssReg.net F NetReg.rV) (EssReg.rV F))) x₁ x₂ 1 := ExecWithin.copy
  have h3 : ExecWithin (B := Basis.standard) W
      (.op (.copy (EssReg.net F NetReg.rG) (EssReg.rG F))) x₂ x₃ 1 := ExecWithin.copy
  have hne_vg : EssReg.net F NetReg.rV ≠ EssReg.net F NetReg.rG := essReg_ne_of_val (by
    simp only [EssReg.net]; omega)
  have hne_frg : EssReg.net F NetReg.rFr ≠ EssReg.net F NetReg.rG := essReg_ne_of_val (by
    simp only [EssReg.net]; omega)
  have hne_frv : EssReg.net F NetReg.rFr ≠ EssReg.net F NetReg.rV := essReg_ne_of_val (by
    simp only [EssReg.net]; omega)
  have hne_rv_nfr : EssReg.rV F ≠ EssReg.net F NetReg.rFr := essReg_ne_of_val (by
    simp only [EssReg.rV, EssReg.reach, EssReg.net, ReachReg.rV]; omega)
  have hne_rg_nv : EssReg.rG F ≠ EssReg.net F NetReg.rV := essReg_ne_of_val (by
    simp only [EssReg.rG, EssReg.reach, EssReg.net, ReachReg.rG]; omega)
  have hne_rg_nfr : EssReg.rG F ≠ EssReg.net F NetReg.rFr := essReg_ne_of_val (by
    simp only [EssReg.rG, EssReg.reach, EssReg.net, ReachReg.rG]; omega)
  refine ⟨x₃, h1.seq (h2.seq h3), rfl, ?_, ?_, ?_⟩
  · simp only [x₃, x₂, x₁, Data.set_regs, Function.update_self, Function.update_of_ne hne_rg_nv,
      Function.update_of_ne hne_rg_nfr, hrG]
  · simp only [x₃, x₂, x₁, Data.set_regs, Function.update_of_ne hne_vg, Function.update_self,
      Function.update_of_ne hne_rv_nfr, hrV]
  · simp only [x₃, x₂, x₁, Data.set_regs, Function.update_of_ne hne_frg,
      Function.update_of_ne hne_frv, Function.update_self, hrFr]

private theorem exec_essPrepFlow (F : FlowOracle) {W g v b : ℕ} {x : Data (essRoutineRegs F)}
    (hrG : x.regs (EssReg.net F NetReg.rG) = g) (hrV : x.regs (EssReg.net F NetReg.rV) = v)
    (hrFr : x.regs (EssReg.net F NetReg.rFr) = b) :
    ∃ y, ExecWithin W (essPrepFlowCode F) x y 3 ∧
      y.mem = x.mem ∧
      y.regs (EssReg.rG F) = g ∧
      y.regs (EssReg.rV F) = v ∧
      y.regs (EssReg.flow F (FlowReg.base F)) = b := by
  let x₁ := x.set (EssReg.rG F) (x.regs (EssReg.net F NetReg.rG))
  let x₂ := x₁.set (EssReg.rV F) (x₁.regs (EssReg.net F NetReg.rV))
  let x₃ := x₂.set (EssReg.flow F (FlowReg.base F)) (x₂.regs (EssReg.net F NetReg.rFr))
  have h1 : ExecWithin (B := Basis.standard) W
      (.op (.copy (EssReg.rG F) (EssReg.net F NetReg.rG))) x x₁ 1 := ExecWithin.copy
  have h2 : ExecWithin (B := Basis.standard) W
      (.op (.copy (EssReg.rV F) (EssReg.net F NetReg.rV))) x₁ x₂ 1 := ExecWithin.copy
  have h3 : ExecWithin (B := Basis.standard) W
      (.op (.copy (EssReg.flow F (FlowReg.base F)) (EssReg.net F NetReg.rFr))) x₂ x₃ 1 :=
    ExecWithin.copy
  have hne_g_fb : EssReg.rG F ≠ EssReg.flow F (FlowReg.base F) := essReg_ne_of_val (by
    simp only [EssReg.rG, EssReg.reach, EssReg.flow, Fin.val_castAdd]
    have := (FlowReg.base F).isLt; omega)
  have hne_v_fb : EssReg.rV F ≠ EssReg.flow F (FlowReg.base F) := essReg_ne_of_val (by
    simp only [EssReg.rV, EssReg.reach, EssReg.flow, Fin.val_castAdd]
    have := (FlowReg.base F).isLt; omega)
  have hne_g_v : EssReg.rG F ≠ EssReg.rV F := essReg_ne_of_val (by
    simp only [EssReg.rG, EssReg.rV, EssReg.reach, ReachReg.rG, ReachReg.rV]; omega)
  have hne_nv_g : EssReg.net F NetReg.rV ≠ EssReg.rG F := essReg_ne_of_val (by
    simp only [EssReg.net, EssReg.rG, EssReg.reach, ReachReg.rG]; omega)
  have hne_nfr_v : EssReg.net F NetReg.rFr ≠ EssReg.rV F := essReg_ne_of_val (by
    simp only [EssReg.net, EssReg.rV, EssReg.reach, ReachReg.rV]; omega)
  have hne_nfr_g : EssReg.net F NetReg.rFr ≠ EssReg.rG F := essReg_ne_of_val (by
    simp only [EssReg.net, EssReg.rG, EssReg.reach, ReachReg.rG]; omega)
  refine ⟨x₃, h1.seq (h2.seq h3), rfl, ?_, ?_, ?_⟩
  · simp only [x₃, x₂, x₁, Data.set_regs, Function.update_of_ne hne_g_fb,
      Function.update_of_ne hne_g_v, Function.update_self, hrG]
  · simp only [x₃, x₂, x₁, Data.set_regs, Function.update_of_ne hne_v_fb,
      Function.update_self, Function.update_of_ne hne_nv_g, hrV]
  · simp only [x₃, x₂, x₁, Data.set_regs, Function.update_self, Function.update_of_ne hne_nfr_v,
      Function.update_of_ne hne_nfr_g, hrFr]

/-- Every `flow` register is distinct from every `reach` register. -/
private theorem essReg_flow_ne_reach (F : FlowOracle) (i : Fin (flowRegs F)) (j : Fin 20) :
    EssReg.flow F i ≠ EssReg.reach F j :=
  essReg_ne_of_val (by
    simp only [EssReg.flow, EssReg.reach, Fin.val_castAdd]; have := i.isLt; omega)

/-- Distinct `reach` register indices embed to distinct `EssReg` registers. -/
private theorem essReg_reach_ne (F : FlowOracle) {i j : Fin 20} (h : i ≠ j) :
    EssReg.reach F i ≠ EssReg.reach F j :=
  fun heq => h (EssReg.reach_injective F heq)

private theorem exec_essPrepReach (F : FlowOracle) {W g v b ansAddr wP : ℕ}
    {x : Data (essRoutineRegs F)}
    (hrG : x.regs (EssReg.rG F) = g) (hrV : x.regs (EssReg.rV F) = v)
    (hbase : x.regs (EssReg.flow F (FlowReg.base F)) = b)
    (hout : x.regs (EssReg.flow F (FlowReg.outAddr F)) = ansAddr)
    (hw : x.regs (EssReg.flow F (FlowReg.width F)) = wP)
    (hfit : Fits W (b + 2 ^ wP)) :
    ∃ y, ExecWithin W (essPrepReachCode F) x y 4 ∧
      y.mem = x.mem ∧
      y.regs (EssReg.reach F ReachReg.rG) = g ∧
      y.regs (EssReg.reach F ReachReg.rV) = v ∧
      y.regs (EssReg.reach F ReachReg.rAns) = ansAddr ∧
      y.regs (EssReg.reach F ReachReg.rFr) = b + 2 ^ wP := by
  have hfit1 : Fits W 1 := hfit.of_le (by have := Nat.one_le_two_pow (n := wP); omega)
  have hfit2 : Fits W (2 ^ wP) := hfit.of_le (Nat.le_add_left _ _)
  let x₁ := x.set (EssReg.reach F ReachReg.rAns) (x.regs (EssReg.flow F (FlowReg.outAddr F)))
  let x₂ := x₁.set (EssReg.reach F ReachReg.rA) 1
  have hx₂_fw : x₂.regs (EssReg.flow F (FlowReg.width F)) = wP := by
    simp only [x₂, x₁, Data.set_regs, Function.update_of_ne (essReg_flow_ne_reach F _ _), hw]
  have hshl_val : BinOp.shiftLeft.eval (x₂.regs (EssReg.reach F ReachReg.rA))
      (x₂.regs (EssReg.flow F (FlowReg.width F))) = 2 ^ wP := by
    simp only [BinOp.eval, x₂, Data.set_regs, Function.update_self, hx₂_fw, Nat.shiftLeft_eq,
      Nat.one_mul]
  let x₃ := x₂.set (EssReg.reach F ReachReg.rA) (2 ^ wP)
  have hx₃_fb : x₃.regs (EssReg.flow F (FlowReg.base F)) = b := by
    simp only [x₃, x₂, x₁, Data.set_regs, Function.update_of_ne (essReg_flow_ne_reach F _ _), hbase]
  let x₄ := x₃.set (EssReg.reach F ReachReg.rFr) (b + 2 ^ wP)
  have h1 : ExecWithin (B := Basis.standard) W (.op (.copy (EssReg.reach F ReachReg.rAns)
      (EssReg.flow F (FlowReg.outAddr F)))) x x₁ 1 := ExecWithin.copy
  have h2 : ExecWithin (B := Basis.standard) W (.op (.const (EssReg.reach F ReachReg.rA) 1))
      x₁ x₂ 1 := ExecWithin.const hfit1
  have h3 : ExecWithin (B := Basis.standard) W (.op (.bin .shiftLeft (EssReg.reach F ReachReg.rA)
      (EssReg.reach F ReachReg.rA) (EssReg.flow F (FlowReg.width F)))) x₂ x₃ 1 := by
    have hb := ExecWithin.bin (w := W) (f := .shiftLeft) (d := EssReg.reach F ReachReg.rA)
      (i := EssReg.reach F ReachReg.rA) (j := EssReg.flow F (FlowReg.width F)) (x := x₂)
      (by rw [hshl_val]; exact hfit2)
    simpa only [hshl_val] using hb
  have h4 : ExecWithin (B := Basis.standard) W (.op (.bin .add (EssReg.reach F ReachReg.rFr)
      (EssReg.flow F (FlowReg.base F)) (EssReg.reach F ReachReg.rA))) x₃ x₄ 1 := by
    have hx₃_ra : x₃.regs (EssReg.reach F ReachReg.rA) = 2 ^ wP := by
      simp only [x₃, Data.set_regs, Function.update_self]
    have hb := ExecWithin.bin (w := W) (f := .add) (d := EssReg.reach F ReachReg.rFr)
      (i := EssReg.flow F (FlowReg.base F)) (j := EssReg.reach F ReachReg.rA) (x := x₃)
      (by simp only [BinOp.eval, hx₃_fb, hx₃_ra]; exact hfit)
    simpa only [BinOp.eval, hx₃_fb, hx₃_ra] using hb
  refine ⟨x₄, h1.seq (h2.seq (h3.seq h4)), rfl, ?_, ?_, ?_,
    by simp only [x₄, Data.set_regs, Function.update_self]⟩
  · dsimp only [x₄, x₃, x₂, x₁, Data.set_regs]
    rw [Function.update_of_ne (essReg_reach_ne F (by decide)),
      Function.update_of_ne (essReg_reach_ne F (by decide)),
      Function.update_of_ne (essReg_reach_ne F (by decide)),
      Function.update_of_ne (essReg_reach_ne F (by decide))]
    exact hrG
  · dsimp only [x₄, x₃, x₂, x₁, Data.set_regs]
    rw [Function.update_of_ne (essReg_reach_ne F (by decide)),
      Function.update_of_ne (essReg_reach_ne F (by decide)),
      Function.update_of_ne (essReg_reach_ne F (by decide)),
      Function.update_of_ne (essReg_reach_ne F (by decide))]
    exact hrV
  · dsimp only [x₄, x₃, x₂, x₁, Data.set_regs]
    rw [Function.update_of_ne (essReg_reach_ne F (by decide)),
      Function.update_of_ne (essReg_reach_ne F (by decide)),
      Function.update_of_ne (essReg_reach_ne F (by decide)), Function.update_self, hout]

/-! ## Main routine specification -/

/-- Stages 0–4 of `essentialRoutineCode F`: build the encoded flow network, invoke the flow oracle,
and load the `reachEssentialCode` inputs. -/
private theorem essRoutine_stage_flow (F : FlowOracle) {W g v fr : ℕ} {adj : List (List ℕ)}
    {ts : List ℕ} {x : Data (essRoutineRegs F)}
    (hg : HoldsGraph x.mem g adj ts) (hval : GraphValid adj ts) (hv : v < adj.length)
    (hrG : x.regs (EssReg.rG F) = g) (hrV : x.regs (EssReg.rV F) = v)
    (hrFr : x.regs (EssReg.rFr F) = fr)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0)
    (hfit_space : Fits W (fr + essRoutineFootprint F adj ts v))
    (hfit_bits : Fits W (essentialFlowInstance adj ts v).bitLength) :
    let n := adj.length; let k := ts.length; let m := edgeCount adj
    let I := essentialFlowInstance adj ts v
    let fr₂ := fr + 2 * n + 2 + 2 ^ wordSize F.c I.encode
    ∃ x₅ T_flow,
      ExecWithin W (.seq (essPrepNetCode F) (.seq (writeEssentialNetworkCode.rename (EssReg.net F))
        (.seq (essPrepFlowCode F) (.seq ((callFlow F).rename (EssReg.flow F))
          (essPrepReachCode F))))) x x₅
        (3 + (92 * n + 39 * m + 45 * k + 248) + 3 + T_flow + 4) ∧
      x₅.regs (EssReg.reach F ReachReg.rG) = g ∧
      x₅.regs (EssReg.reach F ReachReg.rV) = v ∧
      x₅.regs (EssReg.reach F ReachReg.rFr) = fr₂ ∧
      HoldsGraph x₅.mem g adj ts ∧
      I.IsCorrectAnswer (outputList x₅.mem (x₅.regs (EssReg.reach F ReachReg.rAns))) ∧
      x₅.regs (EssReg.reach F ReachReg.rAns) + 1 +
        (outputList x₅.mem (x₅.regs (EssReg.reach F ReachReg.rAns))).length ≤ fr₂ ∧
      (∀ a, a < fr → x₅.mem a = x.mem a) ∧
      (∀ a, fr₂ ≤ a → x₅.mem a = 0) ∧
      (T_flow : ℝ) ≤ (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) := by
  let n := adj.length; let k := ts.length; let m := edgeCount adj
  let I := essentialFlowInstance adj ts v; let b := fr + 2 * n + 2
  let wP := wordSize F.c I.encode
  have hI_val : I.IsValid := essentialFlowInstance_isValid hval.adj_lt hval.terminals_lt hv
  have hlen_I := essentialFlowInstance_encode_length adj ts v
  have hlt_win := FlowOracle.lt_two_pow_wordSize F.c_pos I.encode
  obtain ⟨x₁, h0, hm₁, hng₁, hnv₁, hnfr₁⟩ := exec_essPrepNet F (W := W) hrG hrV hrFr
  have hfit_net : Fits W (fr + 15 * n + 9 * m + 9 * k + 29) :=
    hfit_space.of_le (by
      unfold essRoutineFootprint; dsimp only [n, k, m, I, wP] at hlen_I hlt_win ⊢; omega)
  obtain ⟨x₂, h1, ⟨hng₂, hnv₂, hnfr₂, _, hout₂, hframe₂, hzero₂⟩, _⟩ :=
    ExecWithin.rename_post (EssReg.net_injective F)
      (writeEssentialNetworkCode_spec (x₀ := x₁.comap (EssReg.net F))
        (by rw [Data.comap_mem, hm₁]; exact hg) hval hv hng₁ hnv₁ hnfr₁ hg_le
        (by rw [Data.comap_mem, hm₁]; exact hzero) hfit_net hfit_bits)
  obtain ⟨x₃, h2, hm₃, hrg₃, hrv₃, hbase₃⟩ := exec_essPrepFlow F (W := W) hng₂ hnv₂ hnfr₂
  have hwin_mem : FlowWindow x₃.mem b wP I.encode := by
    rw [hm₃]; obtain ⟨hlen₂, hblk₂⟩ := outputList_eq_iff.mp hout₂
    exact ⟨hlen₂, fun i hi => hblk₂.get i hi, fun a ha _ => hzero₂ a ha⟩
  have hwin_le : b + 2 ^ wP ≤ 2 ^ W := by
    have hltW := fits_iff.mp hfit_space; unfold essRoutineFootprint at hltW
    dsimp only [b, n, k, m, I, wP] at hltW ⊢; omega
  obtain ⟨x₄, T_flow, h3, ⟨hpost₄, hrf₄⟩, hT_flow⟩ :=
    exec_callFlow_rename F (EssReg.flow F) (EssReg.flow_injective F) hI_val hbase₃ hwin_mem hwin_le
  have hrg₄ : x₄.regs (EssReg.rG F) = g := by
    rw [hrf₄ (EssReg.rG F) (fun j => essReg_flow_ne_reach F j ReachReg.rG), hrg₃]
  have hrv₄ : x₄.regs (EssReg.rV F) = v := by
    rw [hrf₄ (EssReg.rV F) (fun j => essReg_flow_ne_reach F j ReachReg.rV), hrv₃]
  have hfit_fr₂ : Fits W (b + 2 ^ wP) := hfit_space.of_le (by
    unfold essRoutineFootprint; dsimp only [b, n, k, m, I, wP]; omega)
  obtain ⟨x₅, h4, hm₅, hrg₅, hrv₅, hans₅, hfr₅⟩ := exec_essPrepReach F (W := W) hrg₄ hrv₄
    hpost₄.base_eq (rfl : x₄.regs (EssReg.flow F (FlowReg.outAddr F)) = _) hpost₄.width_eq hfit_fr₂
  have hfr₂ : ∀ a, a < fr → x₂.mem a = x₁.mem a := hframe₂
  have hz₂ : ∀ a, b + 1 + I.encode.length ≤ a → x₂.mem a = 0 := hzero₂
  have hmem₄ : ∀ a, a < b ∨ b + 2 ^ wP ≤ a → x₄.mem a = x₃.mem a := hpost₄.mem_frame
  have hout₄ : outputList x₄.mem (x₄.regs (EssReg.flow F (FlowReg.outAddr F))) = F.answer I :=
    hpost₄.output_eq
  have hend₄ : x₄.regs (EssReg.flow F (FlowReg.outAddr F)) + (F.answer I).length < b + 2 ^ wP :=
    hpost₄.outAddr_end_lt
  have hframe5 : ∀ a, a < fr → x₅.mem a = x.mem a := fun a ha => by
    rw [hm₅, hmem₄ a (Or.inl (by dsimp only [b]; omega)), hm₃, hfr₂ a ha, hm₁]
  refine ⟨x₅, T_flow, (h0.seq (h1.seq (h2.seq (h3.seq h4)))).mono (by omega), hrg₅, hrv₅, hfr₅,
    hg.frame_below hg_le hframe5,
    by rw [hans₅, hm₅, hout₄]; exact hpost₄.isCorrect,
    by rw [hans₅, hm₅, hout₄]; dsimp only [b, n, wP, I] at hend₄ ⊢; omega, hframe5,
    fun a ha => by
      rw [hm₅, hmem₄ a (Or.inr ha), hm₃]
      exact hz₂ a (by dsimp only [b, n, wP, I] at hlt_win ⊢; omega),
    hT_flow⟩

/-- Convert a `ReachPost` postcondition into `EssRoutinePost`. -/
private theorem essRoutine_post_of_reach (F : FlowOracle) {g v fr : ℕ} {adj : List (List ℕ)}
    {ts : List ℕ} {m₀ m₅ : ℕ → ℕ} {y : Data (essRoutineRegs F)}
    {f : Fin (essentialFlowInstance adj ts v).m → ℤ}
    (hval : GraphValid adj ts) (hv : v < adj.length) (hv_nt : v ∉ ts)
    (hframe5 : ∀ a, a < fr → m₅ a = m₀ a)
    (hpost₅ : ReachPost adj ts g v
      (fr + 2 * adj.length + 2 + 2 ^ wordSize F.c (essentialFlowInstance adj ts v).encode)
      m₅ (y.comap (EssReg.reach F)) f) :
    EssRoutinePost F adj ts g v fr hv m₀ y := by
  let n := adj.length; let k := ts.length; let m := edgeCount adj
  let I := essentialFlowInstance adj ts v
  let b := fr + 2 * n + 2; let wP := wordSize F.c I.encode
  have hout_eq : outputList y.mem (y.regs (EssReg.rOut F)) =
      essentialTerminalsOfFlow adj ts v ((List.finRange I.m).map f) := hpost₅.output_eq
  exact
    { out_nodup := by rw [hout_eq]; exact hval.terminals_nodup.filter _
      out_lt := fun t ht => by
        rw [hout_eq] at ht; exact hval.terminals_lt t (List.mem_filter.mp ht).left
      out_subset_ts := fun t ht => by rw [hout_eq] at ht; exact (List.mem_filter.mp ht).left
      out_length_le := by rw [hout_eq]; exact List.length_filter_le _ _
      out_mem_iff := fun t => by
        rw [hout_eq]
        exact mem_essentialTerminalsOfFlow_iff (v := ⟨v, hv⟩) (t := t)
          hval.adj_lt hval.terminals_sink hval.terminals_lt hv_nt f hpost₅.isMinCost
      reg_g := hpost₅.reg_g
      reg_v := hpost₅.reg_v
      out_ge := by
        rw [show y.regs (EssReg.rOut F) = outListBase (b + 2 ^ wP) n m k from hpost₅.reg_out]
        have := Nat.one_le_two_pow (n := wP)
        unfold outListBase; dsimp only [b]; omega
      fr_eq := hpost₅.reg_fr
      fr_le := by
        have hlen_le : (outputList y.mem (y.regs (EssReg.rOut F))).length ≤ k := by
          rw [hout_eq]; exact List.length_filter_le _ _
        have hro : y.regs (EssReg.rOut F) = outListBase (b + 2 ^ wP) n m k := hpost₅.reg_out
        have hrf : y.regs (EssReg.rFr F) =
            y.regs (EssReg.rOut F) + 1 + (outputList y.mem (y.regs (EssReg.rOut F))).length :=
          hpost₅.reg_fr
        unfold essRoutineFootprint outListBase reachScratchSize at *
        dsimp only [b, n, k, m, I, wP] at hro hrf hlen_le ⊢; omega
      mem_frame := fun a ha => by
        have hmem₅ : ∀ a, a < b + 2 ^ wP → y.mem a = m₅ a := hpost₅.mem_frame
        have := Nat.one_le_two_pow (n := wP)
        rw [hmem₅ a (by dsimp only [b]; omega), hframe5 a ha]
      zero_tail := hpost₅.zero_tail }

/-- Main specification of `essentialRoutineCode F`: given a valid held graph `(adj, ts)` at `g`,
a non-terminal vertex `v < adj.length`, and a zero-initialized frontier `fr`, computes the list of
essential terminals of `v` at `EssReg.rOut F` in time
`flowCallConst F * (timeBound F.K F.ε I + I.encode.length + 1) + essRoutineOverhead n m k`. -/
theorem essentialRoutineCode_spec (F : FlowOracle) {W g v fr : ℕ} {adj : List (List ℕ)}
    {ts : List ℕ} {x : Data (essRoutineRegs F)}
    (hg : HoldsGraph x.mem g adj ts) (hval : GraphValid adj ts)
    (hv : v < adj.length) (hv_nt : v ∉ ts)
    (hrG : x.regs (EssReg.rG F) = g) (hrV : x.regs (EssReg.rV F) = v)
    (hrFr : x.regs (EssReg.rFr F) = fr)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0)
    (hfit_space : Fits W (fr + essRoutineFootprint F adj ts v))
    (hfit_bits : Fits W (essentialFlowInstance adj ts v).bitLength) :
    let n := adj.length
    let k := ts.length
    let m := edgeCount adj
    let I := essentialFlowInstance adj ts v
    ∃ y T, ExecWithin W (essentialRoutineCode F) x y T ∧
      EssRoutinePost F adj ts g v fr hv x.mem y ∧
      (T : ℝ) ≤ (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) +
        (essRoutineOverhead n m k : ℝ) := by
  let n := adj.length; let k := ts.length; let m := edgeCount adj
  let I := essentialFlowInstance adj ts v
  let fr₂ := fr + 2 * n + 2 + 2 ^ wordSize F.c I.encode
  obtain ⟨x₅, T_flow, hpre, hrg₅, hrv₅, hfr₅, hg₅, hcorr₅, hans_end₅, hframe5, hzero₅, hT_flow⟩ :=
    essRoutine_stage_flow F hg hval hv hrG hrV hrFr hg_le hzero hfit_space hfit_bits
  have hfit_reach : Fits W (fr₂ + reachScratchSize n m k + k + 2) :=
    hfit_space.of_le (by unfold essRoutineFootprint; dsimp only [fr₂, n, k, m, I]; omega)
  obtain ⟨y₀, f, h5₀, hpost₅₀⟩ := reachEssentialCode_spec (x := x₅.comap (EssReg.reach F))
    hg₅ hval hv hrg₅ hrv₅ rfl hfr₅ hcorr₅
    (hg_le.trans (by
      have := Nat.one_le_two_pow (n := wordSize F.c (essentialFlowInstance adj ts v).encode)
      omega))
    hans_end₅ hzero₅ hfit_reach
  obtain ⟨y, h5, hpost₅, _⟩ := ExecWithin.rename_post
    (Q := fun d => ReachPost adj ts g v fr₂ x₅.mem d f)
    (EssReg.reach_injective F) ⟨y₀, h5₀, hpost₅₀⟩
  let T := 3 + (92 * n + 39 * m + 45 * k + 248) + 3 + T_flow + 4 +
    (165 * n + 113 * m + 131 * k + 269)
  have hex : ExecWithin W (essentialRoutineCode F) x y T := by
    obtain ⟨_, _, he1⟩ := hpre; obtain ⟨_, _, he2⟩ := h5
    cases he1 with | seq ha hb => cases hb with | seq hb hc => cases hc with | seq hc hd =>
    cases hd with | seq hd he =>
    exact ⟨_, by omega, ha.seq (hb.seq (hc.seq (hd.seq (he.seq he2))))⟩
  have hT_le : (T : ℝ) ≤ (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) +
      (essRoutineOverhead n m k : ℝ) := by
    have hT_eq : (T : ℝ) = (T_flow : ℝ) + (essRoutineOverhead n m k : ℝ) := by
      have hnat : T = T_flow + essRoutineOverhead n m k := by
        dsimp only [T]; unfold essRoutineOverhead; omega
      exact_mod_cast hnat
    linarith
  exact ⟨y, T, hex, essRoutine_post_of_reach F hval hv hv_nt hframe5 hpost₅, hT_le⟩

/-- Postcondition of the renamed essential-terminal routine `(essentialRoutineCode F).rename f`
inside a larger register file: combines `EssRoutinePost` on the mapped callee bank with
preservation of all caller registers outside `Set.range f`. -/
structure EssRoutineRenamePost (F : FlowOracle) {R : ℕ} (f : Fin (essRoutineRegs F) → Fin R)
    (adj : List (List ℕ)) (ts : List ℕ) (g v fr : ℕ) (hv : v < adj.length)
    (x y : Data R) : Prop where
  /-- The essential-terminal routine postcondition holds on the mapped callee register bank. -/
  routine_post : EssRoutinePost F adj ts g v fr hv x.mem (y.comap f)
  /-- Every register outside the range of `f` is preserved. -/
  regs_frame : ∀ i, (∀ j, f j ≠ i) → y.regs i = x.regs i

/-- Renamed specification of `essentialRoutineCode F` for callers embedding it into a larger
register file via an injective map `f : Fin (essRoutineRegs F) → Fin R`. -/
theorem essentialRoutineCode_spec_rename (F : FlowOracle) {R W g v fr : ℕ}
    (f : Fin (essRoutineRegs F) → Fin R) (hf : Function.Injective f)
    {adj : List (List ℕ)} {ts : List ℕ} {x : Data R}
    (hg : HoldsGraph x.mem g adj ts) (hval : GraphValid adj ts)
    (hv : v < adj.length) (hv_nt : v ∉ ts)
    (hrG : x.regs (f (EssReg.rG F)) = g) (hrV : x.regs (f (EssReg.rV F)) = v)
    (hrFr : x.regs (f (EssReg.rFr F)) = fr)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0)
    (hfit_space : Fits W (fr + essRoutineFootprint F adj ts v))
    (hfit_bits : Fits W (essentialFlowInstance adj ts v).bitLength) :
    let n := adj.length
    let k := ts.length
    let m := edgeCount adj
    let I := essentialFlowInstance adj ts v
    ∃ y T, ExecWithin W ((essentialRoutineCode F).rename f) x y T ∧
      EssRoutineRenamePost F f adj ts g v fr hv x y ∧
      (T : ℝ) ≤ (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) +
        (essRoutineOverhead n m k : ℝ) := by
  obtain ⟨y₀, T, hex₀, hpost₀, hT⟩ := essentialRoutineCode_spec F (x := x.comap f)
    hg hval hv hv_nt hrG hrV hrFr hg_le hzero hfit_space hfit_bits
  obtain ⟨y, hex, hpost, hframe⟩ := ExecWithin.rename_post hf ⟨y₀, hex₀, hpost₀⟩
  exact ⟨y, T, hex, ⟨hpost, hframe⟩, hT⟩

end Papers.arxiv_2608_30945.RAM

end
