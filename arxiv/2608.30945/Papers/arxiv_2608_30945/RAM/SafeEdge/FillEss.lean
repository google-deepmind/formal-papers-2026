/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.SafeEdge.Compact

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Papers.arxiv_2608_30945.RAM.Call.Oracle

/-!
# Scattering and filling essential-terminal tables on the word RAM

This file defines the shared resource bounds for criticality computation and two subroutines:

* `ScatterEss`: scatters a length-prefixed essential-terminal list returned by `EssCallee`
  into a `0/1` row of length `k = |T|`.
* `FillEssTable`: invokes `EssCallee` for every non-terminal `v ∈ S.nonterminals` on a compacted
  held graph and scatters the resulting essential-terminal sets into an `nt × k` table.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SafeEdge

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Shared helper lemmas and resource bounds -/

/-- Renaming registers preserves `Code.IsRandFree` (delegates to `RAM.isRandFree_rename`). -/
theorem isRandFree_rename {B : Basis} {r s : ℕ} {f : Fin r → Fin s}
    {c : Code B r} (hc : c.IsRandFree) : (c.rename f).IsRandFree :=
  RAM.isRandFree_rename f hc

/-- Deleting an arc with tail index `≥ adj.length` leaves `adj` unchanged. -/
theorem deleteArc_of_ge {adj : List (List ℕ)} {a b : ℕ} (ha : adj.length ≤ a) :
    Algorithm.deleteArc adj a b = adj := by
  unfold Algorithm.deleteArc
  refine List.ext_getElem (by rw [List.length_modify]) fun i hi _ => ?_
  rw [List.getElem_modify]
  have hne : a ≠ i := by omega
  simp only [hne, ↓reduceIte]

/-- Total essential-routine time across all non-terminals `nt` on the compacted live graph of
`adj`. -/
@[expose] def essGraphTime (EC : EssCallee) (adj : List (List ℕ)) (alive ts nt : List ℕ) : ℕ :=
  (nt.map fun v =>
    EC.timeBound (compactAdj adj alive) (compactTerminals alive ts) (alive.idxOf v)).sum

/-- Total essential-routine frontier growth across all non-terminals `nt` on the compacted live
graph of `adj`. -/
@[expose] def essGraphMem (EC : EssCallee) (adj : List (List ℕ)) (alive ts nt : List ℕ) : ℕ :=
  (nt.map fun v =>
    EC.memBound (compactAdj adj alive) (compactTerminals alive ts) (alive.idxOf v)).sum

/-- Total essential-routine time across `G` and every `G ∖ e_i` for `e_i ∈ E`. -/
@[expose] def essAllTime (EC : EssCallee) (S : Algorithm.GLWState) (E : List (ℕ × ℕ)) : ℕ :=
  essGraphTime EC S.adj S.alive S.terminals S.nonterminals +
    (E.map fun e =>
      essGraphTime EC (Algorithm.deleteArc S.adj e.1 e.2)
        S.alive S.terminals S.nonterminals).sum

/-- Total essential-routine frontier growth across `G` and every `G ∖ e_i` for `e_i ∈ E`. -/
@[expose] def essAllMem (EC : EssCallee) (S : Algorithm.GLWState) (E : List (ℕ × ℕ)) : ℕ :=
  essGraphMem EC S.adj S.alive S.terminals S.nonterminals +
    (E.map fun e =>
      essGraphMem EC (Algorithm.deleteArc S.adj e.1 e.2)
        S.alive S.terminals S.nonterminals).sum

/-- Total frontier growth bound for `Criticality.program EC` on `(S, E)`. -/
@[expose] def critMemBound (EC : EssCallee) (S : Algorithm.GLWState) (E : List (ℕ × ℕ)) : ℕ :=
  2 * S.adj.length + S.nonterminals.length +
    (E.length + 2) * (S.nonterminals.length * S.terminals.length) +
    (E.length + 1) * graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj) +
    essAllMem EC S E

/-- Total instruction bound for `Criticality.program EC` on `(S, E)`. -/
@[expose] def critTimeBound (EC : EssCallee) (S : Algorithm.GLWState) (E : List (ℕ × ℕ)) : ℕ :=
  essAllTime EC S E +
    (E.length + 1) * (20 * Algorithm.numEdges S.adj + 13 * S.alive.length +
      11 * S.terminals.length + (11 * S.terminals.length + 22) * S.nonterminals.length + 75) +
    14 * S.alive.length + 7 * S.terminals.length +
    (18 * (S.nonterminals.length * S.terminals.length) + 7) * E.length + 80

/-! ## `ScatterEss`: scatter compacted essential-terminal list into a `0/1` row -/

namespace ScatterEss

/-- Input: address of length-prefixed `outputList` (preserved). -/
abbrev rOut : Fin 12 := 0
/-- Input: `aliveBase st` (preserved). -/
abbrev rAlivePtr : Fin 12 := 1
/-- Input: `termIdx` base address (preserved). -/
abbrev rTermIdx : Fin 12 := 2
/-- Input: destination row base `rowDst` (preserved). -/
abbrev rRowDst : Fin 12 := 3
/-- Length of the output list. -/
abbrev rLen : Fin 12 := 4
/-- Loop counter `p`. -/
abbrev rP : Fin 12 := 5
/-- Constant `1`. -/
abbrev rOne : Fin 12 := 6
/-- Base `out + 1` of the list elements. -/
abbrev rBase : Fin 12 := 7
/-- Scratch address register. -/
abbrev rAddr : Fin 12 := 8
/-- Compacted terminal index `t'`. -/
abbrev rTPrime : Fin 12 := 9
/-- Original terminal vertex `t`. -/
abbrev rT : Fin 12 := 10
/-- Terminal table index `ti`. -/
abbrev rTi : Fin 12 := 11

/-- Loop body: map `t' = l[p]` to `ti = ts.idxOf alive[t']` and set `rowDst[ti] ← 1`. -/
@[expose] def body : Code .standard 12 := ram[
  rAddr ← rBase + rP;
  rTPrime ← *rAddr;
  rAddr ← rAlivePtr + rTPrime;
  rT ← *rAddr;
  rAddr ← rTermIdx + rT;
  rTi ← *rAddr;
  rAddr ← rRowDst + rTi;
  *rAddr ← rOne;
  rP ← rP + rOne ]

/-- Full routine `ScatterEss`. -/
@[expose] def program : Code .standard 12 := ram[
  rOne ← #1;
  rLen ← *rOut;
  rBase ← rOut + rOne;
  rP ← #0;
  while rP < rLen do [ ⟪body⟫ ] ]

/-- `ScatterEss.program` is `rand`-free. -/
theorem isRandFree : program.IsRandFree := by decide

/-- Loop invariant for `ScatterRow.program`: scatters essential compact terminals into the row
indicator array. -/
private structure LoopInv (out alivePtr termIdx rowDst : ℕ) (S : Algorithm.GLWState)
    (l : List ℕ) (m₀ : ℕ → ℕ) (p : ℕ) (s : Data 12) : Prop where
  out_eq : s.regs rOut = out
  alivePtr_eq : s.regs rAlivePtr = alivePtr
  termIdx_eq : s.regs rTermIdx = termIdx
  rowDst_eq : s.regs rRowDst = rowDst
  len_eq : s.regs rLen = l.length
  one_eq : s.regs rOne = 1
  base_eq : s.regs rBase = out + 1
  entries : ∀ ti (hti : ti < S.terminals.length),
    s.mem (rowDst + ti) = if S.alive.idxOf S.terminals[ti] ∈ l.take p then 1 else 0
  frame : MemUnchangedOutside m₀ s.mem rowDst (rowDst + S.terminals.length)

/-- Helper: updates the `entries` invariant of `ScatterEss.LoopInv` after writing `1` at
`rowDst + S.terminals.idxOf t`. -/
private theorem scatter_entries_step {rowDst p t : ℕ} {S : Algorithm.GLWState} {l : List ℕ}
    {mem : ℕ → ℕ} (hwf : StateWellFormed S) (hV : IsValidWState S) (hlt : p < l.length)
    (ht_ts : t ∈ S.terminals) (ht_eq : S.alive.idxOf t = l[p])
    (hent : ∀ ti (hti : ti < S.terminals.length),
      mem (rowDst + ti) = if S.alive.idxOf S.terminals[ti] ∈ l.take p then 1 else 0) :
    ∀ ti (hti : ti < S.terminals.length),
      Function.update mem (rowDst + S.terminals.idxOf t) 1 (rowDst + ti) =
        if S.alive.idxOf S.terminals[ti] ∈ l.take (p + 1) then 1 else 0 := by
  have ht_live : t ∈ S.alive := hV.terminals_subset t ht_ts
  have hti_lt : S.terminals.idxOf t < S.terminals.length := List.idxOf_lt_length_of_mem ht_ts
  intro ti hti
  rw [List.take_succ_eq_append_getElem hlt]
  by_cases hteq : ti = S.terminals.idxOf t
  · subst hteq
    rw [Function.update_self, List.getElem_idxOf hti_lt, ht_eq]
    rw [ite_eq_left (by simp only [List.mem_append, List.mem_singleton, or_true])]
  · rw [Function.update_of_ne (by omega)]
    have hne_idx : S.alive.idxOf S.terminals[ti] ≠ l[p] := by
      intro heq
      have hts_eq : S.terminals[ti] = t :=
        idxOf_inj_on (hV.terminals_subset _ (List.getElem_mem hti)) ht_live (heq.trans ht_eq.symm)
      have hti_eq := (List.Nodup.idxOf_getElem hwf.terminals_nodup ti hti).symm
      rw [hts_eq] at hti_eq; exact hteq hti_eq
    simp only [List.mem_append, List.mem_singleton, hne_idx, or_false]
    exact hent ti hti

/-- One iteration of `ScatterRow` writes `1` at `rowDst + termIdx[alive[out[j]]]`. -/
private theorem scatter_step {w out alivePtr termIdx rowDst : ℕ}
    {S : Algorithm.GLWState} {l : List ℕ} {m₀ : ℕ → ℕ}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hAlive : Block.HoldsList alivePtr S.alive m₀)
    (hTermIdx : ∀ t ∈ S.terminals, m₀ (termIdx + t) = S.terminals.idxOf t)
    (hOut : outputList m₀ out = l)
    (hl_sub : ∀ t' ∈ l, t' ∈ compactTerminals S.alive S.terminals)
    (hdisj_out : rowDst + S.terminals.length ≤ out)
    (hdisj_al : alivePtr + S.alive.length ≤ rowDst)
    (hdisj_ti : termIdx + S.adj.length ≤ rowDst)
    (hfit_out : Fits w (out + 1 + l.length))
    (hfit_row : Fits w (rowDst + S.terminals.length))
    (hfit_ti : Fits w (termIdx + S.adj.length))
    (hfit_al : Fits w (alivePtr + S.alive.length))
    {s : Data 12} (hs : LoopInv out alivePtr termIdx rowDst S l m₀ (s.regs rP) s)
    (hlt : s.regs rP < l.length) :
    ∃ z, ExecWithin w body s z 9 ∧
      LoopInv out alivePtr termIdx rowDst S l m₀ (s.regs rP + 1) z ∧
      z.regs rP = s.regs rP + 1 := by
  set p := s.regs rP with hp_def
  set t' := l[p] with ht'_def
  obtain ⟨t, ht_ts, ht_eq⟩ := List.mem_map.mp (hl_sub t' (List.getElem_mem hlt))
  have ht_live : t ∈ S.alive := hV.terminals_subset t ht_ts
  have ht'_lt : t' < S.alive.length := ht_eq ▸ List.idxOf_lt_length_of_mem ht_live
  have halive_t' : S.alive[t']'ht'_lt = t := by
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ht_live)
    simpa only [← ht_eq] using h1
  have ht_lt : t < S.adj.length := hwf.terminals_lt t ht_ts
  have hti_lt : S.terminals.idxOf t < S.terminals.length := List.idxOf_lt_length_of_mem ht_ts
  have hread_tp : s.mem (out + 1 + p) = t' := by
    rw [hs.frame.eq_of_ge (by omega)]; exact (outputList_eq_iff.mp hOut).right.get p hlt
  have hread_t : s.mem (alivePtr + t') = t := by
    rw [hs.frame.eq_of_lt (by omega), hAlive.get t' ht'_lt, halive_t']
  have hread_ti : s.mem (termIdx + t) = S.terminals.idxOf t := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hTermIdx t ht_ts
  refine WP.exists_execWithin ?_; unfold body
  wram_exec [← hp_def, hs.base_eq, hs.alivePtr_eq, hs.termIdx_eq, hs.rowDst_eq, hs.one_eq,
    hread_tp, hread_t, hread_ti, hfit_out.of_le (u := out + 1 + p) (by omega),
    hfit_al.of_le (u := alivePtr + t') (by omega), hfit_ti.of_le (u := termIdx + t) (by omega),
    hfit_row.of_le (u := rowDst + S.terminals.idxOf t) (by omega),
    hfit_out.of_le (u := p + 1) (by omega)]
  exact ⟨⟨by wram_simp [hs.out_eq], by wram_simp [hs.alivePtr_eq], by wram_simp [hs.termIdx_eq],
    by wram_simp [hs.rowDst_eq], by wram_simp [hs.len_eq], by wram_simp [hs.one_eq],
    by wram_simp [hs.base_eq],
    by simp only [Data.set, Data.write]
       exact scatter_entries_step hwf hV hlt ht_ts ht_eq hs.entries,
    by wram_simp; exact hs.frame.update (by omega) (by omega)⟩, by wram_simp⟩

/-- Execution specification of `ScatterEss.program`. -/
theorem exec {w out alivePtr termIdx rowDst : ℕ}
    {S : Algorithm.GLWState} {l : List ℕ} (x : Data 12)
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hAlive : Block.HoldsList alivePtr S.alive x.mem)
    (hTermIdx : ∀ t ∈ S.terminals, x.mem (termIdx + t) = S.terminals.idxOf t)
    (hOut : outputList x.mem out = l)
    (hl_sub : ∀ t' ∈ l, t' ∈ compactTerminals S.alive S.terminals)
    (hzero_row : ∀ a, rowDst ≤ a → a < rowDst + S.terminals.length → x.mem a = 0)
    (hdisj_out : rowDst + S.terminals.length ≤ out)
    (hdisj_al : alivePtr + S.alive.length ≤ rowDst)
    (hdisj_ti : termIdx + S.adj.length ≤ rowDst)
    (hOut_r : x.regs rOut = out) (hAl_r : x.regs rAlivePtr = alivePtr)
    (hTi_r : x.regs rTermIdx = termIdx) (hRow_r : x.regs rRowDst = rowDst)
    (hfit_out : Fits w (out + 1 + l.length))
    (hfit_row : Fits w (rowDst + S.terminals.length))
    (hfit_ti : Fits w (termIdx + S.adj.length))
    (hfit_al : Fits w (alivePtr + S.alive.length)) :
    ∃ y, ExecWithin w program x y (11 * l.length + 6) ∧
      (∀ ti (hti : ti < S.terminals.length),
        y.mem (rowDst + ti) = if S.alive.idxOf S.terminals[ti] ∈ l then 1 else 0) ∧
      MemUnchangedOutside x.mem y.mem rowDst (rowDst + S.terminals.length) := by
  have hlen_read : x.mem out = l.length := (outputList_eq_iff.mp hOut).left
  have hf_1 : Fits w 1 := hfit_out.of_le (by omega)
  have hf_o1 : Fits w (out + 1) := hfit_out.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hOut_r, hAl_r, hTi_r, hRow_r, hlen_read, hf_1, hf_o1]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := l.length) (T := 9)
    (index := rP) (limit := rLen) (body := body)
    (LoopInv out alivePtr termIdx rowDst S l x.mem)
    (fun _ hs => hs.len_eq)
    (fun _ hs hlt => scatter_step hwf hV hAlive hTermIdx hOut hl_sub hdisj_out hdisj_al hdisj_ti
      hfit_out hfit_row hfit_ti hfit_al hs hlt)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [hOut_r], by wram_simp [hAl_r], by wram_simp [hTi_r], by wram_simp [hRow_r],
      by wram_simp, by wram_simp, by wram_simp,
      fun ti hti => by
        wram_simp [List.take_zero, List.not_mem_nil, ↓reduceIte]
        exact hzero_row (rowDst + ti) (by omega) (by omega),
      MemUnchangedOutside.refl x.mem rowDst (rowDst + S.terminals.length)⟩)
    fun z ⟨hz, _⟩ => ?_
  refine ⟨by wram_simp; omega, fun ti hti => ?_, hz.frame⟩
  simpa only [List.take_length] using hz.entries ti hti

end ScatterEss

/-! ## `FillEssTable`: fill an `nt × k` essentiality table for one compacted graph -/

namespace FillEssTable

/-- Register count for `FillEssTable EC`: 15 caller registers, 12 for `ScatterEss`,
and `EC.regs` for `EC`. -/
abbrev regs (EC : EssCallee) : ℕ := 27 + EC.regs

/-- Input: compacted graph base `g` (preserved). -/
abbrev rG {EC : EssCallee} : Fin (regs EC) := ⟨0, by dsimp only [regs]; omega⟩
/-- Input: `aliveBase st` (preserved). -/
abbrev rAlivePtr {EC : EssCallee} : Fin (regs EC) := ⟨1, by dsimp only [regs]; omega⟩
/-- Input: `aliveIdx` base (preserved). -/
abbrev rAliveIdx {EC : EssCallee} : Fin (regs EC) := ⟨2, by dsimp only [regs]; omega⟩
/-- Input: `termIdx` base (preserved). -/
abbrev rTermIdx {EC : EssCallee} : Fin (regs EC) := ⟨3, by dsimp only [regs]; omega⟩
/-- Input: `nonterm` base (preserved). -/
abbrev rNtBase {EC : EssCallee} : Fin (regs EC) := ⟨4, by dsimp only [regs]; omega⟩
/-- Input: `nonterm.length` (preserved). -/
abbrev rNtLen {EC : EssCallee} : Fin (regs EC) := ⟨5, by dsimp only [regs]; omega⟩
/-- Input: `k = S.terminals.length` (preserved). -/
abbrev rK {EC : EssCallee} : Fin (regs EC) := ⟨6, by dsimp only [regs]; omega⟩
/-- Input: destination table base `dst` (preserved). -/
abbrev rDst {EC : EssCallee} : Fin (regs EC) := ⟨7, by dsimp only [regs]; omega⟩
/-- Input/output frontier address `fr`. -/
abbrev rFr {EC : EssCallee} : Fin (regs EC) := ⟨8, by dsimp only [regs]; omega⟩
/-- Non-terminal loop index `vi`. -/
abbrev rVi {EC : EssCallee} : Fin (regs EC) := ⟨9, by dsimp only [regs]; omega⟩
/-- Current row base `dst + vi * k`. -/
abbrev rRowDst {EC : EssCallee} : Fin (regs EC) := ⟨10, by dsimp only [regs]; omega⟩
/-- Constant `1`. -/
abbrev rOne {EC : EssCallee} : Fin (regs EC) := ⟨11, by dsimp only [regs]; omega⟩
/-- Scratch address register. -/
abbrev rAddr {EC : EssCallee} : Fin (regs EC) := ⟨12, by dsimp only [regs]; omega⟩
/-- Original non-terminal vertex `v`. -/
abbrev rV {EC : EssCallee} : Fin (regs EC) := ⟨13, by dsimp only [regs]; omega⟩
/-- Compacted non-terminal vertex `v'`. -/
abbrev rVPrime {EC : EssCallee} : Fin (regs EC) := ⟨14, by dsimp only [regs]; omega⟩

/-- Register bank embedding for `ScatterEss` (`15 .. 26`). -/
@[expose] def scBank (EC : EssCallee) (j : Fin 12) : Fin (regs EC) :=
  ⟨15 + j.val, by dsimp only [regs]; omega⟩

/-- Register bank embedding for `EC` (`27 .. 27 + EC.regs - 1`). -/
@[expose] def ecBank (EC : EssCallee) (j : Fin EC.regs) : Fin (regs EC) :=
  ⟨27 + j.val, by dsimp only [regs]; omega⟩

/-- `scBank EC` is injective. -/
private theorem scBank_inj (EC : EssCallee) : (scBank EC).Injective :=
  fun _ _ h => Fin.ext (by simp only [scBank, Fin.mk.injEq] at h; omega)

/-- `ecBank EC` is injective. -/
private theorem ecBank_inj (EC : EssCallee) : (ecBank EC).Injective :=
  fun _ _ h => Fin.ext (by simp only [ecBank, Fin.mk.injEq] at h; omega)

/-- Loop body for one non-terminal `v = nt[vi]`. -/
@[expose] def body (EC : EssCallee) : Code .standard (regs EC) :=
  let ecG := ecBank EC EC.rGraph
  let ecV := ecBank EC EC.rVertex
  let ecFr := ecBank EC EC.rFr
  let ecOut := ecBank EC EC.rOut
  let scOut := scBank EC ScatterEss.rOut
  let scAl := scBank EC ScatterEss.rAlivePtr
  let scTi := scBank EC ScatterEss.rTermIdx
  let scRow := scBank EC ScatterEss.rRowDst
  ram[
    rAddr ← rNtBase + rVi;
    rV ← *rAddr;
    rAddr ← rAliveIdx + rV;
    rVPrime ← *rAddr;
    ecG ← rG;
    ecV ← rVPrime;
    ecFr ← rFr;
    ⟪EC.code.rename (ecBank EC)⟫;
    rFr ← ecFr;
    scOut ← ecOut;
    scAl ← rAlivePtr;
    scTi ← rTermIdx;
    scRow ← rRowDst;
    ⟪ScatterEss.program.rename (scBank EC)⟫;
    rRowDst ← rRowDst + rK;
    rVi ← rVi + rOne ]

/-- Full routine `FillEssTable EC`. -/
@[expose] def program (EC : EssCallee) : Code .standard (regs EC) := ram[
  rVi ← #0;
  rRowDst ← rDst;
  rOne ← #1;
  while rVi < rNtLen do [ ⟪body EC⟫ ] ]

/-- `FillEssTable.program EC` is `rand`-free whenever `EC` is `rand`-free. -/
theorem isRandFree {EC : EssCallee} (hEC : EC.code.IsRandFree) :
    (program EC).IsRandFree := by
  unfold program body
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    isRandFree_rename hEC, trivial, trivial, trivial, trivial, trivial,
    isRandFree_rename ScatterEss.isRandFree, trivial, trivial⟩

/-- Postcondition of `FillEssTable.program EC`. -/
structure Spec (EC : EssCallee) (x y : Data (regs EC)) (S : Algorithm.GLWState)
    (adj' : List (List ℕ)) : Prop where
  /-- Destination table holds `Algorithm.isEssential adj' S.terminals`. -/
  table : HoldsEssTable y.mem (x.regs rDst) S.nonterminals S.terminals
    (fun v t => Algorithm.isEssential adj' S.terminals t v)
  /-- Frontier does not move backward. -/
  fr_ge : x.regs rFr ≤ y.regs rFr
  /-- Frontier growth is bounded by `essGraphMem`. -/
  fr_le : y.regs rFr ≤
    x.regs rFr + essGraphMem EC adj' S.alive S.terminals S.nonterminals
  /-- Memory below `dst` is unchanged. -/
  mem_below : ∀ a < x.regs rDst, y.mem a = x.mem a
  /-- Memory between `dst + nt * k` and the initial frontier is unchanged. -/
  mem_mid : ∀ a, x.regs rDst + S.nonterminals.length * S.terminals.length ≤ a →
    a < x.regs rFr → y.mem a = x.mem a
  /-- Memory above the final frontier is zero. -/
  zero : ZeroAbove y.mem (y.regs rFr)

/-- Loop invariant for `FillEssTable`: fills rows `0..vi` of the essentiality matrix via
`EC.code` and `ScatterRow`. -/
private structure LoopInv (EC : EssCallee) (g alivePtr aliveIdx termIdx ntBase dst fr₀ : ℕ)
    (S : Algorithm.GLWState) (adj' : List (List ℕ)) (m₀ : ℕ → ℕ) (vi : ℕ)
    (s : Data (regs EC)) : Prop where
  g_eq : s.regs rG = g
  alivePtr_eq : s.regs rAlivePtr = alivePtr
  aliveIdx_eq : s.regs rAliveIdx = aliveIdx
  termIdx_eq : s.regs rTermIdx = termIdx
  ntBase_eq : s.regs rNtBase = ntBase
  ntLen_eq : s.regs rNtLen = S.nonterminals.length
  k_eq : s.regs rK = S.terminals.length
  dst_eq : s.regs rDst = dst
  vi_eq : s.regs rVi = vi
  rowDst_eq : s.regs rRowDst = dst + vi * S.terminals.length
  one_eq : s.regs rOne = 1
  fr_ge : fr₀ ≤ s.regs rFr
  fr_le : s.regs rFr ≤ fr₀ + essGraphMem EC adj' S.alive S.terminals (S.nonterminals.take vi)
  rows : ∀ r, r < vi → (hr : r < S.nonterminals.length) → ∀ ti (hti : ti < S.terminals.length),
    s.mem (dst + r * S.terminals.length + ti) =
      if Algorithm.isEssential adj' S.terminals S.terminals[ti] S.nonterminals[r] then 1 else 0
  zero_rem : ∀ a, dst + vi * S.terminals.length ≤ a →
    a < dst + S.nonterminals.length * S.terminals.length → s.mem a = 0
  mem_below : ∀ a < dst, s.mem a = m₀ a
  mem_mid : ∀ a, dst + S.nonterminals.length * S.terminals.length ≤ a → a < fr₀ → s.mem a = m₀ a
  zero_above : ZeroAbove s.mem (s.regs rFr)

/-- Helper: invokes `EC.code.rename (ecBank EC)` on staged state `a`, returning the post-state `b`
with its essential-terminal output list `l`, frontier bounds, memory frame, and preserved caller
registers `i.val < 12`. -/
private theorem fill_step_ec_call {EC : EssCallee}
    {w g alivePtr aliveIdx termIdx ntBase dst fr₀ : ℕ}
    {S : Algorithm.GLWState} {adj' : List (List ℕ)} {m₀ : ℕ → ℕ} {s a : Data (regs EC)} {vi : ℕ}
    (hEC : EssCalleeSpec EC) (hw : 2 ≤ w) (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hlive' : IsLiveAdj adj' S.alive) (hterm' : ∀ t ∈ S.terminals, adj'.getD t [] = [])
    (hGraph : HoldsGraph m₀ g (compactAdj adj' S.alive) (compactTerminals S.alive S.terminals))
    (hDisj_dst : dst + S.nonterminals.length * S.terminals.length ≤ g)
    (hDisj_g : g + graphSize S.alive.length S.terminals.length
      (edgeCount (compactAdj adj' S.alive)) ≤ fr₀)
    (hfit : Fits w (fr₀ + essGraphMem EC adj' S.alive S.terminals S.nonterminals))
    (hs : LoopInv EC g alivePtr aliveIdx termIdx ntBase dst fr₀ S adj' m₀ vi s)
    (hvi : vi < S.nonterminals.length)
    (ha_mem : a.mem = s.mem) (ha_cal : ∀ i : Fin (regs EC), i.val < 12 → a.regs i = s.regs i)
    (ha_rG : (a.comap (ecBank EC)).regs EC.rGraph = g)
    (ha_rV : (a.comap (ecBank EC)).regs EC.rVertex = S.alive.idxOf S.nonterminals[vi])
    (ha_rFr : (a.comap (ecBank EC)).regs EC.rFr = s.regs rFr) :
    let cAdj := compactAdj adj' S.alive; let cTs := compactTerminals S.alive S.terminals
    let v' := S.alive.idxOf S.nonterminals[vi]
    ∃ b, ExecWithin w (EC.code.rename (ecBank EC)) a b (EC.timeBound cAdj cTs v') ∧
      (∃ l, outputList b.mem (b.regs (ecBank EC EC.rOut)) = l ∧ l.Nodup ∧
        (∀ u ∈ l, u ∈ cTs) ∧
        (∀ u : Fin cAdj.length, u.val ∈ l ↔
          IsEssential (graphOf cAdj) (terminalSetOf cAdj.length cTs) u ⟨v', by
            rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem
              (List.mem_filter.mp (List.getElem_mem hvi)).left⟩) ∧
        s.regs rFr ≤ b.regs (ecBank EC EC.rFr) ∧
        b.regs (ecBank EC EC.rFr) ≤ s.regs rFr + EC.memBound cAdj cTs v' ∧
        s.regs rFr ≤ b.regs (ecBank EC EC.rOut) ∧
        b.regs (ecBank EC EC.rOut) + 1 + l.length ≤ b.regs (ecBank EC EC.rFr) ∧
        (∀ p < s.regs rFr, b.mem p = s.mem p) ∧
        ZeroAbove b.mem (b.regs (ecBank EC EC.rFr))) ∧
      (∀ i : Fin (regs EC), i.val < 12 → b.regs i = s.regs i) := by
  intro cAdj cTs v'
  have hv_mem : S.nonterminals[vi] ∈ S.nonterminals := List.getElem_mem hvi
  have hv_live : S.nonterminals[vi] ∈ S.alive := (List.mem_filter.mp hv_mem).left
  have hv_nt : S.nonterminals[vi] ∉ S.terminals :=
    of_decide_eq_true (List.mem_filter.mp hv_mem).right
  have hv'_lt : v' < cAdj.length := by
    rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem hv_live
  have hv'_nt : v' ∉ cTs := fun hm => by
    obtain ⟨t, ht_ts, ht_eq⟩ := List.mem_map.mp hm
    exact hv_nt ((idxOf_inj_on (hV.terminals_subset t ht_ts) hv_live ht_eq) ▸ ht_ts)
  have hmem_succ : essGraphMem EC adj' S.alive S.terminals (S.nonterminals.take (vi + 1)) =
      essGraphMem EC adj' S.alive S.terminals (S.nonterminals.take vi) +
        EC.memBound cAdj cTs v' := by
    unfold essGraphMem
    rw [List.take_succ_eq_append_getElem hvi, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
  have hmem_le : essGraphMem EC adj' S.alive S.terminals (S.nonterminals.take (vi + 1)) ≤
      essGraphMem EC adj' S.alive S.terminals S.nonterminals :=
    sum_map_take_le S.nonterminals _ (vi + 1)
  have ha_graph : HoldsGraph a.mem g cAdj cTs := ha_mem ▸ hGraph.frame fun p hp1 hp2 =>
    hs.mem_mid p (by omega) (by rw [compactAdj_length, compactTerminals_length] at hp2; omega)
  obtain ⟨y₀, l, he₀, hl_out, hl_nd, hl_sub, hl_ess, hfr_le_b, hfr_b_le,
      hout_ge_b, hout_le, hframe_b, hzero_b⟩ :=
    hEC.exec (a.comap (ecBank EC)) hw
      (graphValid_compactAdj hlive' hwf.terminals_nodup hV.terminals_subset hterm') hv'_lt hv'_nt
      (by simpa only [Data.comap_mem] using ha_graph)
      (by rw [compactAdj_length, compactTerminals_length]; have := hs.fr_ge; omega)
      (by simpa only [Data.comap_mem, ha_mem] using hs.zero_above) ha_rG ha_rV ha_rFr
      (hfit.of_le (by have := hs.fr_le; dsimp only [cAdj, cTs, v'] at hmem_succ ⊢; omega))
  obtain ⟨b, hbExec, hb_eq, hreg_b⟩ :=
    ExecWithin.rename_post (ecBank_inj EC) (Q := fun y => y = y₀) ⟨y₀, he₀, rfl⟩
  have hb_mem : b.mem = y₀.mem := congrArg Data.mem hb_eq
  have hb_reg : ∀ j, b.regs (ecBank EC j) = y₀.regs j := fun j =>
    congrFun (congrArg Data.regs hb_eq) j
  refine ⟨b, hbExec, ⟨l, hb_mem ▸ hb_reg EC.rOut ▸ hl_out, hl_nd, hl_sub, hl_ess,
    hb_reg EC.rFr ▸ hfr_le_b, hb_reg EC.rFr ▸ hfr_b_le, hb_reg EC.rOut ▸ hout_ge_b,
    hb_reg EC.rOut ▸ hb_reg EC.rFr ▸ hout_le,
    fun p hp => (hb_mem ▸ hframe_b.eq_of_lt hp).trans (congrFun ha_mem p),
    hb_mem ▸ hb_reg EC.rFr ▸ hzero_b⟩,
    fun i hi => (hreg_b i fun j h => by
      have := congrArg Fin.val h; simp only [ecBank] at this; omega).trans (ha_cal i hi)⟩

/-- Helper: invokes `ScatterEss.program.rename (scBank EC)` on staged state `c`, returning
post-state `d` with the written row, frame, and preserved caller registers `i.val < 12`. -/
private theorem fill_step_sc_call {EC : EssCallee}
    {w g alivePtr aliveIdx termIdx ntBase dst fr₀ : ℕ}
    {S : Algorithm.GLWState} {adj' : List (List ℕ)} {m₀ : ℕ → ℕ} {s b c : Data (regs EC)}
    {vi : ℕ} {l : List ℕ}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hAlive : Block.HoldsList alivePtr S.alive m₀)
    (hTermIdx : ∀ t ∈ S.terminals, m₀ (termIdx + t) = S.terminals.idxOf t)
    (hDisj_al : alivePtr + S.alive.length ≤ dst) (hDisj_ti : termIdx + S.adj.length ≤ dst)
    (hDisj_dst : dst + S.nonterminals.length * S.terminals.length ≤ g)
    (hDisj_g : g + graphSize S.alive.length S.terminals.length
      (edgeCount (compactAdj adj' S.alive)) ≤ fr₀)
    (hfit : Fits w (fr₀ + essGraphMem EC adj' S.alive S.terminals S.nonterminals))
    (hs : LoopInv EC g alivePtr aliveIdx termIdx ntBase dst fr₀ S adj' m₀ vi s)
    (hvi : vi < S.nonterminals.length)
    (hc_mem : c.mem = b.mem) (hb_lt_fr : ∀ p < s.regs rFr, b.mem p = s.mem p)
    (hl_out : outputList b.mem (b.regs (ecBank EC EC.rOut)) = l)
    (hl_nd : l.Nodup) (hl_sub : ∀ u ∈ l, u ∈ compactTerminals S.alive S.terminals)
    (hout_ge : s.regs rFr ≤ b.regs (ecBank EC EC.rOut))
    (hout_le : b.regs (ecBank EC EC.rOut) + 1 + l.length ≤ b.regs (ecBank EC EC.rFr))
    (hfr_bound : b.regs (ecBank EC EC.rFr) ≤
      fr₀ + essGraphMem EC adj' S.alive S.terminals S.nonterminals)
    (hc_rOut : (c.comap (scBank EC)).regs ScatterEss.rOut = b.regs (ecBank EC EC.rOut))
    (hc_rAl : (c.comap (scBank EC)).regs ScatterEss.rAlivePtr = alivePtr)
    (hc_rTi : (c.comap (scBank EC)).regs ScatterEss.rTermIdx = termIdx)
    (hc_rRow : (c.comap (scBank EC)).regs ScatterEss.rRowDst = dst + vi * S.terminals.length) :
    ∃ d, ExecWithin w (ScatterEss.program.rename (scBank EC)) c d (11 * S.terminals.length + 6) ∧
      (∀ ti (hti : ti < S.terminals.length),
        d.mem (dst + vi * S.terminals.length + ti) =
          if S.alive.idxOf S.terminals[ti] ∈ l then 1 else 0) ∧
      MemUnchangedOutside b.mem d.mem (dst + vi * S.terminals.length)
        (dst + vi * S.terminals.length + S.terminals.length) ∧
      (∀ i : Fin (regs EC), i.val < 15 → d.regs i = c.regs i) := by
  have hrow_hi : dst + vi * S.terminals.length + S.terminals.length ≤
      dst + S.nonterminals.length * S.terminals.length := by
    have h1 : (vi + 1) * S.terminals.length ≤ S.nonterminals.length * S.terminals.length :=
      Nat.mul_le_mul_right _ hvi
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hl_len_le : l.length ≤ S.terminals.length := by
    have h1 := (hl_nd.subperm hl_sub).length_le; rwa [compactTerminals_length] at h1
  have hsc_al : Block.HoldsList alivePtr S.alive c.mem :=
    hAlive.frame fun p _ hp => by
      rw [hc_mem, hb_lt_fr p (by have := hs.fr_ge; omega), hs.mem_below p (by omega)]
  have hsc_ti : ∀ t ∈ S.terminals, c.mem (termIdx + t) = S.terminals.idxOf t := fun t ht => by
    have htl := hwf.terminals_lt t ht
    rw [hc_mem, hb_lt_fr _ (by have := hs.fr_ge; omega), hs.mem_below _ (by omega)]
    exact hTermIdx t ht
  have hsc_zero : ∀ p, dst + vi * S.terminals.length ≤ p →
      p < dst + vi * S.terminals.length + S.terminals.length → c.mem p = 0 := fun p hp1 hp2 => by
    rw [hc_mem, hb_lt_fr p (by have := hs.fr_ge; omega)]; exact hs.zero_rem p hp1 (by omega)
  obtain ⟨d, hdExec, ⟨hd_row, hd_frame⟩, hreg_d⟩ := ExecWithin.rename_post (scBank_inj EC)
    (ScatterEss.exec (c.comap (scBank EC)) hwf hV
      (by simpa only [Data.comap_mem] using hsc_al)
      (by simpa only [Data.comap_mem] using hsc_ti)
      (by simpa only [Data.comap_mem, hc_mem] using hl_out) hl_sub
      (by simpa only [Data.comap_mem] using hsc_zero) (by have := hs.fr_ge; omega)
      (by omega) (by omega) hc_rOut hc_rAl hc_rTi hc_rRow
      (hfit.of_le (by omega)) (hfit.of_le (by have := hs.fr_ge; omega))
      (hfit.of_le (by omega)) (hfit.of_le (by omega)))
  simp only [Data.comap_mem, hc_mem] at hd_row hd_frame
  exact ⟨d, hdExec.mono (by omega), hd_row, hd_frame, fun i hi => hreg_d i fun j h => by
    have := congrArg Fin.val h; simp only [scBank] at this; omega⟩

/-- Helper: proves the `rows` invariant for `vi + 1` after scattering essential terminals of `v`. -/
private theorem fill_step_rows {EC : EssCallee} {g alivePtr aliveIdx termIdx ntBase dst fr₀ vi : ℕ}
    {S : Algorithm.GLWState} {adj' : List (List ℕ)} {m₀ : ℕ → ℕ} {s b d : Data (regs EC)}
    {l : List ℕ} (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hlive' : IsLiveAdj adj' S.alive) (hlen' : adj'.length = S.adj.length)
    (hterm' : ∀ t ∈ S.terminals, adj'.getD t [] = [])
    (hDisj_dst : dst + S.nonterminals.length * S.terminals.length ≤ g)
    (hDisj_g : g + graphSize S.alive.length S.terminals.length
      (edgeCount (compactAdj adj' S.alive)) ≤ fr₀)
    (hs : LoopInv EC g alivePtr aliveIdx termIdx ntBase dst fr₀ S adj' m₀ vi s)
    (hvi : vi < S.nonterminals.length)
    (hb_lt_fr : ∀ p < s.regs rFr, b.mem p = s.mem p)
    (hl_ess : ∀ u : Fin (compactAdj adj' S.alive).length, u.val ∈ l ↔
      IsEssential (graphOf (compactAdj adj' S.alive))
        (terminalSetOf (compactAdj adj' S.alive).length (compactTerminals S.alive S.terminals)) u
        ⟨S.alive.idxOf S.nonterminals[vi], by
          rw [compactAdj_length]
          exact List.idxOf_lt_length_of_mem (List.mem_filter.mp (List.getElem_mem hvi)).left⟩)
    (hd_row : ∀ ti (hti : ti < S.terminals.length),
      d.mem (dst + vi * S.terminals.length + ti) =
        if S.alive.idxOf S.terminals[ti] ∈ l then 1 else 0)
    (hd_frame : MemUnchangedOutside b.mem d.mem (dst + vi * S.terminals.length)
      (dst + vi * S.terminals.length + S.terminals.length)) :
    ∀ r < vi + 1, (hr : r < S.nonterminals.length) →
      ∀ ti (hti : ti < S.terminals.length), d.mem (dst + r * S.terminals.length + ti) =
        if Algorithm.isEssential adj' S.terminals S.terminals[ti] S.nonterminals[r]
        then 1 else 0 := by
  intro r hr hrl ti hti
  by_cases hrvi : r = vi
  · subst hrvi; rw [hd_row ti hti]
    have ht_live : S.terminals[ti] ∈ S.alive := hV.terminals_subset _ (List.getElem_mem hti)
    have hv_live : S.nonterminals[r] ∈ S.alive := (List.mem_filter.mp (List.getElem_mem hvi)).left
    have ht'_lt : S.alive.idxOf S.terminals[ti] < (compactAdj adj' S.alive).length := by
      rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem ht_live
    have hiff : S.alive.idxOf S.terminals[ti] ∈ l ↔
        Algorithm.isEssential adj' S.terminals S.terminals[ti] S.nonterminals[r] = true := by
      rw [hl_ess ⟨S.alive.idxOf S.terminals[ti], ht'_lt⟩]
      exact isEssential_compactAdj_iff hlive' hwf.alive_nodup
        (fun u hu => by rw [hlen']; exact hwf.alive_lt u hu)
        hV.terminals_subset hterm' ht_live hv_live
    by_cases hmem : S.alive.idxOf S.terminals[ti] ∈ l
    · simp only [hmem, hiff.mp hmem, ↓reduceIte]
    · simp only [hmem, Bool.eq_false_iff.mpr fun ht => hmem (hiff.mpr ht),
        Bool.false_eq_true, ↓reduceIte]
  · have hlt_r : dst + r * S.terminals.length + ti < dst + vi * S.terminals.length := by
      have h1 : (r + 1) * S.terminals.length ≤ vi * S.terminals.length :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hvi_le : vi * S.terminals.length ≤ S.nonterminals.length * S.terminals.length :=
      Nat.mul_le_mul_right _ (le_of_lt hvi)
    rw [hd_frame.eq_of_lt hlt_r, hb_lt_fr _ (by have := hs.fr_ge; omega)]
    exact hs.rows r (by omega) hrl ti hti

/-- Helper: `essGraphMem` on `S.nonterminals.take (vi + 1)` adds the `vi`-th term. -/
private theorem essGraphMem_take_succ (EC : EssCallee) (adj' : List (List ℕ))
    (S : Algorithm.GLWState) {vi : ℕ} (hvi : vi < S.nonterminals.length) :
    essGraphMem EC adj' S.alive S.terminals (S.nonterminals.take (vi + 1)) =
      essGraphMem EC adj' S.alive S.terminals (S.nonterminals.take vi) +
        EC.memBound (compactAdj adj' S.alive) (compactTerminals S.alive S.terminals)
          (S.alive.idxOf S.nonterminals[vi]) := by
  unfold essGraphMem
  rw [List.take_succ_eq_append_getElem hvi, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

/-- Helper: finishes `fill_step` after `fill_step_sc_call`, incrementing `rRowDst` and `rVi` and
re-establishing `LoopInv` at `vi + 1`. -/
private theorem fill_step_tail {EC : EssCallee} {w g alivePtr aliveIdx termIdx ntBase dst fr₀ : ℕ}
    {S : Algorithm.GLWState} {adj' : List (List ℕ)} {m₀ : ℕ → ℕ} {s b d : Data (regs EC)}
    {vi : ℕ} {l : List ℕ}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hlive' : IsLiveAdj adj' S.alive) (hlen' : adj'.length = S.adj.length)
    (hterm' : ∀ t ∈ S.terminals, adj'.getD t [] = [])
    (hDisj_nt : ntBase + S.nonterminals.length ≤ dst)
    (hDisj_dst : dst + S.nonterminals.length * S.terminals.length ≤ g)
    (hDisj_g : g + graphSize S.alive.length S.terminals.length
      (edgeCount (compactAdj adj' S.alive)) ≤ fr₀)
    (hfit : Fits w (fr₀ + essGraphMem EC adj' S.alive S.terminals S.nonterminals))
    (hs : LoopInv EC g alivePtr aliveIdx termIdx ntBase dst fr₀ S adj' m₀ vi s)
    (hvi : vi < S.nonterminals.length)
    (hfr_le_b : s.regs rFr ≤ b.regs (ecBank EC EC.rFr))
    (hfr_b_le : b.regs (ecBank EC EC.rFr) ≤
      s.regs rFr + EC.memBound (compactAdj adj' S.alive) (compactTerminals S.alive S.terminals)
        (S.alive.idxOf S.nonterminals[vi]))
    (hb_lt_fr : ∀ p < s.regs rFr, b.mem p = s.mem p)
    (hzero_b : ZeroAbove b.mem (b.regs (ecBank EC EC.rFr)))
    (hl_ess : ∀ u : Fin (compactAdj adj' S.alive).length, u.val ∈ l ↔
      IsEssential (graphOf (compactAdj adj' S.alive))
        (terminalSetOf (compactAdj adj' S.alive).length (compactTerminals S.alive S.terminals)) u
        ⟨S.alive.idxOf S.nonterminals[vi], by
          rw [compactAdj_length]
          exact List.idxOf_lt_length_of_mem (List.mem_filter.mp (List.getElem_mem hvi)).left⟩)
    (hd_row : ∀ ti (hti : ti < S.terminals.length),
      d.mem (dst + vi * S.terminals.length + ti) =
        if S.alive.idxOf S.terminals[ti] ∈ l then 1 else 0)
    (hd_frame : MemUnchangedOutside b.mem d.mem (dst + vi * S.terminals.length)
      (dst + vi * S.terminals.length + S.terminals.length))
    (hd_s : ∀ i : Fin (regs EC), i.val < 12 → i.val ≠ 8 → d.regs i = s.regs i)
    (hd_fr : d.regs rFr = b.regs (ecBank EC EC.rFr)) :
    WP w (Code.seq (.op (.bin .add rRowDst rRowDst rK)) (.op (.bin .add rVi rVi rOne))) d
      (fun z t => t ≤ 2 ∧
        LoopInv EC g alivePtr aliveIdx termIdx ntBase dst fr₀ S adj' m₀ (vi + 1) z) := by
  have hmem_succ := essGraphMem_take_succ EC adj' S hvi
  have hrow_hi : dst + vi * S.terminals.length + S.terminals.length ≤
      dst + S.nonterminals.length * S.terminals.length := by
    have h1 : (vi + 1) * S.terminals.length ≤ S.nonterminals.length * S.terminals.length :=
      Nat.mul_le_mul_right _ hvi
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hd_k := (hd_s rK (by dsimp only [rK]; decide) (by dsimp only [rK]; decide)).trans hs.k_eq
  have hd_vi :=
    (hd_s rVi (by dsimp only [rVi]; decide) (by dsimp only [rVi]; decide)).trans hs.vi_eq
  have hd_row_r := (hd_s rRowDst (by dsimp only [rRowDst]; decide)
    (by dsimp only [rRowDst]; decide)).trans hs.rowDst_eq
  have hd_one :=
    (hd_s rOne (by dsimp only [rOne]; decide) (by dsimp only [rOne]; decide)).trans hs.one_eq
  wram_exec [hd_row_r, hd_k, hd_vi, hd_one,
    hfit.of_le (u := dst + vi * S.terminals.length + S.terminals.length)
      (by have := hs.fr_ge; omega), hfit.of_le (u := vi + 1) (by omega)]
  have hkeep : ∀ i : Fin (regs EC), i.val < 8 →
      ((d.set rRowDst (dst + vi * S.terminals.length + S.terminals.length)).set rVi (vi + 1)).regs
        i = s.regs i := fun i hi => by
    have hne1 : i ≠ rVi := fun h => by have := congrArg Fin.val h; dsimp only [rVi] at this; omega
    have hne2 : i ≠ rRowDst := fun h => by
      have := congrArg Fin.val h; dsimp only [rRowDst] at this; omega
    simp only [Data.set, Function.update_of_ne hne1, Function.update_of_ne hne2]
    exact hd_s i (by omega) (by omega)
  refine ⟨(hkeep rG (by dsimp only [rG]; omega)).trans hs.g_eq,
    (hkeep rAlivePtr (by dsimp only [rAlivePtr]; omega)).trans hs.alivePtr_eq,
    (hkeep rAliveIdx (by dsimp only [rAliveIdx]; omega)).trans hs.aliveIdx_eq,
    (hkeep rTermIdx (by dsimp only [rTermIdx]; omega)).trans hs.termIdx_eq,
    (hkeep rNtBase (by dsimp only [rNtBase]; omega)).trans hs.ntBase_eq,
    (hkeep rNtLen (by dsimp only [rNtLen]; omega)).trans hs.ntLen_eq,
    (hkeep rK (by dsimp only [rK]; omega)).trans hs.k_eq,
    (hkeep rDst (by dsimp only [rDst]; omega)).trans hs.dst_eq,
    by wram_simp, by wram_simp; rw [Nat.add_mul, Nat.one_mul]; omega, by wram_simp [hd_one],
    by wram_simp [hd_fr]; have := hs.fr_ge; omega,
    by wram_simp [hd_fr]; have := hs.fr_le; omega,
    fill_step_rows hwf hV hlive' hlen' hterm' hDisj_dst hDisj_g hs hvi hb_lt_fr hl_ess
      hd_row hd_frame,
    fun p hp1 hp2 => by
      wram_simp; rw [Nat.add_mul, Nat.one_mul] at hp1
      rw [hd_frame.eq_of_ge (by omega), hb_lt_fr p (by have := hs.fr_ge; omega)]
      exact hs.zero_rem p (by omega) hp2,
    fun p hp => by
      wram_simp; rw [hd_frame.eq_of_lt (by omega), hb_lt_fr p (by have := hs.fr_ge; omega)]
      exact hs.mem_below p hp,
    fun p hp1 hp2 => by
      wram_simp; rw [hd_frame.eq_of_ge (by omega), hb_lt_fr p (by have := hs.fr_ge; omega)]
      exact hs.mem_mid p hp1 hp2,
    fun p hp => by
      wram_simp [hd_fr] at hp ⊢
      rw [hd_frame.eq_of_ge (by have := hs.fr_ge; omega)]; exact hzero_b p hp⟩

/-- Helper: stages `ScatterEss` inputs after `fill_step_ec_call`, runs `ScatterEss`, and finishes
the `fill_step` iteration. -/
private theorem fill_step_after_ec {EC : EssCallee}
    {w g alivePtr aliveIdx termIdx ntBase dst fr₀ : ℕ}
    {S : Algorithm.GLWState} {adj' : List (List ℕ)} {m₀ : ℕ → ℕ} {s b : Data (regs EC)}
    {vi : ℕ} {l : List ℕ}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hlive' : IsLiveAdj adj' S.alive) (hlen' : adj'.length = S.adj.length)
    (hterm' : ∀ t ∈ S.terminals, adj'.getD t [] = [])
    (hAlive : Block.HoldsList alivePtr S.alive m₀)
    (hTermIdx : ∀ t ∈ S.terminals, m₀ (termIdx + t) = S.terminals.idxOf t)
    (hDisj_al : alivePtr + S.alive.length ≤ dst) (hDisj_ti : termIdx + S.adj.length ≤ dst)
    (hDisj_nt : ntBase + S.nonterminals.length ≤ dst)
    (hDisj_dst : dst + S.nonterminals.length * S.terminals.length ≤ g)
    (hDisj_g : g + graphSize S.alive.length S.terminals.length
      (edgeCount (compactAdj adj' S.alive)) ≤ fr₀)
    (hfit : Fits w (fr₀ + essGraphMem EC adj' S.alive S.terminals S.nonterminals))
    (hs : LoopInv EC g alivePtr aliveIdx termIdx ntBase dst fr₀ S adj' m₀ vi s)
    (hvi : vi < S.nonterminals.length)
    (hb_cal : ∀ i : Fin (regs EC), i.val < 12 → b.regs i = s.regs i)
    (hl_out : outputList b.mem (b.regs (ecBank EC EC.rOut)) = l) (hl_nd : l.Nodup)
    (hl_sub : ∀ u ∈ l, u ∈ compactTerminals S.alive S.terminals)
    (hl_ess : ∀ u : Fin (compactAdj adj' S.alive).length, u.val ∈ l ↔
      IsEssential (graphOf (compactAdj adj' S.alive))
        (terminalSetOf (compactAdj adj' S.alive).length (compactTerminals S.alive S.terminals)) u
        ⟨S.alive.idxOf S.nonterminals[vi], by
          rw [compactAdj_length]
          exact List.idxOf_lt_length_of_mem (List.mem_filter.mp (List.getElem_mem hvi)).left⟩)
    (hfr_le_b : s.regs rFr ≤ b.regs (ecBank EC EC.rFr))
    (hfr_b_le : b.regs (ecBank EC EC.rFr) ≤
      s.regs rFr + EC.memBound (compactAdj adj' S.alive) (compactTerminals S.alive S.terminals)
        (S.alive.idxOf S.nonterminals[vi]))
    (hout_ge_b : s.regs rFr ≤ b.regs (ecBank EC EC.rOut))
    (hout_le : b.regs (ecBank EC EC.rOut) + 1 + l.length ≤ b.regs (ecBank EC EC.rFr))
    (hb_lt_fr : ∀ p < s.regs rFr, b.mem p = s.mem p)
    (hzero_b : ZeroAbove b.mem (b.regs (ecBank EC EC.rFr))) :
    let scOut := scBank EC ScatterEss.rOut; let scAl := scBank EC ScatterEss.rAlivePtr
    let scTi := scBank EC ScatterEss.rTermIdx; let scRow := scBank EC ScatterEss.rRowDst
    WP w (Code.seq (.op (.copy rFr (ecBank EC EC.rFr))) <|
        Code.seq (.op (.copy scOut (ecBank EC EC.rOut))) <|
        Code.seq (.op (.copy scAl rAlivePtr)) <|
        Code.seq (.op (.copy scTi rTermIdx)) <|
        Code.seq (.op (.copy scRow rRowDst)) <|
        Code.seq (ScatterEss.program.rename (scBank EC)) <|
        Code.seq (.op (.bin .add rRowDst rRowDst rK)) (.op (.bin .add rVi rVi rOne))) b
      (fun z t => t ≤ 11 * S.terminals.length + 13 ∧
        LoopInv EC g alivePtr aliveIdx termIdx ntBase dst fr₀ S adj' m₀ (vi + 1) z) := by
  wram_exec [(hb_cal rAlivePtr (by dsimp only [rAlivePtr]; decide)).trans hs.alivePtr_eq,
    (hb_cal rTermIdx (by dsimp only [rTermIdx]; decide)).trans hs.termIdx_eq,
    (hb_cal rRowDst (by dsimp only [rRowDst]; decide)).trans hs.rowDst_eq]
  refine WP.name fun c hc => ?_
  have hmem_succ := essGraphMem_take_succ EC adj' S hvi
  have hmem_le : essGraphMem EC adj' S.alive S.terminals (S.nonterminals.take (vi + 1)) ≤
      essGraphMem EC adj' S.alive S.terminals S.nonterminals :=
    sum_map_take_le S.nonterminals _ (vi + 1)
  have hsc_ne : ∀ i j : Fin 12, i ≠ j → scBank EC i ≠ scBank EC j :=
    fun _ _ h heq => h (scBank_inj EC heq)
  have hcall_sc := fill_step_sc_call (c := c) hwf hV hAlive hTermIdx hDisj_al hDisj_ti hDisj_dst
    hDisj_g hfit hs hvi (by rw [hc]; wram_simp) hb_lt_fr hl_out hl_nd hl_sub hout_ge_b hout_le
    (by have := hs.fr_le; omega)
    (by rw [hc, Data.comap_regs]; simp only [Data.set,
      Function.update_of_ne (hsc_ne ScatterEss.rOut ScatterEss.rRowDst (by decide)),
      Function.update_of_ne (hsc_ne ScatterEss.rOut ScatterEss.rTermIdx (by decide)),
      Function.update_of_ne (hsc_ne ScatterEss.rOut ScatterEss.rAlivePtr (by decide)),
      Function.update_self])
    (by rw [hc, Data.comap_regs]; simp only [Data.set,
      Function.update_of_ne (hsc_ne ScatterEss.rAlivePtr ScatterEss.rRowDst (by decide)),
      Function.update_of_ne (hsc_ne ScatterEss.rAlivePtr ScatterEss.rTermIdx (by decide)),
      Function.update_self])
    (by rw [hc, Data.comap_regs]; simp only [Data.set,
      Function.update_of_ne (hsc_ne ScatterEss.rTermIdx ScatterEss.rRowDst (by decide)),
      Function.update_self])
    (by rw [hc, Data.comap_regs]; simp only [Data.set, Function.update_self])
  refine WP.of_spec hcall_sc fun d ⟨hd_row, hd_frame, hd_cal⟩ => ?_
  have hd_s : ∀ i : Fin (regs EC), i.val < 12 → i.val ≠ 8 → d.regs i = s.regs i :=
    fun i hi hne => by
    have hcb : c.regs i = b.regs i := by
      rw [hc]; dsimp only [Data.set]
      repeat rw [Function.update_of_ne (by
        intro h; have := congrArg Fin.val h; dsimp only [scBank] at this; omega)]
    exact (hd_cal i (by omega)).trans (hcb.trans (hb_cal i hi))
  exact (fill_step_tail hwf hV hlive' hlen' hterm' hDisj_nt hDisj_dst hDisj_g hfit hs hvi hfr_le_b
    hfr_b_le hb_lt_fr hzero_b hl_ess hd_row hd_frame hd_s
    ((hd_cal rFr (by dsimp only [rFr]; decide)).trans (by rw [hc]; wram_simp))).mono
    fun z t ⟨ht, hinv⟩ => ⟨by omega, hinv⟩

/-- One iteration of `FillEssTable.body EC`: runs `EC` on `S.nonterminals[vi]` and scatters its
essential terminals into row `vi` of the destination table. -/
private theorem fill_step {EC : EssCallee} {w g alivePtr aliveIdx termIdx ntBase dst fr₀ : ℕ}
    {S : Algorithm.GLWState} {adj' : List (List ℕ)} {m₀ : ℕ → ℕ}
    (hEC : EssCalleeSpec EC) (hw : 2 ≤ w)
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hlive' : IsLiveAdj adj' S.alive) (hlen' : adj'.length = S.adj.length)
    (hterm' : ∀ t ∈ S.terminals, adj'.getD t [] = [])
    (hGraph : HoldsGraph m₀ g (compactAdj adj' S.alive) (compactTerminals S.alive S.terminals))
    (hAlive : Block.HoldsList alivePtr S.alive m₀)
    (hAliveIdx : ∀ v ∈ S.alive, m₀ (aliveIdx + v) = S.alive.idxOf v)
    (hTermIdx : ∀ t ∈ S.terminals, m₀ (termIdx + t) = S.terminals.idxOf t)
    (hNt : Block.HoldsList ntBase S.nonterminals m₀)
    (hDisj_al : alivePtr + S.alive.length ≤ dst) (hDisj_ai : aliveIdx + S.adj.length ≤ dst)
    (hDisj_ti : termIdx + S.adj.length ≤ dst) (hDisj_nt : ntBase + S.nonterminals.length ≤ dst)
    (hDisj_dst : dst + S.nonterminals.length * S.terminals.length ≤ g)
    (hDisj_g : g + graphSize S.alive.length S.terminals.length
      (edgeCount (compactAdj adj' S.alive)) ≤ fr₀)
    (hfit : Fits w (fr₀ + essGraphMem EC adj' S.alive S.terminals S.nonterminals))
    {s : Data (regs EC)} {vi : ℕ}
    (hs : LoopInv EC g alivePtr aliveIdx termIdx ntBase dst fr₀ S adj' m₀ vi s)
    (hvi : vi < S.nonterminals.length) :
    ∃ z, ExecWithin w (body EC) s z
        (EC.timeBound (compactAdj adj' S.alive) (compactTerminals S.alive S.terminals)
          (S.alive.idxOf S.nonterminals[vi]) + 11 * S.terminals.length + 20) ∧
      LoopInv EC g alivePtr aliveIdx termIdx ntBase dst fr₀ S adj' m₀ (vi + 1) z := by
  have hv_live : S.nonterminals[vi] ∈ S.alive := (List.mem_filter.mp (List.getElem_mem hvi)).left
  have hv_lt : S.nonterminals[vi] < S.adj.length := hwf.alive_lt _ hv_live
  have hread_v : s.mem (ntBase + vi) = S.nonterminals[vi] := by
    rw [hs.mem_below _ (by omega)]; exact hNt.get vi hvi
  have hread_v' : s.mem (aliveIdx + S.nonterminals[vi]) = S.alive.idxOf S.nonterminals[vi] := by
    rw [hs.mem_below _ (by omega)]; exact hAliveIdx _ hv_live
  refine WP.exists_execWithin ?_; unfold body
  wram_exec [hs.ntBase_eq, hs.vi_eq, hs.aliveIdx_eq, hs.g_eq, hread_v, hread_v',
    hfit.of_le (u := ntBase + vi) (by omega),
    hfit.of_le (u := aliveIdx + S.nonterminals[vi]) (by omega)]
  refine WP.name fun a ha => ?_
  have ha_cal : ∀ i : Fin (regs EC), i.val < 12 → a.regs i = s.regs i := fun i hi => by
    rw [ha]; dsimp only [Data.set]
    repeat rw [Function.update_of_ne (by
      intro h; have := congrArg Fin.val h; dsimp only [ecBank, rVPrime, rV, rAddr] at this; omega)]
  have hcall_ec := fill_step_ec_call hEC hw hwf hV hlive' hterm' hGraph hDisj_dst hDisj_g hfit hs
    hvi (by rw [ha]; wram_simp) ha_cal
    (by rw [ha, Data.comap_regs]; simp only [Data.set,
      Function.update_of_ne (fun h => hEC.rGraph_ne_rFr (ecBank_inj EC h)),
      Function.update_of_ne (fun h => hEC.rGraph_ne_rVertex (ecBank_inj EC h)),
      Function.update_self])
    (by rw [ha, Data.comap_regs]; simp only [Data.set,
      Function.update_of_ne (fun h => hEC.rVertex_ne_rFr (ecBank_inj EC h)), Function.update_self])
    (by rw [ha, Data.comap_regs]; simp only [Data.set, Function.update_self])
  refine WP.of_spec hcall_ec fun b ⟨⟨l, hl_out, hl_nd, hl_sub, hl_ess, hfr_le_b, hfr_b_le,
      hout_ge_b, hout_le, hb_lt_fr, hzero_b⟩, hb_cal⟩ => ?_
  exact (fill_step_after_ec hwf hV hlive' hlen' hterm' hAlive hTermIdx hDisj_al hDisj_ti hDisj_nt
    hDisj_dst hDisj_g hfit hs hvi hb_cal hl_out hl_nd hl_sub hl_ess hfr_le_b hfr_b_le hout_ge_b
    hout_le hb_lt_fr hzero_b).mono fun z t ⟨ht, hinv⟩ => ⟨by omega, hinv⟩

/-- Helper: expands the linear potential sum for `FillEssTable.exec`. -/
private theorem essGraphTime_pot_eq (EC : EssCallee) (adj' : List (List ℕ))
    (alive ts nt : List ℕ) :
    (nt.map fun v =>
      EC.timeBound (compactAdj adj' alive) (compactTerminals alive ts)
        (alive.idxOf v) + 11 * ts.length + 22).sum =
      essGraphTime EC adj' alive ts nt + (11 * ts.length + 22) * nt.length := by
  unfold essGraphTime
  induction nt with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

/-- Execution specification of `FillEssTable.program EC`. -/
theorem exec {EC : EssCallee} {w g alivePtr aliveIdx termIdx ntBase dst : ℕ}
    {S : Algorithm.GLWState} {adj' : List (List ℕ)} (x : Data (regs EC))
    (hEC : EssCalleeSpec EC) (hw : 2 ≤ w)
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hlive' : IsLiveAdj adj' S.alive)
    (hlen' : adj'.length = S.adj.length)
    (hterm' : ∀ t ∈ S.terminals, adj'.getD t [] = [])
    (hGraph : HoldsGraph x.mem g (compactAdj adj' S.alive) (compactTerminals S.alive S.terminals))
    (hAlive : Block.HoldsList alivePtr S.alive x.mem)
    (hAliveIdx : ∀ v ∈ S.alive, x.mem (aliveIdx + v) = S.alive.idxOf v)
    (hTermIdx : ∀ t ∈ S.terminals, x.mem (termIdx + t) = S.terminals.idxOf t)
    (hNt : Block.HoldsList ntBase S.nonterminals x.mem)
    (hZeroDst : ∀ a, dst ≤ a → a < dst + S.nonterminals.length * S.terminals.length → x.mem a = 0)
    (hZeroFr : ZeroAbove x.mem (x.regs rFr))
    (hDisj_al : alivePtr + S.alive.length ≤ dst)
    (hDisj_ai : aliveIdx + S.adj.length ≤ dst)
    (hDisj_ti : termIdx + S.adj.length ≤ dst)
    (hDisj_nt : ntBase + S.nonterminals.length ≤ dst)
    (hDisj_dst : dst + S.nonterminals.length * S.terminals.length ≤ g)
    (hDisj_g : g + graphSize S.alive.length S.terminals.length
      (edgeCount (compactAdj adj' S.alive)) ≤ x.regs rFr)
    (hg_r : x.regs rG = g) (hal_r : x.regs rAlivePtr = alivePtr)
    (hai_r : x.regs rAliveIdx = aliveIdx) (hti_r : x.regs rTermIdx = termIdx)
    (hntb_r : x.regs rNtBase = ntBase) (hntl_r : x.regs rNtLen = S.nonterminals.length)
    (hk_r : x.regs rK = S.terminals.length) (hdst_r : x.regs rDst = dst)
    (hfit : Fits w (x.regs rFr + essGraphMem EC adj' S.alive S.terminals S.nonterminals)) :
    ∃ y, ExecWithin w (program EC) x y
        (essGraphTime EC adj' S.alive S.terminals S.nonterminals +
          (11 * S.terminals.length + 22) * S.nonterminals.length + 5) ∧
      Spec EC x y S adj' := by
  set fr₀ := x.regs rFr with hfr₀_def
  have hf1 : Fits w 1 := hfit.of_le (by unfold graphSize at hDisj_g; omega)
  refine WP.exists_execWithin ?_; unfold program
  wram_exec [hdst_r, hf1]
  let I (t : Data (regs EC)) : Prop :=
    ∃ vi ≤ S.nonterminals.length,
      LoopInv EC g alivePtr aliveIdx termIdx ntBase dst fr₀ S adj' x.mem vi t
  let pot (t : Data (regs EC)) : ℕ :=
    ((S.nonterminals.drop (t.regs rVi)).map fun v =>
      EC.timeBound (compactAdj adj' S.alive) (compactTerminals S.alive S.terminals)
        (S.alive.idxOf v) + 11 * S.terminals.length + 22).sum
  have hstep : ∀ t, I t → (Cond.lt rVi rNtLen).Holds t →
      ∃ z T, ExecWithin w (body EC) t z T ∧ I z ∧ T + 2 + pot z ≤ pot t := by
    intro t ⟨vi, _, hinv⟩ hc
    have hvilt : vi < S.nonterminals.length := by
      have hlt : t.regs rVi < t.regs rNtLen := Cond.holds_lt.mp hc
      rw [hinv.vi_eq, hinv.ntLen_eq] at hlt; exact hlt
    obtain ⟨z, hz, hinv'⟩ := fill_step hEC hw hwf hV hlive' hlen' hterm' hGraph hAlive hAliveIdx
      hTermIdx hNt hDisj_al hDisj_ai hDisj_ti hDisj_nt hDisj_dst hDisj_g hfit hinv hvilt
    refine ⟨z, _, hz, ⟨vi + 1, by omega, hinv'⟩, ?_⟩
    dsimp only [pot]
    rw [hinv.vi_eq, hinv'.vi_eq, List.drop_eq_getElem_cons hvilt, List.map_cons, List.sum_cons]
  have hI0 : I (((x.set rVi 0).set rRowDst dst).set rOne 1) :=
    ⟨0, Nat.zero_le _, by wram_simp [hg_r], by wram_simp [hal_r], by wram_simp [hai_r],
      by wram_simp [hti_r], by wram_simp [hntb_r], by wram_simp [hntl_r], by wram_simp [hk_r],
      by wram_simp [hdst_r], by wram_simp, by wram_simp [Nat.zero_mul, Nat.add_zero], by wram_simp,
      by wram_simp [hfr₀_def]; exact le_rfl,
      by wram_simp [hfr₀_def, essGraphMem, List.take_zero, List.map_nil, List.sum_nil]
         exact le_rfl,
      fun _ hr => by omega,
      fun a ha1 ha2 => by wram_simp at ha1 ⊢; exact hZeroDst a (by omega) ha2,
      fun _ _ => rfl, fun _ _ _ => rfl, by wram_simp [hfr₀_def]; exact hZeroFr⟩
  refine WP.of_spec (ExecWithin.loop_potential I pot hstep hI0) fun z ⟨⟨vi, _, hinv⟩, hstop⟩ => ?_
  have hvi_eq : vi = S.nonterminals.length := by
    have hge : ¬ z.regs rVi < z.regs rNtLen := fun h => hstop (Cond.holds_lt.mpr h)
    rw [hinv.vi_eq, hinv.ntLen_eq] at hge; omega
  subst hvi_eq
  have hpot0 : pot (((x.set rVi 0).set rRowDst dst).set rOne 1) =
      essGraphTime EC adj' S.alive S.terminals S.nonterminals +
        (11 * S.terminals.length + 22) * S.nonterminals.length := by
    dsimp only [pot]; wram_simp [List.drop_zero]; exact essGraphTime_pot_eq EC adj' _ _ _
  refine ⟨by rw [hpot0],
    ⟨⟨fun r hr ti hti => by rw [hdst_r]; exact hinv.rows r hr hr ti hti⟩,
      hinv.fr_ge, by simpa only [List.take_length] using hinv.fr_le,
      by rw [hdst_r]; exact hinv.mem_below,
      by rw [hdst_r]; exact hinv.mem_mid, hinv.zero_above⟩⟩

end FillEssTable


end Papers.arxiv_2608_30945.RAM.SafeEdge

end
