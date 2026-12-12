/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.SafeEdge.Defs

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Accumulating criticality costs on the word RAM

This file implements `ComputeCrt`, a two-level word-RAM loop that combines the essentiality table
`essG` of `G` with the `|E|` essentiality tables `essDel` of `G ∖ e_i` to fill the exact
criticality-cost table `crt_v(t) = S.criticalityCost E v t` in `O(|E| · nt · k)` instructions.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SafeEdge

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib
open Papers.arxiv_2608_30945.RAM.Weighted


namespace ComputeCrt

/-- Input: `eLen = E.length` (preserved). -/
abbrev rELen : Fin 14 := 0
/-- Input: `cells = ntLen * k` (preserved). -/
abbrev rCells : Fin 14 := 1
/-- Input: `essG` base address (preserved). -/
abbrev rEssG : Fin 14 := 2
/-- Input: `essDel` base address (preserved). -/
abbrev rEssDel : Fin 14 := 3
/-- Input: `crt` base address (preserved). -/
abbrev rCrt : Fin 14 := 4
/-- Outer loop counter `i`. -/
abbrev rI : Fin 14 := 5
/-- Current slice pointer `essDel + i * cells`. -/
abbrev rSlicePtr : Fin 14 := 6
/-- Inner loop counter `c`. -/
abbrev rC : Fin 14 := 7
/-- Constant `1`. -/
abbrev rOne : Fin 14 := 8
/-- Constant `0`. -/
abbrev rZero : Fin 14 := 9
/-- Scratch address register. -/
abbrev rAddr : Fin 14 := 10
/-- Loaded `essG[c]`. -/
abbrev rValG : Fin 14 := 11
/-- Loaded `essDel[i * cells + c]`. -/
abbrev rValD : Fin 14 := 12
/-- Loaded `crt[c]`. -/
abbrev rOld : Fin 14 := 13

/-- Inner loop body: increment `crt[c]` iff `essG[c] ≠ 0` and `essDel[i * cells + c] = 0`. -/
@[expose] def innerBody : Code .standard 14 := ram[
  rAddr ← rEssG + rC;
  rValG ← *rAddr;
  if rValG = rZero then [
    rOld ← rOld
  ] else [
    rAddr ← rSlicePtr + rC;
    rValD ← *rAddr;
    if rValD = rZero then [
      rAddr ← rCrt + rC;
      rOld ← *rAddr;
      rOld ← rOld + rOne;
      *rAddr ← rOld
    ] else [
      rOld ← rOld
    ]
  ];
  rC ← rC + rOne ]

/-- Outer loop body: process one secondary edge `e_i`. -/
@[expose] def outerBody : Code .standard 14 := ram[
  rC ← #0;
  while rC < rCells do [ ⟪innerBody⟫ ];
  rSlicePtr ← rSlicePtr + rCells;
  rI ← rI + rOne ]

/-- Full routine `ComputeCrt`. -/
@[expose] def program : Code .standard 14 := ram[
  rOne ← #1;
  rZero ← #0;
  rI ← #0;
  rSlicePtr ← rEssDel;
  while rI < rELen do [ ⟪outerBody⟫ ] ]

/-- `ComputeCrt.program` is `rand`-free. -/
theorem isRandFree : program.IsRandFree := by decide

/-- Quotient and remainder characterization for `vi' * k + ti' = c` with `ti' < k`. -/
private theorem eq_div_mod_of_mul_add {k c vi' ti' : ℕ} (hme : vi' * k + ti' = c)
    (hti' : ti' < k) : vi' = c / k ∧ ti' = c % k := by
  have hk : 0 < k := by omega
  constructor
  · have h1 := congrArg (· / k) hme
    rw [Nat.mul_comm vi' k, Nat.mul_add_div hk, Nat.div_eq_of_lt hti', Nat.add_zero] at h1
    exact h1
  · have h1 := congrArg (· % k) hme
    rw [Nat.mul_comm vi' k, Nat.mul_add_mod, Nat.mod_eq_of_lt hti'] at h1
    exact h1

/-- Inner-loop invariant for accumulating criticality increments across `(v, t)` cells for one
secondary edge `e_i`. -/
private structure InnerInv (essG essDel crt i : ℕ) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) (m₀ : ℕ → ℕ) (c : ℕ) (s : Data 14) : Prop where
  eLen_eq : s.regs rELen = E.length
  cells_eq : s.regs rCells = S.nonterminals.length * S.terminals.length
  essG_eq : s.regs rEssG = essG
  essDel_eq : s.regs rEssDel = essDel
  crt_eq : s.regs rCrt = crt
  i_eq : s.regs rI = i
  slice_eq : s.regs rSlicePtr = essDel + i * (S.nonterminals.length * S.terminals.length)
  one_eq : s.regs rOne = 1
  zero_eq : s.regs rZero = 0
  entries : ∀ vi (hvi : vi < S.nonterminals.length) ti (hti : ti < S.terminals.length),
    s.mem (crt + vi * S.terminals.length + ti) =
      ((E.take (if vi * S.terminals.length + ti < c then i + 1 else i)).filter fun e =>
        Algorithm.isCritical S.adj S.terminals e S.nonterminals[vi] S.terminals[ti]).length
  frame : MemUnchangedOutside m₀ s.mem crt (crt + S.nonterminals.length * S.terminals.length)

/-- Helper: advances the `entries` invariant from cell `c` to `c + 1` when edge `E[i]` is not
critical for the `(v, t)` pair at cell `c` (so memory is unchanged). -/
private theorem crt_entries_keep {crt i c : ℕ} {S : Algorithm.GLWState} {E : List (ℕ × ℕ)}
    {mem : ℕ → ℕ} (hi : i < E.length) (hc : c < S.nonterminals.length * S.terminals.length)
    (hent : ∀ vi (hvi : vi < S.nonterminals.length) ti (hti : ti < S.terminals.length),
      mem (crt + vi * S.terminals.length + ti) =
        ((E.take (if vi * S.terminals.length + ti < c then i + 1 else i)).filter fun e =>
          Algorithm.isCritical S.adj S.terminals e S.nonterminals[vi] S.terminals[ti]).length)
    (hnc : Algorithm.isCritical S.adj S.terminals E[i]
      (S.nonterminals[c / S.terminals.length]'((cell_div_mod hc).left))
      (S.terminals[c % S.terminals.length]'((cell_div_mod hc).right.left)) = false) :
    ∀ vi (hvi : vi < S.nonterminals.length) ti (hti : ti < S.terminals.length),
      mem (crt + vi * S.terminals.length + ti) =
        ((E.take (if vi * S.terminals.length + ti < c + 1 then i + 1 else i)).filter fun e =>
          Algorithm.isCritical S.adj S.terminals e S.nonterminals[vi] S.terminals[ti]).length := by
  obtain ⟨hvi, hti, hcmul⟩ := cell_div_mod hc
  have htake_e : E.take (i + 1) = E.take i ++ [E[i]] := List.take_succ_eq_append_getElem hi
  intro vi' hvi' ti' hti'
  by_cases hme : vi' * S.terminals.length + ti' = c
  · obtain ⟨hvi_e, hti_e⟩ := eq_div_mod_of_mul_add hme hti'
    subst hvi_e hti_e
    rw [hent _ hvi _ hti]
    simp only [hcmul, Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, htake_e,
      List.filter_append, List.filter_cons, hnc, Bool.false_eq_true, List.filter_nil,
      List.append_nil]
  · rw [hent vi' hvi' ti' hti']
    have hiff : vi' * S.terminals.length + ti' < c ↔ vi' * S.terminals.length + ti' < c + 1 :=
      ⟨by omega, by omega⟩
    simp only [hiff]

/-- Helper: advances the `entries` invariant from cell `c` to `c + 1` when edge `E[i]` is critical
for the `(v, t)` pair at cell `c` and `mem (crt + c)` is incremented by `1`. -/
private theorem crt_entries_inc {crt i c : ℕ} {S : Algorithm.GLWState} {E : List (ℕ × ℕ)}
    {mem : ℕ → ℕ} (hi : i < E.length) (hc : c < S.nonterminals.length * S.terminals.length)
    (hent : ∀ vi (hvi : vi < S.nonterminals.length) ti (hti : ti < S.terminals.length),
      mem (crt + vi * S.terminals.length + ti) =
        ((E.take (if vi * S.terminals.length + ti < c then i + 1 else i)).filter fun e =>
          Algorithm.isCritical S.adj S.terminals e S.nonterminals[vi] S.terminals[ti]).length)
    (hcr : Algorithm.isCritical S.adj S.terminals E[i]
      (S.nonterminals[c / S.terminals.length]'((cell_div_mod hc).left))
      (S.terminals[c % S.terminals.length]'((cell_div_mod hc).right.left)) = true) :
    let v := S.nonterminals[c / S.terminals.length]'((cell_div_mod hc).left)
    let t := S.terminals[c % S.terminals.length]'((cell_div_mod hc).right.left)
    let newVal :=
      ((E.take i).filter fun e => Algorithm.isCritical S.adj S.terminals e v t).length + 1
    ∀ vi (hvi : vi < S.nonterminals.length) ti (hti : ti < S.terminals.length),
      Function.update mem (crt + c) newVal (crt + vi * S.terminals.length + ti) =
        ((E.take (if vi * S.terminals.length + ti < c + 1 then i + 1 else i)).filter fun e =>
          Algorithm.isCritical S.adj S.terminals e S.nonterminals[vi] S.terminals[ti]).length := by
  intro v t newVal vi' hvi' ti' hti'
  have htake_e : E.take (i + 1) = E.take i ++ [E[i]] := List.take_succ_eq_append_getElem hi
  by_cases hme : vi' * S.terminals.length + ti' = c
  · obtain ⟨hvi_e, hti_e⟩ := eq_div_mod_of_mul_add hme hti'
    subst hvi_e hti_e
    rw [show crt + c / S.terminals.length * S.terminals.length + c % S.terminals.length =
        crt + c by omega, Function.update_self]
    simp only [hme, Nat.lt_succ_self, ↓reduceIte, htake_e, List.filter_append, List.filter_cons,
      hcr, List.filter_nil, List.length_append, List.length_singleton, newVal, v, t]
  · rw [Function.update_of_ne (by omega), hent vi' hvi' ti' hti']
    have hiff : vi' * S.terminals.length + ti' < c ↔ vi' * S.terminals.length + ti' < c + 1 :=
      ⟨by omega, by omega⟩
    simp only [hiff]

/-- Helper: `(if b then 1 else 0) = 0` implies `b = false`. -/
private theorem bool_eq_false_of_ite_zero {b : Bool} (h : (if b then 1 else 0) = 0) :
    b = false := by
  cases b
  · rfl
  · exact absurd h one_ne_zero

/-- Helper: `(if b then 1 else 0) ≠ 0` implies `b = true`. -/
private theorem bool_eq_true_of_ite_ne_zero {b : Bool} (h : (if b then 1 else 0) ≠ 0) :
    b = true := by
  cases b
  · exact absurd rfl h
  · rfl

/-- Helper: lifts `InnerInv` across a non-critical cell step that preserves memory and fixed
registers. -/
private theorem innerInv_of_keep {essG essDel crt i c : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ} {s z : Data 14}
    (hi : i < E.length) (hc : c < S.nonterminals.length * S.terminals.length)
    (hs : InnerInv essG essDel crt i S E m₀ c s)
    (hmem : z.mem = s.mem)
    (hregs : ∀ r : Fin 14, r ≠ rAddr → r ≠ rValG → r ≠ rValD → r ≠ rOld → r ≠ rC →
      z.regs r = s.regs r)
    (hnc : Algorithm.isCritical S.adj S.terminals E[i]
      (S.nonterminals[c / S.terminals.length]'((cell_div_mod hc).left))
      (S.terminals[c % S.terminals.length]'((cell_div_mod hc).right.left)) = false) :
    InnerInv essG essDel crt i S E m₀ (c + 1) z where
  eLen_eq := (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.eLen_eq
  cells_eq :=
    (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.cells_eq
  essG_eq := (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.essG_eq
  essDel_eq :=
    (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.essDel_eq
  crt_eq := (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.crt_eq
  i_eq := (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.i_eq
  slice_eq :=
    (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.slice_eq
  one_eq := (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.one_eq
  zero_eq := (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.zero_eq
  entries := hmem ▸ crt_entries_keep hi hc hs.entries hnc
  frame := hmem ▸ hs.frame

/-- Helper: memory reads and slice-address bound at cell `c` during `innerBody`. -/
private theorem inner_reads {essG essDel crt i c : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ} {s : Data 14}
    (hEssG : HoldsEssTable m₀ essG S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v))
    (hEssDel : HoldsEssDelTable m₀ essDel E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v))
    (hdisj_g : essG + S.nonterminals.length * S.terminals.length ≤ crt)
    (hdisj_d : essDel + E.length * (S.nonterminals.length * S.terminals.length) ≤ crt)
    (hi : i < E.length) (hc : c < S.nonterminals.length * S.terminals.length)
    (hs : InnerInv essG essDel crt i S E m₀ c s) :
    let v := S.nonterminals[c / S.terminals.length]'((cell_div_mod hc).left)
    let t := S.terminals[c % S.terminals.length]'((cell_div_mod hc).right.left)
    essDel + i * (S.nonterminals.length * S.terminals.length) + c < crt ∧
    s.mem (essG + c) = (if Algorithm.isEssential S.adj S.terminals t v then 1 else 0) ∧
    s.mem (essDel + i * (S.nonterminals.length * S.terminals.length) + c) =
      (if Algorithm.isEssential (Algorithm.deleteArc S.adj E[i].1 E[i].2) S.terminals t v
        then 1 else 0) ∧
    s.mem (crt + c) =
      ((E.take i).filter fun e => Algorithm.isCritical S.adj S.terminals e v t).length := by
  obtain ⟨hvi, hti, hcmul⟩ := cell_div_mod hc
  have hlt_d : essDel + i * (S.nonterminals.length * S.terminals.length) + c < crt := by
    have h1 : (i + 1) * (S.nonterminals.length * S.terminals.length) ≤
        E.length * (S.nonterminals.length * S.terminals.length) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  refine ⟨hlt_d, ?_, ?_, ?_⟩
  · rw [hs.frame.eq_of_lt (by omega),
      show essG + c = essG + c / S.terminals.length * S.terminals.length + c % S.terminals.length
        by omega]
    exact hEssG.entry _ hvi _ hti
  · rw [hs.frame.eq_of_lt hlt_d,
      show essDel + i * (S.nonterminals.length * S.terminals.length) + c =
        essDel + i * (S.nonterminals.length * S.terminals.length) +
        c / S.terminals.length * S.terminals.length + c % S.terminals.length by omega]
    exact (hEssDel.slice i hi).entry _ hvi _ hti
  · rw [show crt + c = crt + c / S.terminals.length * S.terminals.length + c % S.terminals.length
        by omega, hs.entries _ hvi _ hti]
    simp only [show ¬ c / S.terminals.length * S.terminals.length + c % S.terminals.length < c
      by omega, ↓reduceIte]

/-- One iteration of `innerBody`: checks `essG[c]` and `essDel[i, c]`, incrementing `crt[c]` iff
edge `E[i]` is critical for cell `c`. -/
private theorem inner_step {w essG essDel crt i : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ}
    (hEssG : HoldsEssTable m₀ essG S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v))
    (hEssDel : HoldsEssDelTable m₀ essDel E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v))
    (hdisj_g : essG + S.nonterminals.length * S.terminals.length ≤ crt)
    (hdisj_d : essDel + E.length * (S.nonterminals.length * S.terminals.length) ≤ crt)
    (hi : i < E.length)
    (hfit_crt : Fits w (crt + S.nonterminals.length * S.terminals.length))
    (hfit_e : Fits w E.length)
    {s : Data 14} (hs : InnerInv essG essDel crt i S E m₀ (s.regs rC) s)
    (hc_lt : s.regs rC < S.nonterminals.length * S.terminals.length) :
    ∃ z, ExecWithin w innerBody s z 16 ∧
      InnerInv essG essDel crt i S E m₀ (s.regs rC + 1) z ∧
      z.regs rC = s.regs rC + 1 := by
  set c := s.regs rC with hc_def
  obtain ⟨hlt_d, hread_g, hread_d, hread_old⟩ :=
    inner_reads hEssG hEssDel hdisj_g hdisj_d hi hc_lt hs
  set v := S.nonterminals[c / S.terminals.length]'((cell_div_mod hc_lt).left)
  set t := S.terminals[c % S.terminals.length]'((cell_div_mod hc_lt).right.left)
  have hold_le : ((E.take i).filter fun e =>
      Algorithm.isCritical S.adj S.terminals e v t).length ≤ i :=
    (List.length_filter_le _ _).trans (List.length_take_le _ _)
  refine WP.exists_execWithin ?_; unfold innerBody
  wram_exec [← hc_def, hs.essG_eq, hs.zero_eq, hs.slice_eq, hs.crt_eq, hs.one_eq,
    hread_g, hread_d, hread_old, hfit_crt.of_le (u := essG + c) (by omega),
    hfit_crt.of_le (u := essDel + i * (S.nonterminals.length * S.terminals.length) + c) (by omega),
    hfit_crt.of_le (u := crt + c) (by omega),
    hfit_e.of_le (u := ((E.take i).filter fun e =>
      Algorithm.isCritical S.adj S.terminals e v t).length + 1) (by omega),
    hfit_crt.of_le (u := c + 1) (by omega)]
  · have hnf := bool_eq_false_of_ite_zero ‹_›
    exact ⟨innerInv_of_keep hi hc_lt hs (by wram_simp)
      (fun r h1 h2 _ h4 h5 => by
        simp only [Data.set, Function.update_of_ne h5, Function.update_of_ne h4,
          Function.update_of_ne h2, Function.update_of_ne h1])
      (by simp only [Algorithm.isCritical]; rw [hnf, Bool.false_and]), by wram_simp⟩
  · have hgt := bool_eq_true_of_ite_ne_zero ‹_›
    have hdf := bool_eq_false_of_ite_zero ‹_›
    have hcr : Algorithm.isCritical S.adj S.terminals E[i] v t = true := by
      simp only [Algorithm.isCritical]; rw [hgt, hdf, Bool.not_false, Bool.and_self]
    exact ⟨⟨by wram_simp [hs.eLen_eq], by wram_simp [hs.cells_eq], by wram_simp [hs.essG_eq],
      by wram_simp [hs.essDel_eq], by wram_simp [hs.crt_eq], by wram_simp [hs.i_eq],
      by wram_simp [hs.slice_eq], by wram_simp [hs.one_eq], by wram_simp [hs.zero_eq],
      by simp only [Data.set, Data.write]; exact crt_entries_inc hi hc_lt hs.entries hcr,
      by wram_simp; exact hs.frame.update (by omega) (by omega)⟩, by wram_simp⟩
  · have hdt := bool_eq_true_of_ite_ne_zero ‹_›
    exact ⟨innerInv_of_keep hi hc_lt hs (by wram_simp)
      (fun r h1 h2 h3 h4 h5 => by
        simp only [Data.set, Function.update_of_ne h5, Function.update_of_ne h4,
          Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1])
      (by simp only [Algorithm.isCritical]; rw [hdt, Bool.not_true, Bool.and_false]), by wram_simp⟩

/-- Outer-loop invariant for accumulating `crt[v, t]` over the first `i` secondary edges. -/
private structure OuterInv (essG essDel crt : ℕ) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) (m₀ : ℕ → ℕ) (i : ℕ) (s : Data 14) : Prop where
  eLen_eq : s.regs rELen = E.length
  cells_eq : s.regs rCells = S.nonterminals.length * S.terminals.length
  essG_eq : s.regs rEssG = essG
  essDel_eq : s.regs rEssDel = essDel
  crt_eq : s.regs rCrt = crt
  slice_eq : s.regs rSlicePtr = essDel + i * (S.nonterminals.length * S.terminals.length)
  one_eq : s.regs rOne = 1
  zero_eq : s.regs rZero = 0
  entries : ∀ vi (hvi : vi < S.nonterminals.length) ti (hti : ti < S.terminals.length),
    s.mem (crt + vi * S.terminals.length + ti) =
      ((E.take i).filter fun e =>
        Algorithm.isCritical S.adj S.terminals e S.nonterminals[vi] S.terminals[ti]).length
  frame : MemUnchangedOutside m₀ s.mem crt (crt + S.nonterminals.length * S.terminals.length)

/-- One outer iteration processes secondary edge `E[i]` and updates every `(v, t)` criticality
counter. -/
private theorem outer_step {w essG essDel crt : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ}
    (hEssG : HoldsEssTable m₀ essG S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v))
    (hEssDel : HoldsEssDelTable m₀ essDel E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v))
    (hdisj_g : essG + S.nonterminals.length * S.terminals.length ≤ crt)
    (hdisj_d : essDel + E.length * (S.nonterminals.length * S.terminals.length) ≤ crt)
    (hfit_crt : Fits w (crt + S.nonterminals.length * S.terminals.length))
    (hfit_e : Fits w E.length)
    {s : Data 14} (hs : OuterInv essG essDel crt S E m₀ (s.regs rI) s)
    (hi : s.regs rI < E.length) :
    ∃ z, ExecWithin w outerBody s z
        (18 * (S.nonterminals.length * S.terminals.length) + 5) ∧
      OuterInv essG essDel crt S E m₀ (s.regs rI + 1) z ∧
      z.regs rI = s.regs rI + 1 := by
  set i := s.regs rI with hi_def
  set cells := S.nonterminals.length * S.terminals.length
  have hEssG_s : HoldsEssTable s.mem essG S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v) :=
    hEssG.of_memUnchangedOutside_left hs.frame hdisj_g
  have hEssDel_s : HoldsEssDelTable s.mem essDel E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v) :=
    hEssDel.of_memUnchangedOutside_left hs.frame hdisj_d
  refine WP.exists_execWithin ?_
  unfold outerBody
  wram_exec []
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := cells) (T := 16)
    (index := rC) (limit := rCells) (body := innerBody)
    (InnerInv essG essDel crt i S E s.mem)
    (fun _ h => h.cells_eq)
    (fun _ h hlt => inner_step hEssG_s hEssDel_s hdisj_g hdisj_d hi hfit_crt hfit_e h hlt)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [hs.eLen_eq], by wram_simp [hs.cells_eq], by wram_simp [hs.essG_eq],
      by wram_simp [hs.essDel_eq], by wram_simp [hs.crt_eq], by wram_simp [← hi_def],
      by wram_simp [hs.slice_eq], by wram_simp [hs.one_eq], by wram_simp [hs.zero_eq],
      fun vi hvi ti hti => by
        wram_simp [Nat.not_lt_zero, ↓reduceIte]
        exact hs.entries vi hvi ti hti,
      MemUnchangedOutside.refl s.mem crt (crt + cells)⟩)
    fun u ⟨hu, _⟩ => ?_
  have hf_sl : Fits w (essDel + i * cells + cells) := hfit_crt.of_le (by
    have h1 : (i + 1) * cells ≤ E.length * cells := Nat.mul_le_mul_right cells hi
    rw [Nat.add_mul, Nat.one_mul] at h1; omega)
  have hf_i1 : Fits w (i + 1) := hfit_e.of_le (by omega)
  wram_exec [hu.slice_eq, hu.cells_eq, hu.i_eq, hu.one_eq, hf_sl, hf_i1]
  refine ⟨⟨by wram_simp [hu.eLen_eq], by wram_simp [hu.cells_eq], by wram_simp [hu.essG_eq],
    by wram_simp [hu.essDel_eq], by wram_simp [hu.crt_eq],
    by wram_simp; rw [Nat.add_mul, Nat.one_mul]; omega,
    by wram_simp [hu.one_eq], by wram_simp [hu.zero_eq], ?_, ?_⟩, by wram_simp⟩
  · intro vi hvi ti hti
    have hlt_c : vi * S.terminals.length + ti < cells := by
      have h1 : (vi + 1) * S.terminals.length ≤ cells := Nat.mul_le_mul_right _ hvi
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    wram_simp
    simpa only [hlt_c, ↓reduceIte] using hu.entries vi hvi ti hti
  · wram_simp
    exact (hs.frame.trans hu.frame).mono (by rw [min_self]) (by rw [max_self])

/-- Execution specification of `ComputeCrt.program`. -/
theorem exec {w essG essDel crt : ℕ} {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} (x : Data 14)
    (hEssG : HoldsEssTable x.mem essG S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v))
    (hEssDel : HoldsEssDelTable x.mem essDel E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v))
    (hZeroCrt : ∀ a, crt ≤ a → a < crt + S.nonterminals.length * S.terminals.length → x.mem a = 0)
    (hdisj_g : essG + S.nonterminals.length * S.terminals.length ≤ crt)
    (hdisj_d : essDel + E.length * (S.nonterminals.length * S.terminals.length) ≤ crt)
    (he_r : x.regs rELen = E.length)
    (hc_r : x.regs rCells = S.nonterminals.length * S.terminals.length)
    (hg_r : x.regs rEssG = essG) (hd_r : x.regs rEssDel = essDel) (hcrt_r : x.regs rCrt = crt)
    (hfit_crt : Fits w (crt + S.nonterminals.length * S.terminals.length))
    (hfit_e : Fits w E.length) (hfit_1 : Fits w 1) :
    ∃ y, ExecWithin w program x y
        ((18 * (S.nonterminals.length * S.terminals.length) + 7) * E.length + 6) ∧
      HoldsCrtTable y.mem crt S.nonterminals S.terminals (S.criticalityCost E) ∧
      MemUnchangedOutside x.mem y.mem crt (crt + S.nonterminals.length * S.terminals.length) := by
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hd_r, hfit_1]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := E.length)
    (T := 18 * (S.nonterminals.length * S.terminals.length) + 5)
    (index := rI) (limit := rELen) (body := outerBody)
    (OuterInv essG essDel crt S E x.mem)
    (fun _ h => h.eLen_eq)
    (fun _ h hi => outer_step hEssG hEssDel hdisj_g hdisj_d hfit_crt hfit_e h hi)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [he_r], by wram_simp [hc_r], by wram_simp [hg_r], by wram_simp [hd_r],
      by wram_simp [hcrt_r], by wram_simp [Nat.zero_mul, Nat.add_zero], by wram_simp, by wram_simp,
      fun vi hvi ti hti => by
        have hlt : vi * S.terminals.length + ti < S.nonterminals.length * S.terminals.length := by
          have h1 : (vi + 1) * S.terminals.length ≤ S.nonterminals.length * S.terminals.length :=
            Nat.mul_le_mul_right _ hvi
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        wram_simp [List.take_zero, List.filter_nil, List.length_nil]
        exact hZeroCrt _ (by omega) (by omega),
      MemUnchangedOutside.refl x.mem crt _⟩)
    fun z ⟨hz, _⟩ => ?_
  refine ⟨by wram_simp [Nat.mul_comm]; exact le_rfl, ⟨fun vi hvi ti hti => ?_⟩, hz.frame⟩
  simpa only [List.take_length, Algorithm.GLWState.criticalityCost] using hz.entries vi hvi ti hti

end ComputeCrt


end Papers.arxiv_2608_30945.RAM.SafeEdge

end
