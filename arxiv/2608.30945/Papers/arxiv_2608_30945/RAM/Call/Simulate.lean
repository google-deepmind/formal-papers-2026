/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Call
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Nat.Bitwise

/-!
# Structured interpreter for a flat word-RAM program in a memory window

Given a flat program `P : Program Basis.standard r` that runs at word size `w_P`, this file builds
a structured program `simulate P : Code Basis.standard (simRegs P)` that simulates `P` inside a
caller-owned memory window `[b, b + 2 ^ w_P)` at any larger word size `W ≥ w_P` with
`b + 2 ^ w_P ≤ 2 ^ W` and `1 ≤ W`.

To avoid assuming `P.length ≤ 2 ^ W`, the simulated program counter is stored in binary across
`pcBits P = Nat.log 2 P.length + 1` bit-registers (each holding `0` or `1`). Each loop iteration
dispatches through a binary decision tree on those bits (`dispatch P`), executes the simulated
instruction in the bank registers and shifted window `[b, b + 2 ^ w_P)`, replacing `Op.width` by
copying the `width` register holding `w_P`, and updates the `pc` bits (or copies the halt output
into `result` and clears `running`). Every simulated step takes at most `simStepCost P = O(log |P|)`
instructions, and `simulate P` is `rand`-free and never reads the physical word width `W`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM

/-! ## Interpreter register layout -/

/-- Number of bits used to hold the program counter of `P`. Every valid index `k < P.length`
satisfies `k < 2 ^ pcBits P`. -/
@[expose] def pcBits {r : ℕ} (P : Program Basis.standard r) : ℕ :=
  Nat.log 2 P.length + 1

/-- Total number of registers used by `simulate P`: `r` bank registers, `6` control/scratch
registers, and `pcBits P` program-counter bit registers. -/
@[expose] def simRegs {r : ℕ} (P : Program Basis.standard r) : ℕ :=
  r + 6 + pcBits P

namespace SimReg

variable {r : ℕ} {P : Program Basis.standard r}

/-- Simulated register `i` of `P`. -/
@[expose] def bank (i : Fin r) : Fin (simRegs P) :=
  ⟨i.1, by unfold simRegs; omega⟩

/-- Memory window base address `b`. -/
@[expose] def base : Fin (simRegs P) :=
  ⟨r, by unfold simRegs; omega⟩

/-- Simulated word size `w_P`. -/
@[expose] def width : Fin (simRegs P) :=
  ⟨r + 1, by unfold simRegs; omega⟩

/-- Loop flag: `1` while running, `0` after `halt`. -/
@[expose] def running : Fin (simRegs P) :=
  ⟨r + 2, by unfold simRegs; omega⟩

/-- Output register receiving the value of `halt i`. -/
@[expose] def result : Fin (simRegs P) :=
  ⟨r + 3, by unfold simRegs; omega⟩

/-- Constant `0` register used by loop and branch tests. -/
@[expose] def zero : Fin (simRegs P) :=
  ⟨r + 4, by unfold simRegs; omega⟩

/-- Scratch register for shifted memory addresses `b + a`. -/
@[expose] def tmp : Fin (simRegs P) :=
  ⟨r + 5, by unfold simRegs; omega⟩

/-- Bit `j` of the simulated program counter (`0` or `1`). -/
@[expose] def pcBit (j : Fin (pcBits P)) : Fin (simRegs P) :=
  ⟨r + 6 + j.1, by unfold simRegs; omega⟩

/-- `SimReg.bank` is injective. -/
theorem bank_injective : Function.Injective (bank (P := P)) := by
  intro i j h
  have hv : (bank (P := P) i).val = (bank (P := P) j).val := congrArg Fin.val h
  exact Fin.ext hv

end SimReg

/-! ## Interpreter code -/

/-- Write the bits of `t` at positions `js` into the corresponding `pcBit` registers. -/
@[expose] def setPCList {r : ℕ} (P : Program Basis.standard r) (t : ℕ) :
    List (Fin (pcBits P)) → Code Basis.standard (simRegs P)
  | [] => .op (.copy SimReg.tmp SimReg.tmp)
  | j :: js =>
    .seq (.op (.const (SimReg.pcBit j) (if t.testBit j.1 then 1 else 0)))
      (setPCList P t js)

/-- Set all `pcBit` registers to the binary representation of `t`. -/
@[expose] def setPC {r : ℕ} (P : Program Basis.standard r) (t : ℕ) :
    Code Basis.standard (simRegs P) :=
  setPCList P t (List.finRange (pcBits P))

/-- Compile one data instruction of `P` at index `idx`, followed by advancing `pc` to `idx + 1`. -/
@[expose] def compileOp {r : ℕ} (P : Program Basis.standard r) (idx : ℕ) :
    Op Basis.standard r → Code Basis.standard (simRegs P)
  | .const d v => .seq (.op (.const (SimReg.bank d) v)) (setPC P (idx + 1))
  | .copy d s => .seq (.op (.copy (SimReg.bank d) (SimReg.bank s))) (setPC P (idx + 1))
  | .alu f d args =>
    match f, args with
    | .bin g, args =>
      .seq (.op (.alu (.bin g) (SimReg.bank d) (SimReg.bank ∘ args))) (setPC P (idx + 1))
    | .width, _ =>
      .seq (.op (.copy (SimReg.bank d) SimReg.width)) (setPC P (idx + 1))
  | .load d a =>
    .seq (.op (.bin .add SimReg.tmp SimReg.base (SimReg.bank a)))
      (.seq (.op (.load (SimReg.bank d) SimReg.tmp)) (setPC P (idx + 1)))
  | .store a s =>
    .seq (.op (.bin .add SimReg.tmp SimReg.base (SimReg.bank a)))
      (.seq (.op (.store SimReg.tmp (SimReg.bank s))) (setPC P (idx + 1)))

/-- Compile one instruction `P[idx]?` of `P`. Faulting instructions (`none`, `rand`) are
unreachable on deterministic halting runs and compile to a harmless no-op. -/
@[expose] def compileInstr {r : ℕ} (P : Program Basis.standard r) (idx : ℕ) :
    Option (Instr Basis.standard r) → Code Basis.standard (simRegs P)
  | some (.op o) => compileOp P idx o
  | some (.jump t) => setPC P t
  | some (.branch c t) =>
    .branch (c.rename SimReg.bank) (setPC P t) (setPC P (idx + 1))
  | some (.halt i) =>
    .seq (.op (.copy SimReg.result (SimReg.bank i))) (.op (.copy SimReg.running SimReg.zero))
  | some (.rand _ _) | none => .op (.copy SimReg.tmp SimReg.tmp)

/-- Binary decision tree dispatching on the low `d` bits of `pc` starting from offset `idx`. -/
@[expose] def dispatchTree {r : ℕ} (P : Program Basis.standard r) :
    (d : ℕ) → d ≤ pcBits P → ℕ → Code Basis.standard (simRegs P)
  | 0, _, idx => compileInstr P idx (P[idx]?)
  | d + 1, hd, idx =>
    .branch (.eq (SimReg.pcBit ⟨d, by omega⟩) SimReg.zero)
      (dispatchTree P d (by omega) idx)
      (dispatchTree P d (by omega) (idx + 2 ^ d))

/-- One simulated step of `P`: dispatch on the `pcBit` registers and execute `P[pc]?`. -/
@[expose] def dispatch {r : ℕ} (P : Program Basis.standard r) :
    Code Basis.standard (simRegs P) :=
  dispatchTree P (pcBits P) le_rfl 0

/-- The main simulation loop: repeatedly execute `dispatch P` while `0 < running`. -/
@[expose] def simulateLoop {r : ℕ} (P : Program Basis.standard r) :
    Code Basis.standard (simRegs P) :=
  .loop (.lt SimReg.zero SimReg.running) (dispatch P)

/-- Full structured interpreter for `P` starting at `pc = 0`: initializes `zero`, `running`, and
the `pcBit` registers, then runs `simulateLoop P`. -/
@[expose] def simulate {r : ℕ} (P : Program Basis.standard r) :
    Code Basis.standard (simRegs P) :=
  .seq (.op (.const SimReg.zero 0))
    (.seq (.op (.const SimReg.running 1))
      (.seq (setPC P 0) (simulateLoop P)))

/-! ## Cost bounds and static properties -/

/-- Instruction-count bound for one execution of `dispatch P`. -/
@[expose] def dispatchCost {r : ℕ} (P : Program Basis.standard r) : ℕ :=
  3 * pcBits P + 3

/-- Instruction-count bound per loop iteration of `simulateLoop P` (including loop overhead). -/
@[expose] def simStepCost {r : ℕ} (P : Program Basis.standard r) : ℕ :=
  dispatchCost P + 2

/-- Constant instruction-count overhead of `simulate P` beyond `n * simStepCost P`. -/
@[expose] def simInitCost {r : ℕ} (P : Program Basis.standard r) : ℕ :=
  pcBits P + 5

private theorem isRandFree_setPCList {r : ℕ} (P : Program Basis.standard r) (t : ℕ)
    (js : List (Fin (pcBits P))) : (setPCList P t js).IsRandFree := by
  induction js with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

private theorem isRandFree_compileOp {r : ℕ} (P : Program Basis.standard r) (idx : ℕ)
    (o : Op Basis.standard r) : (compileOp P idx o).IsRandFree := by
  cases o with
  | const | copy => exact ⟨trivial, isRandFree_setPCList P _ _⟩
  | alu f d args =>
    cases f with
    | bin | width => exact ⟨trivial, isRandFree_setPCList P _ _⟩
  | load | store => exact ⟨trivial, trivial, isRandFree_setPCList P _ _⟩

private theorem isRandFree_compileInstr {r : ℕ} (P : Program Basis.standard r) (idx : ℕ)
    (ins : Option (Instr Basis.standard r)) : (compileInstr P idx ins).IsRandFree := by
  cases ins with
  | none => trivial
  | some i =>
    cases i with
    | op o => exact isRandFree_compileOp P idx o
    | jump t => exact isRandFree_setPCList P t _
    | branch _ t => exact ⟨isRandFree_setPCList P t _, isRandFree_setPCList P (idx + 1) _⟩
    | halt => exact ⟨trivial, trivial⟩
    | rand => trivial

private theorem isRandFree_dispatchTree {r : ℕ} (P : Program Basis.standard r)
    (d : ℕ) (hd : d ≤ pcBits P) (idx : ℕ) : (dispatchTree P d hd idx).IsRandFree := by
  induction d generalizing idx with
  | zero => exact isRandFree_compileInstr P idx _
  | succ d ih => exact ⟨ih (by omega) idx, ih (by omega) (idx + 2 ^ d)⟩

/-- `simulate P` contains no `rand` instruction. -/
theorem isRandFree_simulate {r : ℕ} (P : Program Basis.standard r) : (simulate P).IsRandFree :=
  ⟨trivial, trivial, isRandFree_setPCList P 0 _, isRandFree_dispatchTree P (pcBits P) le_rfl 0⟩

private theorem not_readsWidth_setPCList {r : ℕ} (P : Program Basis.standard r) (t : ℕ)
    (js : List (Fin (pcBits P))) : ¬(setPCList P t js).ReadsWidth := by
  induction js with
  | nil => exact id
  | cons _ _ ih =>
    intro h
    rcases h with h | h
    · exact h
    · exact ih h

private theorem not_readsWidth_compileOp {r : ℕ} (P : Program Basis.standard r) (idx : ℕ)
    (o : Op Basis.standard r) : ¬(compileOp P idx o).ReadsWidth := by
  cases o with
  | const | copy =>
    rintro (h | h)
    · exact h
    · exact not_readsWidth_setPCList P _ _ h
  | alu f d args =>
    cases f with
    | bin g =>
      rintro (h | h)
      · exact StandardOp.noConfusion h
      · exact not_readsWidth_setPCList P _ _ h
    | width =>
      rintro (h | h)
      · exact h
      · exact not_readsWidth_setPCList P _ _ h
  | load | store =>
    rintro (h | h | h)
    · exact StandardOp.noConfusion h
    · exact h
    · exact not_readsWidth_setPCList P _ _ h

private theorem not_readsWidth_compileInstr {r : ℕ} (P : Program Basis.standard r) (idx : ℕ)
    (ins : Option (Instr Basis.standard r)) : ¬(compileInstr P idx ins).ReadsWidth := by
  cases ins with
  | none => exact id
  | some i =>
    cases i with
    | op o => exact not_readsWidth_compileOp P idx o
    | jump t => exact not_readsWidth_setPCList P t _
    | branch _ t =>
      rintro (h | h)
      · exact not_readsWidth_setPCList P t _ h
      · exact not_readsWidth_setPCList P (idx + 1) _ h
    | halt =>
      rintro (h | h) <;> exact h
    | rand => exact id

private theorem not_readsWidth_dispatchTree {r : ℕ} (P : Program Basis.standard r)
    (d : ℕ) (hd : d ≤ pcBits P) (idx : ℕ) : ¬(dispatchTree P d hd idx).ReadsWidth := by
  induction d generalizing idx with
  | zero => exact not_readsWidth_compileInstr P idx _
  | succ d ih =>
    rintro (h | h)
    · exact ih (by omega) idx h
    · exact ih (by omega) (idx + 2 ^ d) h

/-- `simulate P` never reads the physical machine word width `W`. -/
theorem not_readsWidth_simulate {r : ℕ} (P : Program Basis.standard r) :
    ¬(simulate P).ReadsWidth := by
  rintro (h | h | h | h)
  · exact h
  · exact h
  · exact not_readsWidth_setPCList P 0 _ h
  · exact not_readsWidth_dispatchTree P (pcBits P) le_rfl 0 h

/-! ## Simulation invariants -/

/-- Configuration matching `P`'s state `s` inside `simulateLoop P` with window
`[b, b + 2 ^ w_P)`. -/
structure SimMatches {r : ℕ} (P : Program Basis.standard r) (w_P b : ℕ)
    (s : State r) (x : Data (simRegs P)) : Prop where
  /-- The bank registers match `P`'s register file. -/
  regs_eq : ∀ i : Fin r, x.regs (SimReg.bank i) = s.data.regs i
  /-- The `pcBit` registers hold the low `pcBits P` bits of `s.pc`. -/
  pc_eq : ∀ j : Fin (pcBits P), x.regs (SimReg.pcBit j) = if s.pc.testBit j.1 then 1 else 0
  /-- The base register holds `b`. -/
  base_eq : x.regs SimReg.base = b
  /-- The width register holds `w_P`. -/
  width_eq : x.regs SimReg.width = w_P
  /-- The zero register holds `0`. -/
  zero_eq : x.regs SimReg.zero = 0
  /-- The running flag holds `1`. -/
  running_eq : x.regs SimReg.running = 1
  /-- The memory window `[b, b + 2 ^ w_P)` matches `P`'s memory on `[0, 2 ^ w_P)`. -/
  mem_eq : ∀ a < 2 ^ w_P, x.mem (b + a) = s.data.mem a

/-- Initial configuration for `simulate P` starting from `P`'s initial data `d₀` at `pc = 0`. -/
structure SimInit {r : ℕ} (P : Program Basis.standard r) (w_P b : ℕ)
    (d₀ : Data r) (x : Data (simRegs P)) : Prop where
  /-- The bank registers hold `d₀`'s registers. -/
  regs_eq : ∀ i : Fin r, x.regs (SimReg.bank i) = d₀.regs i
  /-- The base register holds `b`. -/
  base_eq : x.regs SimReg.base = b
  /-- The width register holds `w_P`. -/
  width_eq : x.regs SimReg.width = w_P
  /-- The memory window `[b, b + 2 ^ w_P)` holds `d₀`'s memory on `[0, 2 ^ w_P)`. -/
  mem_eq : ∀ a < 2 ^ w_P, x.mem (b + a) = d₀.mem a

/-- Postcondition after `simulate P` or `simulateLoop P` halts in `P`'s final state `t` with
output `v`, relative to initial memory `mem₀`. -/
structure SimHalted {r : ℕ} (P : Program Basis.standard r) (w_P b : ℕ)
    (t : State r) (v : ℕ) (mem₀ : ℕ → ℕ) (y : Data (simRegs P)) : Prop where
  /-- The result register holds `P`'s halt value `v`. -/
  result_eq : y.regs SimReg.result = v
  /-- The bank registers hold `P`'s final register file. -/
  regs_eq : ∀ i : Fin r, y.regs (SimReg.bank i) = t.data.regs i
  /-- The base register still holds `b`. -/
  base_eq : y.regs SimReg.base = b
  /-- The width register still holds `w_P`. -/
  width_eq : y.regs SimReg.width = w_P
  /-- The running flag is `0`. -/
  running_eq : y.regs SimReg.running = 0
  /-- The zero register still holds `0`. -/
  zero_eq : y.regs SimReg.zero = 0
  /-- The memory window `[b, b + 2 ^ w_P)` matches `P`'s final memory. -/
  mem_window : ∀ a < 2 ^ w_P, y.mem (b + a) = t.data.mem a
  /-- Every memory cell outside `[b, b + 2 ^ w_P)` is unchanged from `mem₀`. -/
  mem_frame : ∀ a, a < b ∨ b + 2 ^ w_P ≤ a → y.mem a = mem₀ a

/-! ## Verification of `setPC` -/

/-- `1` fits in any word width `W ≥ 1`. -/
private theorem fits_one_of_pos {W : ℕ} (hW : 1 ≤ W) : Fits W 1 :=
  fits_one (by omega)

/-- Any bit (`0` or `1`) fits in any word width `W ≥ 1`. -/
private theorem fits_bit {W : ℕ} (hW : 1 ≤ W) (b : Bool) : Fits W (if b then 1 else 0) := by
  cases b
  · exact fits_zero W
  · exact fits_one_of_pos hW

/-- Two `Fin` indices with distinct values are distinct. -/
private theorem fin_ne_of_val {n : ℕ} {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b :=
  fun he => h (congrArg Fin.val he)

/-- `setPCList` writes the specified bits of `t` into `pcBit` registers while preserving all
non-`pcBit` registers and memory. -/
private theorem exec_setPCList {r W : ℕ} (P : Program Basis.standard r) (t : ℕ)
    (js : List (Fin (pcBits P))) (x : Data (simRegs P)) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W (setPCList P t js) x y (js.length + 1) ∧
      y.mem = x.mem ∧
      (∀ q : Fin (simRegs P), q.1 < r + 6 → y.regs q = x.regs q) ∧
      (∀ k : Fin (pcBits P), y.regs (SimReg.pcBit k) =
        if k ∈ js then (if t.testBit k.1 then 1 else 0) else x.regs (SimReg.pcBit k)) := by
  induction js generalizing x with
  | nil =>
    refine ⟨x.set SimReg.tmp (x.regs SimReg.tmp), ExecWithin.copy, rfl, ?_, ?_⟩
    · intro q _
      by_cases hq : q = SimReg.tmp
      · subst hq
        rw [Data.set_regs, Function.update_self]
      · rw [Data.set_regs, Function.update_of_ne hq]
    · intro k
      have hne : SimReg.pcBit (P := P) k ≠ SimReg.tmp := by
        intro h
        have hv := congrArg Fin.val h
        simp only [SimReg.pcBit, SimReg.tmp] at hv
        omega
      simp only [List.not_mem_nil, ↓reduceIte, Data.set_regs, Function.update_of_ne hne]
  | cons j js ih =>
    let bit := if t.testBit j.1 then 1 else 0
    have h1 : ExecWithin (B := .standard) W (.op (.const (SimReg.pcBit (P := P) j) bit)) x
        (x.set (SimReg.pcBit j) bit) 1 := ExecWithin.const (fits_bit hW (t.testBit j.1))
    obtain ⟨y, hy, hmem, hlow, hbits⟩ := ih (x.set (SimReg.pcBit j) bit)
    refine ⟨y, ?_, hmem, ?_, ?_⟩
    · exact (h1.seq hy).mono (by simp only [List.length_cons]; omega)
    · intro q hq
      rw [hlow q hq]
      have hne : q ≠ SimReg.pcBit (P := P) j := by
        intro h
        have hv := congrArg Fin.val h
        simp only [SimReg.pcBit] at hv
        omega
      rw [Data.set_regs, Function.update_of_ne hne]
    · intro k
      rw [hbits k]
      by_cases hk : k ∈ js
      · simp only [hk, List.mem_cons, or_true, ↓reduceIte]
      · simp only [hk, List.mem_cons, or_false, ↓reduceIte]
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte, Data.set_regs, Function.update_self, bit]
        · have hne : SimReg.pcBit (P := P) k ≠ SimReg.pcBit (P := P) j := by
            intro h
            apply hkj
            ext
            have hv := congrArg Fin.val h
            simp only [SimReg.pcBit] at hv
            omega
          simp only [hkj, ↓reduceIte, Data.set_regs, Function.update_of_ne hne]

/-- Executing `setPC P t` sets all `pcBit` registers to `t`'s bits in `pcBits P + 1` instructions,
leaving all non-`pcBit` registers and memory unchanged. -/
private theorem exec_setPC {r W : ℕ} (P : Program Basis.standard r) (t : ℕ)
    (x : Data (simRegs P)) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W (setPC P t) x y (pcBits P + 1) ∧
      y.mem = x.mem ∧
      (∀ q : Fin (simRegs P), q.1 < r + 6 → y.regs q = x.regs q) ∧
      (∀ k : Fin (pcBits P), y.regs (SimReg.pcBit k) = if t.testBit k.1 then 1 else 0) := by
  obtain ⟨y, hy, hmem, hlow, hbits⟩ := exec_setPCList P t (List.finRange (pcBits P)) x hW
  refine ⟨y, ?_, hmem, hlow, fun k => ?_⟩
  · simpa only [setPC, List.length_finRange] using hy
  · simpa only [List.mem_finRange, ↓reduceIte] using hbits k

/-- Updating only the `pcBit` registers via `setPC P t` updates `SimMatches` from `s` to
`⟨t, s.data⟩`. -/
private theorem simMatches_after_setPC {r : ℕ} {P : Program Basis.standard r} {w_P b t : ℕ}
    {d : Data r} {x y : Data (simRegs P)}
    (hregs : ∀ i : Fin r, x.regs (SimReg.bank i) = d.regs i)
    (hbase : x.regs SimReg.base = b) (hwidth : x.regs SimReg.width = w_P)
    (hzero : x.regs SimReg.zero = 0) (hrun : x.regs SimReg.running = 1)
    (hmem_win : ∀ a < 2 ^ w_P, x.mem (b + a) = d.mem a)
    (hymem : y.mem = x.mem)
    (hylow : ∀ q : Fin (simRegs P), q.1 < r + 6 → y.regs q = x.regs q)
    (hybits : ∀ k : Fin (pcBits P), y.regs (SimReg.pcBit k) = if t.testBit k.1 then 1 else 0) :
    SimMatches P w_P b ⟨t, d⟩ y where
  regs_eq i := (hylow (SimReg.bank i) (by simp only [SimReg.bank]; omega)).trans (hregs i)
  pc_eq := hybits
  base_eq := (hylow SimReg.base (by simp only [SimReg.base]; omega)).trans hbase
  width_eq := (hylow SimReg.width (by simp only [SimReg.width]; omega)).trans hwidth
  zero_eq := (hylow SimReg.zero (by simp only [SimReg.zero]; omega)).trans hzero
  running_eq := (hylow SimReg.running (by simp only [SimReg.running]; omega)).trans hrun
  mem_eq a ha := by rw [hymem]; exact hmem_win a ha

/-! ## Verification of single instructions -/

/-- Helper: setting `SimReg.bank d` to `v` updates bank `d` and preserves all control registers. -/
private theorem exec_bank_set_then_setPC {r W w_P b idx v : ℕ} {P : Program Basis.standard r}
    {s : State r} {x : Data (simRegs P)} {d : Fin r} {c : Code Basis.standard (simRegs P)}
    (hc : ExecWithin W c x (x.set (SimReg.bank d) v) 1)
    (hmatch : SimMatches P w_P b s x) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W (.seq c (setPC P (idx + 1))) x y (pcBits P + 2) ∧
      SimMatches P w_P b ⟨idx + 1, s.data.set d v⟩ y ∧
      ∀ a, a < b ∨ b + 2 ^ w_P ≤ a → y.mem a = x.mem a := by
  let x₁ := x.set (SimReg.bank d) v
  obtain ⟨y, hy, hymem, hylow, hybits⟩ := exec_setPC P (idx + 1) x₁ hW
  have hregs : ∀ i : Fin r, x₁.regs (SimReg.bank i) = (s.data.set d v).regs i := by
    intro i
    by_cases hi : i = d
    · subst hi
      simp only [x₁, Data.set_regs, Function.update_self]
    · have hne : SimReg.bank (P := P) i ≠ SimReg.bank d := fun h => hi (SimReg.bank_injective h)
      simp only [x₁, Data.set_regs, Function.update_of_ne hne, Function.update_of_ne hi,
        hmatch.regs_eq i]
  have hne_ctrl : ∀ q : Fin (simRegs P), r ≤ q.1 → q ≠ SimReg.bank (P := P) d := by
    intro q hq h
    have hv := congrArg Fin.val h
    simp only [SimReg.bank] at hv
    omega
  have hbase : x₁.regs SimReg.base = b := by
    rw [Data.set_regs, Function.update_of_ne (hne_ctrl SimReg.base
      (by simp only [SimReg.base]; omega))]
    exact hmatch.base_eq
  have hwidth : x₁.regs SimReg.width = w_P := by
    rw [Data.set_regs, Function.update_of_ne (hne_ctrl SimReg.width
      (by simp only [SimReg.width]; omega))]
    exact hmatch.width_eq
  have hzero : x₁.regs SimReg.zero = 0 := by
    rw [Data.set_regs, Function.update_of_ne (hne_ctrl SimReg.zero
      (by simp only [SimReg.zero]; omega))]
    exact hmatch.zero_eq
  have hrun : x₁.regs SimReg.running = 1 := by
    rw [Data.set_regs, Function.update_of_ne (hne_ctrl SimReg.running
      (by simp only [SimReg.running]; omega))]
    exact hmatch.running_eq
  refine ⟨y, (hc.seq hy).mono (by omega),
    simMatches_after_setPC hregs hbase hwidth hzero hrun hmatch.mem_eq hymem hylow hybits,
    fun _ _ => hymem ▸ rfl⟩

/-- Setting `SimReg.tmp` preserves `SimMatches`. -/
private theorem SimMatches.set_tmp {r w_P b : ℕ} {P : Program Basis.standard r} {s : State r}
    {x : Data (simRegs P)} (h : SimMatches P w_P b s x) (v : ℕ) :
    SimMatches P w_P b s (x.set SimReg.tmp v) := by
  have hne : ∀ q : Fin (simRegs P), q.1 ≠ r + 5 → (x.set SimReg.tmp v).regs q = x.regs q :=
    fun q hq => Data.set_regs _ _ _ ▸ Function.update_of_ne
      (fin_ne_of_val (by simp only [SimReg.tmp]; omega)) _ _
  refine ⟨fun i => (hne _ (by simp only [SimReg.bank]; omega)).trans (h.regs_eq i),
    fun j => (hne _ (by simp only [SimReg.pcBit]; omega)).trans (h.pc_eq j),
    (hne _ (by simp only [SimReg.base]; omega)).trans h.base_eq,
    (hne _ (by simp only [SimReg.width]; omega)).trans h.width_eq,
    (hne _ (by simp only [SimReg.zero]; omega)).trans h.zero_eq,
    (hne _ (by simp only [SimReg.running]; omega)).trans h.running_eq, h.mem_eq⟩

/-- Compute `b + s.data.regs a` into `SimReg.tmp`. -/
private theorem exec_addr_to_tmp {r W w_P b : ℕ} {P : Program Basis.standard r} {s : State r}
    {x : Data (simRegs P)} {a : Fin r} (hs_bnd : s.data.Bounded w_P)
    (hmatch : SimMatches P w_P b s x) (hwin : b + 2 ^ w_P ≤ 2 ^ W) :
    ExecWithin W (.op (.bin .add SimReg.tmp SimReg.base (SimReg.bank a))) x
      (x.set SimReg.tmp (b + s.data.regs a)) 1 := by
  have ha_lt : s.data.regs a < 2 ^ w_P := hs_bnd.left a
  have hfit : Fits W (b + s.data.regs a) := by rw [fits_iff]; omega
  have h := ExecWithin.bin (w := W) (f := .add) (d := SimReg.tmp) (i := SimReg.base)
    (j := SimReg.bank a) (x := x)
    (by simpa only [BinOp.eval, hmatch.base_eq, hmatch.regs_eq a] using hfit)
  simpa only [BinOp.eval, hmatch.base_eq, hmatch.regs_eq a] using h

/-- Execution of `compileOp` for `.load d a`. -/
private theorem exec_compileOp_load {r W w_P b idx : ℕ} {P : Program Basis.standard r}
    {s : State r} {x : Data (simRegs P)} {d a : Fin r}
    (hs_bnd : s.data.Bounded w_P) (hmatch : SimMatches P w_P b s x)
    (hwin : b + 2 ^ w_P ≤ 2 ^ W) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W (compileOp P idx (.load d a)) x y (pcBits P + 3) ∧
      SimMatches P w_P b ⟨idx + 1, s.data.set d (s.data.mem (s.data.regs a))⟩ y ∧
      ∀ k, k < b ∨ b + 2 ^ w_P ≤ k → y.mem k = x.mem k := by
  have hadd := exec_addr_to_tmp (a := a) hs_bnd hmatch hwin
  let x₁ := x.set SimReg.tmp (b + s.data.regs a)
  have hload : ExecWithin (B := .standard) W (.op (.load (SimReg.bank d) SimReg.tmp)) x₁
      (x₁.set (SimReg.bank d) (s.data.mem (s.data.regs a))) 1 := by
    have h := ExecWithin.load (w := W) (B := .standard) (d := SimReg.bank d) (a := SimReg.tmp)
      (x := x₁)
    have htmp : x₁.regs SimReg.tmp = b + s.data.regs a := by
      rw [Data.set_regs, Function.update_self]
    have hmem : x₁.mem (b + s.data.regs a) = s.data.mem (s.data.regs a) :=
      hmatch.mem_eq _ (hs_bnd.left a)
    simpa only [htmp, hmem] using h
  obtain ⟨y, hy, hmy, hframe⟩ := exec_bank_set_then_setPC (idx := idx) hload (hmatch.set_tmp _) hW
  exact ⟨y, (hadd.seq hy).mono (by omega), hmy, hframe⟩

/-- Execution of `compileOp` for `.store a src`. -/
private theorem exec_compileOp_store {r W w_P b idx : ℕ} {P : Program Basis.standard r}
    {s : State r} {x : Data (simRegs P)} {a src : Fin r}
    (hs_bnd : s.data.Bounded w_P) (hmatch : SimMatches P w_P b s x)
    (hwin : b + 2 ^ w_P ≤ 2 ^ W) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W (compileOp P idx (.store a src)) x y (pcBits P + 3) ∧
      SimMatches P w_P b ⟨idx + 1, s.data.write (s.data.regs a) (s.data.regs src)⟩ y ∧
      ∀ k, k < b ∨ b + 2 ^ w_P ≤ k → y.mem k = x.mem k := by
  have ha_lt : s.data.regs a < 2 ^ w_P := hs_bnd.left a
  have hadd := exec_addr_to_tmp (a := a) hs_bnd hmatch hwin
  let x₁ := x.set SimReg.tmp (b + s.data.regs a)
  have hmatch₁ : SimMatches P w_P b s x₁ := hmatch.set_tmp _
  have hstore : ExecWithin (B := .standard) W (.op (.store SimReg.tmp (SimReg.bank src))) x₁
      (x₁.write (b + s.data.regs a) (s.data.regs src)) 1 := by
    have h := ExecWithin.store (w := W) (B := .standard) (a := SimReg.tmp) (s := SimReg.bank src)
      (x := x₁)
    have htmp : x₁.regs SimReg.tmp = b + s.data.regs a := by
      rw [Data.set_regs, Function.update_self]
    simpa only [htmp, hmatch₁.regs_eq src] using h
  let x₂ := x₁.write (b + s.data.regs a) (s.data.regs src)
  obtain ⟨y, hy, hymem, hylow, hybits⟩ := exec_setPC P (idx + 1) x₂ hW
  have hmem_win : ∀ k < 2 ^ w_P, x₂.mem (b + k) =
      (s.data.write (s.data.regs a) (s.data.regs src)).mem k := by
    intro k hk
    by_cases hka : k = s.data.regs a
    · subst hka
      simp only [x₂, Data.write_mem, Function.update_self]
    · have hne : b + k ≠ b + s.data.regs a := by omega
      simp only [x₂, x₁, Data.write_mem, Data.set_mem, Function.update_of_ne hne,
        Function.update_of_ne hka, hmatch.mem_eq k hk]
  have hmy : SimMatches P w_P b ⟨idx + 1, s.data.write (s.data.regs a) (s.data.regs src)⟩ y :=
    simMatches_after_setPC (x := x₂) (d := s.data.write (s.data.regs a) (s.data.regs src))
      hmatch₁.regs_eq hmatch₁.base_eq hmatch₁.width_eq hmatch₁.zero_eq hmatch₁.running_eq
      hmem_win hymem hylow hybits
  refine ⟨y, (hadd.seq (hstore.seq hy)).mono (by omega), hmy, fun k hk => ?_⟩
  rw [hymem]
  have hne : k ≠ b + s.data.regs a := by omega
  simp only [x₂, x₁, Data.write_mem, Data.set_mem, Function.update_of_ne hne]

/-- Execution of `compileOp` for any non-faulting data instruction of `P`. -/
private theorem exec_compileOp {r W w_P b idx : ℕ} {P : Program Basis.standard r}
    {o : Op Basis.standard r} {s : State r} {d' : Data r} {x : Data (simRegs P)}
    (ho : o.eval w_P s.data = some d') (hs_bnd : s.data.Bounded w_P)
    (hmatch : SimMatches P w_P b s x) (hwin : b + 2 ^ w_P ≤ 2 ^ W)
    (hw : w_P ≤ W) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W (compileOp P idx o) x y (pcBits P + 3) ∧
      SimMatches P w_P b ⟨idx + 1, d'⟩ y ∧
      ∀ k, k < b ∨ b + 2 ^ w_P ≤ k → y.mem k = x.mem k := by
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    obtain ⟨y, hy, hmy, hfr⟩ := exec_bank_set_then_setPC (ExecWithin.const (hv.mono hw)) hmatch hW
    exact ⟨y, hy.mono (by omega), hmy, hfr⟩
  | copy d src =>
    simp only [Op.eval_copy, Option.some.injEq] at ho
    subst d'
    have hcopy : ExecWithin (B := .standard) W (.op (.copy (SimReg.bank d) (SimReg.bank src))) x
        (x.set (SimReg.bank d) (s.data.regs src)) 1 := by
      simpa only [hmatch.regs_eq src] using
        ExecWithin.copy (w := W) (B := .standard) (d := SimReg.bank d) (s := SimReg.bank src)
          (x := x)
    obtain ⟨y, hy, hmy, hfr⟩ := exec_bank_set_then_setPC hcopy hmatch hW
    exact ⟨y, hy.mono (by omega), hmy, hfr⟩
  | alu f d args =>
    cases f with
    | bin g =>
      obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.mp ho
      have hargs : x.regs ∘ (SimReg.bank ∘ args) = s.data.regs ∘ args :=
        funext fun i => hmatch.regs_eq (args i)
      have hf' : Basis.standard.interp W (.bin g) (x.regs ∘ (SimReg.bank ∘ args)) = some v := by
        rw [hargs]
        exact Basis.standard.interp_mono_of_not_readsWidth (.bin g)
          StandardOp.noConfusion hw hf hv
      obtain ⟨y, hy, hmy, hfr⟩ := exec_bank_set_then_setPC (ExecWithin.alu hf' (hv.mono hw))
        hmatch hW
      exact ⟨y, hy.mono (by omega), hmy, hfr⟩
    | width =>
      obtain ⟨v, hf, _, rfl⟩ := Op.eval_alu_eq_some.mp ho
      simp only [StandardOp.eval, Option.some.injEq] at hf
      subst hf
      have hcopy : ExecWithin (B := .standard) W (.op (.copy (SimReg.bank d) SimReg.width)) x
          (x.set (SimReg.bank d) w_P) 1 := by
        simpa only [hmatch.width_eq] using
          ExecWithin.copy (w := W) (B := .standard) (d := SimReg.bank d) (s := SimReg.width)
            (x := x)
      obtain ⟨y, hy, hmy, hfr⟩ := exec_bank_set_then_setPC hcopy hmatch hW
      exact ⟨y, hy.mono (by omega), hmy, hfr⟩
  | load d a =>
    simp only [Op.eval_load, Option.some.injEq] at ho
    subst d'
    exact exec_compileOp_load hs_bnd hmatch hwin hW
  | store a src =>
    simp only [Op.eval_store, Option.some.injEq] at ho
    subst d'
    exact exec_compileOp_store hs_bnd hmatch hwin hW

/-- Execution of `compileInstr` on a continuing step `Next w_P P s s'`. -/
private theorem exec_compileInstr_next {r W w_P b : ℕ} {P : Program Basis.standard r}
    {s s' : State r} {x : Data (simRegs P)}
    (hstep : Next w_P P s s') (hs_bnd : s.data.Bounded w_P)
    (hmatch : SimMatches P w_P b s x) (hwin : b + 2 ^ w_P ≤ 2 ^ W)
    (hw : w_P ≤ W) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W (compileInstr P s.pc (P[s.pc]?)) x y (pcBits P + 3) ∧
      SimMatches P w_P b s' y ∧
      ∀ k, k < b ∨ b + 2 ^ w_P ≤ k → y.mem k = x.mem k := by
  unfold Next step at hstep
  cases hp : P[s.pc]? with
  | none => simp only [hp] at hstep; cases hstep
  | some ins =>
    rw [hp] at hstep
    cases ins with
    | op o =>
      cases ho : o.eval w_P s.data with
      | none => simp only [ho] at hstep; cases hstep
      | some d' =>
        simp only [ho, Outcome.next.injEq] at hstep
        subst s'
        exact exec_compileOp ho hs_bnd hmatch hwin hw hW
    | jump t =>
      simp only [Outcome.next.injEq] at hstep
      subst s'
      obtain ⟨y, hy, hymem, hylow, hybits⟩ := exec_setPC P t x hW
      exact ⟨y, hy.mono (by omega),
        simMatches_after_setPC hmatch.regs_eq hmatch.base_eq hmatch.width_eq
          hmatch.zero_eq hmatch.running_eq hmatch.mem_eq hymem hylow hybits,
        fun _ _ => hymem ▸ rfl⟩
    | branch c t =>
      simp only [Outcome.next.injEq] at hstep
      subst s'
      have hcond : (c.rename SimReg.bank).Holds x ↔ c.Holds s.data := by
        cases c <;> simp only [Cond.rename, Cond.Holds, hmatch.regs_eq]
      by_cases hc : c.Holds s.data
      · obtain ⟨y, hy, hymem, hylow, hybits⟩ := exec_setPC P t x hW
        have hmy := simMatches_after_setPC hmatch.regs_eq hmatch.base_eq hmatch.width_eq
          hmatch.zero_eq hmatch.running_eq hmatch.mem_eq hymem hylow hybits
        refine ⟨y, (ExecWithin.branch_pos (hcond.mpr hc) hy).mono (by omega), ?_,
          fun _ _ => hymem ▸ rfl⟩
        simpa only [hc, ↓reduceIte] using hmy
      · obtain ⟨y, hy, hymem, hylow, hybits⟩ := exec_setPC P (s.pc + 1) x hW
        have hmy := simMatches_after_setPC hmatch.regs_eq hmatch.base_eq hmatch.width_eq
          hmatch.zero_eq hmatch.running_eq hmatch.mem_eq hymem hylow hybits
        refine ⟨y, (ExecWithin.branch_neg (fun h => hc (hcond.mp h)) hy).mono (by omega), ?_,
          fun _ _ => hymem ▸ rfl⟩
        simpa only [hc, ↓reduceIte] using hmy
    | halt i => cases hstep
    | rand _ _ => cases hstep

/-- Helper for the halting step: copy `bank i` to `result` and `zero` to `running`. -/
private theorem exec_halt_pair {r W w_P b : ℕ} {P : Program Basis.standard r}
    {s : State r} {x : Data (simRegs P)} (i : Fin r) (hmatch : SimMatches P w_P b s x) :
    ∃ y, ExecWithin (B := .standard) W (.seq (.op (.copy SimReg.result (SimReg.bank i)))
        (.op (.copy SimReg.running SimReg.zero))) x y (pcBits P + 3) ∧
      SimHalted P w_P b s (s.data.regs i) x.mem y := by
  let x₁ := x.set SimReg.result (s.data.regs i)
  let y := x₁.set SimReg.running 0
  have h1 : ExecWithin (B := .standard) W (.op (.copy SimReg.result (SimReg.bank i))) x x₁ 1 := by
    simpa only [hmatch.regs_eq i] using
      ExecWithin.copy (w := W) (B := .standard) (d := SimReg.result) (s := SimReg.bank i) (x := x)
  have hzero₁ : x₁.regs SimReg.zero = 0 := by
    rw [Data.set_regs, Function.update_of_ne
      (fin_ne_of_val (by simp only [SimReg.zero, SimReg.result]; omega))]
    exact hmatch.zero_eq
  have h2 : ExecWithin (B := .standard) W (.op (.copy SimReg.running SimReg.zero)) x₁ y 1 := by
    simpa only [hzero₁] using
      ExecWithin.copy (w := W) (B := .standard) (d := SimReg.running) (s := SimReg.zero) (x := x₁)
  have hkeep : ∀ q : Fin (simRegs P), q.1 ≠ r + 2 → q.1 ≠ r + 3 → y.regs q = x.regs q := by
    intro q hq1 hq2
    rw [Data.set_regs, Function.update_of_ne (fin_ne_of_val (by simp only [SimReg.running]; omega)),
      Data.set_regs, Function.update_of_ne (fin_ne_of_val (by simp only [SimReg.result]; omega))]
  refine ⟨y, (h1.seq h2).mono (by omega),
    { result_eq := by
        rw [Data.set_regs, Function.update_of_ne
          (fin_ne_of_val (by simp only [SimReg.result, SimReg.running]; omega)),
          Data.set_regs, Function.update_self]
      regs_eq := fun j => (hkeep _ (by simp only [SimReg.bank]; omega)
        (by simp only [SimReg.bank]; omega)).trans (hmatch.regs_eq j)
      base_eq := (hkeep _ (by simp only [SimReg.base]; omega)
        (by simp only [SimReg.base]; omega)).trans hmatch.base_eq
      width_eq := (hkeep _ (by simp only [SimReg.width]; omega)
        (by simp only [SimReg.width]; omega)).trans hmatch.width_eq
      running_eq := by rw [Data.set_regs, Function.update_self]
      zero_eq := (hkeep _ (by simp only [SimReg.zero]; omega)
        (by simp only [SimReg.zero]; omega)).trans hmatch.zero_eq
      mem_window := hmatch.mem_eq
      mem_frame := fun _ _ => rfl }⟩

/-- Execution of `compileInstr` on a halting step `step w_P P s = .halt v`. -/
private theorem exec_compileInstr_halt {r W w_P b v : ℕ} {P : Program Basis.standard r}
    {s : State r} {x : Data (simRegs P)}
    (hhalt : step w_P P s = .halt v) (hmatch : SimMatches P w_P b s x) :
    ∃ y, ExecWithin W (compileInstr P s.pc (P[s.pc]?)) x y (pcBits P + 3) ∧
      SimHalted P w_P b s v x.mem y := by
  unfold step at hhalt
  cases hp : P[s.pc]? with
  | none => simp only [hp] at hhalt; cases hhalt
  | some ins =>
    rw [hp] at hhalt
    cases ins with
    | op o => cases ho : o.eval w_P s.data <;> simp only [ho] at hhalt <;> cases hhalt
    | jump _ => cases hhalt
    | branch _ _ => cases hhalt
    | rand _ _ => cases hhalt
    | halt i =>
      simp only [Outcome.halt.injEq] at hhalt
      subst v
      exact exec_halt_pair i hmatch

/-! ## Binary-tree dispatch verification -/

/-- When `2 ^ (d + 1) ∣ idx` and `rem < 2 ^ (d + 1)`, bit `d` of `idx + rem` is `false` iff
`rem < 2 ^ d`. -/
private theorem testBit_add_of_dvd {d idx rem : ℕ} (hdvd : 2 ^ (d + 1) ∣ idx)
    (hrem : rem < 2 ^ (d + 1)) :
    (idx + rem).testBit d = decide (2 ^ d ≤ rem) := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hmul : 2 ^ (d + 1) * q = 2 ^ d * (2 * q) := by
    rw [Nat.pow_succ]
    ring
  rw [hmul, Nat.mul_add_div (Nat.two_pow_pos d)]
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
  by_cases h : 2 ^ d ≤ rem
  · have hdiv : rem / 2 ^ d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp only [h, decide_true, hdiv]
    rw [decide_eq_true_eq]
    omega
  · have hdiv : rem / 2 ^ d = 0 := Nat.div_eq_of_lt (by omega)
    simp only [h, decide_false, hdiv, add_zero]
    rw [decide_eq_false_iff_not]
    omega

/-- General dispatch-tree execution: if `s.pc = idx + rem` with `2 ^ d ∣ idx` and `rem < 2 ^ d`,
then `dispatchTree P d hd idx` executes the leaf `compileInstr P s.pc (P[s.pc]?)` with at most
`2 * d` extra branch instructions. -/
private theorem exec_dispatchTree {r W w_P b d idx rem T : ℕ} {P : Program Basis.standard r}
    {s : State r} {x y : Data (simRegs P)} (hd : d ≤ pcBits P)
    (hpc : s.pc = idx + rem) (hdvd : 2 ^ d ∣ idx) (hrem : rem < 2 ^ d)
    (hmatch : SimMatches P w_P b s x)
    (hleaf : ExecWithin W (compileInstr P s.pc (P[s.pc]?)) x y T) :
    ExecWithin W (dispatchTree P d hd idx) x y (2 * d + T) := by
  induction d generalizing idx rem with
  | zero =>
    have hr0 : rem = 0 := by omega
    subst hr0
    have hidx : idx = s.pc := by omega
    subst hidx
    simpa only [dispatchTree, mul_zero, zero_add] using hleaf
  | succ d ih =>
    have hbit : s.pc.testBit d = decide (2 ^ d ≤ rem) := by
      rw [hpc]
      exact testBit_add_of_dvd hdvd hrem
    have hreg : x.regs (SimReg.pcBit ⟨d, by omega⟩) = if decide (2 ^ d ≤ rem) then 1 else 0 := by
      rw [hmatch.pc_eq ⟨d, by omega⟩, hbit]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    have hdvd_d : 2 ^ d ∣ idx := dvd_trans ⟨2, by rw [Nat.pow_succ]⟩ hdvd
    by_cases hlt : 2 ^ d ≤ rem
    · have hneq : ¬(Cond.eq (SimReg.pcBit (P := P) ⟨d, by omega⟩) SimReg.zero).Holds x := by
        simp only [Cond.holds_eq, hreg, hlt, decide_true, ↓reduceIte, hmatch.zero_eq]
        omega
      have hdvd' : 2 ^ d ∣ idx + 2 ^ d := dvd_add hdvd_d dvd_rfl
      have hsub := ih (by omega) (idx := idx + 2 ^ d) (rem := rem - 2 ^ d)
        (by omega) hdvd' (by omega)
      exact (ExecWithin.branch_neg hneq hsub).mono (by omega)
    · have heq : (Cond.eq (SimReg.pcBit (P := P) ⟨d, by omega⟩) SimReg.zero).Holds x := by
        simp only [Cond.holds_eq, hreg, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
          hmatch.zero_eq]
      have hsub := ih (by omega) (idx := idx) (rem := rem) hpc hdvd_d (by omega)
      exact (ExecWithin.branch_pos heq hsub).mono (by omega)

/-- Any valid instruction index `k < P.length` fits in `pcBits P` bits. -/
private theorem lt_two_pow_pcBits {r : ℕ} {P : Program Basis.standard r} {k : ℕ}
    (hk : k < P.length) : k < 2 ^ pcBits P :=
  hk.trans (Nat.lt_pow_succ_log_self (by decide) P.length)

/-- If `step w_P P s ≠ .fault`, then `s.pc < P.length`. -/
private theorem pc_lt_of_step_ne_fault {r w_P : ℕ} {P : Program Basis.standard r} {s : State r}
    (h : step w_P P s ≠ .fault) : s.pc < P.length := by
  by_contra hge
  have hnone : P[s.pc]? = none := List.getElem?_eq_none (by omega)
  exact h (by simp only [step, hnone])

/-- One iteration of `dispatch P` simulates one continuing step `Next w_P P s s'`. -/
theorem exec_dispatch_next {r W w_P b : ℕ} {P : Program Basis.standard r}
    {s s' : State r} {x : Data (simRegs P)}
    (hstep : Next w_P P s s') (hs_bnd : s.data.Bounded w_P)
    (hmatch : SimMatches P w_P b s x) (hwin : b + 2 ^ w_P ≤ 2 ^ W)
    (hw : w_P ≤ W) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W (dispatch P) x y (dispatchCost P) ∧
      SimMatches P w_P b s' y ∧
      ∀ k, k < b ∨ b + 2 ^ w_P ≤ k → y.mem k = x.mem k := by
  have hpc : s.pc < P.length := pc_lt_of_step_ne_fault (by rw [hstep]; intro h; cases h)
  obtain ⟨y, hy, hmy, hframe⟩ := exec_compileInstr_next hstep hs_bnd hmatch hwin hw hW
  have hdisp := exec_dispatchTree (P := P) (d := pcBits P) le_rfl (idx := 0) (rem := s.pc)
    (by omega) (dvd_zero _) (lt_two_pow_pcBits hpc) hmatch hy
  exact ⟨y, hdisp.mono (by unfold dispatchCost; omega), hmy, hframe⟩

/-- One iteration of `dispatch P` simulates a halting step `step w_P P s = .halt v`. -/
theorem exec_dispatch_halt {r W w_P b v : ℕ} {P : Program Basis.standard r}
    {s : State r} {x : Data (simRegs P)}
    (hhalt : step w_P P s = .halt v) (hmatch : SimMatches P w_P b s x) :
    ∃ y, ExecWithin W (dispatch P) x y (dispatchCost P) ∧
      SimHalted P w_P b s v x.mem y := by
  have hpc : s.pc < P.length := pc_lt_of_step_ne_fault (by rw [hhalt]; intro h; cases h)
  obtain ⟨y, hy, hhy⟩ := exec_compileInstr_halt hhalt hmatch
  have hdisp := exec_dispatchTree (P := P) (d := pcBits P) le_rfl (idx := 0) (rem := s.pc)
    (by omega) (dvd_zero _) (lt_two_pow_pcBits hpc) hmatch hy
  exact ⟨y, hdisp.mono (by unfold dispatchCost; omega), hhy⟩

/-! ## Multi-step and full simulation theorems -/

/-- `simulateLoop P` simulates an `m`-step run followed by a halting step in at most
`(m + 1) * simStepCost P + 2` instructions. -/
theorem exec_simulateLoop {r W w_P b m v : ℕ} {P : Program Basis.standard r}
    {s t : State r} {x : Data (simRegs P)}
    (hruns : Runs w_P P s t m) (hhalt : step w_P P t = .halt v)
    (hs_bnd : s.data.Bounded w_P) (hmatch : SimMatches P w_P b s x)
    (hwin : b + 2 ^ w_P ≤ 2 ^ W) (hw : w_P ≤ W) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W (simulateLoop P) x y ((m + 1) * simStepCost P + 2) ∧
      SimHalted P w_P b t v x.mem y := by
  induction hruns using Relation.RelatesInSteps.head_induction_on generalizing x with
  | hrefl =>
    obtain ⟨y, hy, hhy⟩ := exec_dispatch_halt hhalt hmatch
    have hcond : (Cond.lt SimReg.zero SimReg.running).Holds x := by
      simp only [Cond.holds_lt, hmatch.zero_eq, hmatch.running_eq]
      omega
    have hstop : ¬(Cond.lt SimReg.zero SimReg.running).Holds y := by
      simp only [Cond.holds_lt, hhy.zero_eq, hhy.running_eq]
      omega
    refine ⟨y, (ExecWithin.loop_once hcond hy hstop).mono ?_, hhy⟩
    unfold simStepCost
    omega
  | @hhead s u k hstep hrest ih =>
    obtain ⟨z, hz, hmz, hframe₁⟩ := exec_dispatch_next hstep hs_bnd hmatch hwin hw hW
    obtain ⟨y, hy, hhy⟩ := ih (hstep.bounded hs_bnd) hmz
    have hcond : (Cond.lt SimReg.zero SimReg.running).Holds x := by
      simp only [Cond.holds_lt, hmatch.zero_eq, hmatch.running_eq]
      omega
    have hhy' : SimHalted P w_P b t v x.mem y :=
      { hhy with mem_frame := fun a ha => (hhy.mem_frame a ha).trans (hframe₁ a ha) }
    refine ⟨y, (ExecWithin.loop_iter hcond hz hy).mono ?_, hhy'⟩
    unfold simStepCost
    ring_nf
    omega

/-- Full simulation theorem for `simulate P` starting from `pc = 0` and initial data `d₀`. -/
theorem exec_simulate {r W w_P b m v : ℕ} {P : Program Basis.standard r}
    {d₀ : Data r} {t : State r} {x : Data (simRegs P)}
    (hruns : Runs w_P P ⟨0, d₀⟩ t m) (hhalt : step w_P P t = .halt v)
    (hd₀_bnd : d₀.Bounded w_P) (hinit : SimInit P w_P b d₀ x)
    (hwin : b + 2 ^ w_P ≤ 2 ^ W) (hw : w_P ≤ W) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W (simulate P) x y ((m + 1) * simStepCost P + simInitCost P) ∧
      SimHalted P w_P b t v x.mem y := by
  have h1 : ExecWithin (B := .standard) W (.op (.const (SimReg.zero (P := P)) 0)) x
      (x.set SimReg.zero 0) 1 := ExecWithin.const (fits_zero W)
  let x₁ := x.set SimReg.zero 0
  have h2 : ExecWithin (B := .standard) W (.op (.const (SimReg.running (P := P)) 1)) x₁
      (x₁.set SimReg.running 1) 1 := ExecWithin.const (fits_one_of_pos hW)
  let x₂ := x₁.set SimReg.running 1
  obtain ⟨x₃, h3, hm3, hlow3, hbits3⟩ := exec_setPC P 0 x₂ hW
  have hne_zr : ∀ q : Fin (simRegs P), q ≠ SimReg.running → q ≠ SimReg.zero →
      x₂.regs q = x.regs q := by
    intro q hq1 hq2
    rw [Data.set_regs, Function.update_of_ne hq1, Data.set_regs, Function.update_of_ne hq2]
  have hbank_ne_run : ∀ i : Fin r, SimReg.bank (P := P) i ≠ SimReg.running := fun i =>
    fin_ne_of_val (by simp only [SimReg.bank, SimReg.running]; omega)
  have hbank_ne_zero : ∀ i : Fin r, SimReg.bank (P := P) i ≠ SimReg.zero := fun i =>
    fin_ne_of_val (by simp only [SimReg.bank, SimReg.zero]; omega)
  have hmatch₃ : SimMatches P w_P b ⟨0, d₀⟩ x₃ :=
    simMatches_after_setPC
      (fun i => (hne_zr _ (hbank_ne_run i) (hbank_ne_zero i)).trans (hinit.regs_eq i))
      ((hne_zr _ (fin_ne_of_val (by simp only [SimReg.base, SimReg.running]; omega))
        (fin_ne_of_val (by simp only [SimReg.base, SimReg.zero]; omega))).trans hinit.base_eq)
      ((hne_zr _ (fin_ne_of_val (by simp only [SimReg.width, SimReg.running]; omega))
        (fin_ne_of_val (by simp only [SimReg.width, SimReg.zero]; omega))).trans hinit.width_eq)
      (by rw [Data.set_regs, Function.update_of_ne
        (fin_ne_of_val (by simp only [SimReg.zero, SimReg.running]; omega)),
        Data.set_regs, Function.update_self])
      (by rw [Data.set_regs, Function.update_self])
      hinit.mem_eq hm3 hlow3 hbits3
  obtain ⟨y, hy, hhy⟩ := exec_simulateLoop hruns hhalt hd₀_bnd hmatch₃ hwin hw hW
  have hhy' : SimHalted P w_P b t v x.mem y :=
    { hhy with mem_frame := fun a ha => (hhy.mem_frame a ha).trans (hm3 ▸ rfl) }
  refine ⟨y, (h1.seq (h2.seq (h3.seq hy))).mono ?_, hhy'⟩
  unfold simInitCost
  omega

/-- If two memories agree on `[0, 2 ^ w_P)` shifted by `b`, and `v + out.length < 2 ^ w_P`, then
`outputList` at `b + v` in the shifted memory equals `outputList` at `v` in the original memory. -/
theorem outputList_shift_of_window {w_P b v : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hwin : ∀ a < 2 ^ w_P, mem₂ (b + a) = mem₁ a)
    (hfit : Fits w_P (v + (outputList mem₁ v).length)) :
    outputList mem₂ (b + v) = outputList mem₁ v := by
  rw [fits_iff, length_outputList] at hfit
  have hlen : mem₂ (b + v) = mem₁ v := hwin v (by omega)
  refine List.ext_getElem (by simp only [length_outputList, hlen]) fun i hi₁ hi₂ => ?_
  rw [getElem_outputList, getElem_outputList]
  rw [length_outputList] at hi₂
  have haddr : b + v + 1 + i = b + (v + 1 + i) := by omega
  rw [haddr]
  exact hwin (v + 1 + i) (by omega)

/-- Postcondition for simulating a list-valued execution of `P`. -/
structure SimListPost {r : ℕ} (P : Program Basis.standard r) (w_P b : ℕ)
    (out : List ℕ) (mem₀ : ℕ → ℕ) (y : Data (simRegs P)) : Prop where
  /-- The shifted result address holds `out` as a length-prefixed array. -/
  output_eq : outputList y.mem (b + y.regs SimReg.result) = out
  /-- The final occupied address within `P`'s window fits in `w_P` bits. -/
  fits_out : Fits w_P (y.regs SimReg.result + out.length)
  /-- The base register still holds `b`. -/
  base_eq : y.regs SimReg.base = b
  /-- The width register still holds `w_P`. -/
  width_eq : y.regs SimReg.width = w_P
  /-- Every memory cell outside `[b, b + 2 ^ w_P)` is unchanged from `mem₀`. -/
  mem_frame : ∀ a, a < b ∨ b + 2 ^ w_P ≤ a → y.mem a = mem₀ a

/-- Simulation theorem for a list-valued execution `ExecutesList w_P P ⟨0, d₀⟩ out n`. -/
theorem exec_simulate_of_executesList {r W w_P b n : ℕ} {P : Program Basis.standard r}
    {d₀ : Data r} {out : List ℕ} {x : Data (simRegs P)}
    (hex : ExecutesList w_P P ⟨0, d₀⟩ out n) (hd₀_bnd : d₀.Bounded w_P)
    (hinit : SimInit P w_P b d₀ x) (hwin : b + 2 ^ w_P ≤ 2 ^ W)
    (hw : w_P ≤ W) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W (simulate P) x y (n * simStepCost P + simInitCost P) ∧
      SimListPost P w_P b out x.mem y := by
  obtain ⟨t, m, v, hruns, hhalt, hout, hfit, rfl⟩ := hex
  obtain ⟨y, hy, hhy⟩ := exec_simulate hruns hhalt hd₀_bnd hinit hwin hw hW
  refine ⟨y, hy, ?_⟩
  have hshift := outputList_shift_of_window hhy.mem_window (hout ▸ hfit)
  exact
    { output_eq := by rw [hhy.result_eq, hshift, hout]
      fits_out := by rw [hhy.result_eq]; exact hfit
      base_eq := hhy.base_eq
      width_eq := hhy.width_eq
      mem_frame := hhy.mem_frame }

/-- Simulation theorem inside a caller's larger register file via an injective renaming `f`,
preserving every register outside the interpreter's bank and every cell outside
`[b, b + 2 ^ w_P)`. -/
theorem exec_simulate_rename {r R W w_P b n : ℕ} {P : Program Basis.standard r}
    (f : Fin (simRegs P) → Fin R) (hf : Function.Injective f)
    {d₀ : Data r} {out : List ℕ} {x : Data R}
    (hex : ExecutesList w_P P ⟨0, d₀⟩ out n) (hd₀_bnd : d₀.Bounded w_P)
    (hinit : SimInit P w_P b d₀ (x.comap f)) (hwin : b + 2 ^ w_P ≤ 2 ^ W)
    (hw : w_P ≤ W) (hW : 1 ≤ W) :
    ∃ y, ExecWithin W ((simulate P).rename f) x y (n * simStepCost P + simInitCost P) ∧
      SimListPost P w_P b out x.mem (y.comap f) ∧
      ∀ i, (∀ j, f j ≠ i) → y.regs i = x.regs i :=
  ExecWithin.rename_post hf (exec_simulate_of_executesList hex hd₀_bnd hinit hwin hw hW)

end Papers.arxiv_2608_30945.RAM
