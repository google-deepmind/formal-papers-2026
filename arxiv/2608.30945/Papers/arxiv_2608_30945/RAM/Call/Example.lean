/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Call.Flow

/-!
# Example caller of `callFlow`

This file demonstrates how a structured word-RAM program calls the minimum-cost flow oracle via
`callFlow` and `exec_callFlow_rename`. On a small two-vertex feasible instance `exampleInstance`,
the caller `exampleCaller F`:

1. writes `exampleInstance.encode.length :: exampleInstance.encode` starting at window base `b`;
2. invokes `(callFlow F).rename (ExampleReg.flow F)` using `exec_callFlow_rename`;
3. reads the first word of `F.answer exampleInstance` from `*(outAddr + 1)` into `ExampleReg.val F`.

Because `exampleInstance` is feasible, `IsCorrectAnswer` implies the first word is `1`. The
specification `exec_exampleCaller` also records preservation of a caller register (`saved`) and of
all memory outside `[b, b + 2 ^ wordSize F.c exampleInstance.encode)`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM MinCostFlow

/-! ## A concrete feasible instance -/

/-- A small valid two-vertex feasible instance: one arc `(0, 1)` of capacity `[0, 1]` and cost `0`,
with demands `[1, -1]`. -/
@[expose] def exampleInstance : Instance :=
  { n := 2
    edges := [⟨0, 1, 0, 1, 0⟩]
    demand := [1, -1] }

/-- `exampleInstance` is well formed. -/
theorem exampleInstance_isValid : exampleInstance.IsValid := by
  refine ⟨fun e he => ?_, rfl⟩
  simp only [exampleInstance, List.mem_singleton] at he
  subst he
  exact ⟨by decide, by decide⟩

/-- The unit flow `f 0 = 1` is feasible for `exampleInstance`. -/
theorem exampleInstance_feasible : exampleInstance.IsFeasible (fun _ => 1) := by
  have huniv : (Finset.univ : Finset (Fin exampleInstance.m)) = {⟨0, by decide⟩} := by decide
  refine ⟨fun v => ?_, fun j => ?_⟩
  · rw [huniv, Finset.sum_singleton]
    fin_cases v <;>
      simp only [exampleInstance, Instance.edge, Edge.b, Instance.d,
        List.getElem_cons_zero, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
        Nat.one_ne_zero, Nat.zero_ne_one, mul_one, sub_zero, zero_sub, Int.cast_one, Int.cast_neg]
  · fin_cases j
    simp only [exampleInstance, Instance.edge, List.getElem_cons_zero, Int.cast_zero,
      Int.cast_one, zero_le_one, le_refl, and_self]

/-- Every correct answer for `exampleInstance` begins with `1`. -/
theorem head_eq_one_of_exampleInstance_correct {out : List ℕ}
    (h : exampleInstance.IsCorrectAnswer out) :
    0 < out.length ∧ out.getD 0 0 = 1 := by
  rcases h with ⟨_, hinfeas⟩ | ⟨_, _, rfl⟩
  · exact absurd exampleInstance_feasible (hinfeas _)
  · exact ⟨by simp only [List.length_cons]; omega, rfl⟩

/-! ## Caller register layout and code -/

/-- Total registers of `exampleCaller F`: `flowRegs F` for the flow bank plus `4` caller
registers. -/
@[expose] def exampleRegs (F : FlowOracle) : ℕ :=
  flowRegs F + 4

namespace ExampleReg

variable (F : FlowOracle)

/-- Injective register map placing `callFlow F` in the lower `flowRegs F` registers. -/
@[expose] def flow (q : Fin (flowRegs F)) : Fin (exampleRegs F) :=
  q.castAdd 4

/-- Write/read pointer register owned by the caller. -/
@[expose] def ptr : Fin (exampleRegs F) :=
  ⟨flowRegs F, by unfold exampleRegs; omega⟩

/-- Value/output register owned by the caller. -/
@[expose] def val : Fin (exampleRegs F) :=
  ⟨flowRegs F + 1, by unfold exampleRegs; omega⟩

/-- Constant `1` register owned by the caller. -/
@[expose] def one : Fin (exampleRegs F) :=
  ⟨flowRegs F + 2, by unfold exampleRegs; omega⟩

/-- An extra caller register preserved across the flow call. -/
@[expose] def saved : Fin (exampleRegs F) :=
  ⟨flowRegs F + 3, by unfold exampleRegs; omega⟩

/-- `ExampleReg.flow F` is injective. -/
theorem flow_injective : Function.Injective (flow F) :=
  Fin.castAdd_injective (flowRegs F) 4

end ExampleReg

/-- Write a static list of words sequentially starting at the address in `ptr`, advancing `ptr` by
`one` after each write. -/
@[expose] def writeStaticList (F : FlowOracle) :
    List ℕ → Code Basis.standard (exampleRegs F)
  | [] => .op (.copy (ExampleReg.ptr F) (ExampleReg.ptr F))
  | v :: vs =>
    .seq (.op (.const (ExampleReg.val F) v))
      (.seq (.op (.store (ExampleReg.ptr F) (ExampleReg.val F)))
        (.seq (.op (.bin .add (ExampleReg.ptr F) (ExampleReg.ptr F) (ExampleReg.one F)))
          (writeStaticList F vs)))

/-- Example caller: writes `exampleInstance.encode.length :: exampleInstance.encode` at `base`,
calls `callFlow F`, and reads the first word of `F.answer exampleInstance` into `ExampleReg.val F`.
-/
@[expose] def exampleCaller (F : FlowOracle) : Code Basis.standard (exampleRegs F) :=
  let rBase := ExampleReg.flow F (FlowReg.base F)
  let rOut := ExampleReg.flow F (FlowReg.outAddr F)
  let rPtr := ExampleReg.ptr F
  let rVal := ExampleReg.val F
  let rOne := ExampleReg.one F
  .seq (.op (.copy rPtr rBase))
    (.seq (.op (.const rOne 1))
      (.seq (writeStaticList F (exampleInstance.encode.length :: exampleInstance.encode))
        (.seq ((callFlow F).rename (ExampleReg.flow F))
          (.seq (.op (.bin .add rPtr rOut rOne))
            (.op (.load rVal rPtr))))))

/-! ## Verification of the example caller -/

private theorem ex_fin_ne {n : ℕ} {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b :=
  fun he => h (congrArg Fin.val he)

private theorem ex_reg_set_ne {r : ℕ} {x : Data r} {i j : Fin r} {v : ℕ} (h : j.1 ≠ i.1) :
    (x.set i v).regs j = x.regs j := by
  rw [Data.set_regs, Function.update_of_ne (ex_fin_ne h)]

/-- Prepend one 3-instruction word write (`const`, `store`, `add`) to a continuation `rest`. -/
private theorem exec_writeStaticWord (F : FlowOracle) {W p v t : ℕ}
    {rest : Code Basis.standard (exampleRegs F)} {x y : Data (exampleRegs F)}
    (hptr : x.regs (ExampleReg.ptr F) = p) (hone : x.regs (ExampleReg.one F) = 1)
    (hfit_v : Fits W v) (hfit_p1 : Fits W (p + 1))
    (hy : ExecWithin W rest
      (((x.set (ExampleReg.val F) v).write p v).set (ExampleReg.ptr F) (p + 1)) y t) :
    ExecWithin W
      (.seq (.op (.const (ExampleReg.val F) v))
        (.seq (.op (.store (ExampleReg.ptr F) (ExampleReg.val F)))
          (.seq (.op (.bin .add (ExampleReg.ptr F) (ExampleReg.ptr F) (ExampleReg.one F)))
            rest))) x y (3 + t) := by
  let x₁ := x.set (ExampleReg.val F) v
  let x₂ := x₁.write p v
  let x₃ := x₂.set (ExampleReg.ptr F) (p + 1)
  have h1 : ExecWithin (B := .standard) W (.op (.const (ExampleReg.val F) v)) x x₁ 1 :=
    ExecWithin.const hfit_v
  have hx₁_ptr : x₁.regs (ExampleReg.ptr F) = p := by
    rw [ex_reg_set_ne (by simp only [ExampleReg.ptr, ExampleReg.val]; omega)]; exact hptr
  have hx₁_val : x₁.regs (ExampleReg.val F) = v := by rw [Data.set_regs, Function.update_self]
  have h2 : ExecWithin (B := .standard) W
      (.op (.store (ExampleReg.ptr F) (ExampleReg.val F))) x₁ x₂ 1 := by
    simpa only [x₂, hx₁_ptr, hx₁_val] using ExecWithin.store (w := W) (B := .standard)
      (a := ExampleReg.ptr F) (s := ExampleReg.val F) (x := x₁)
  have hx₂_one : x₂.regs (ExampleReg.one F) = 1 := by
    rw [Data.write_regs, ex_reg_set_ne (by simp only [ExampleReg.one, ExampleReg.val]; omega)]
    exact hone
  have hx₂_ptr : x₂.regs (ExampleReg.ptr F) = p := hx₁_ptr
  have h3 : ExecWithin W (.op (.bin .add (ExampleReg.ptr F) (ExampleReg.ptr F)
      (ExampleReg.one F))) x₂ x₃ 1 := by
    simpa only [x₃, BinOp.eval, hx₂_ptr, hx₂_one] using
      ExecWithin.bin (w := W) (f := .add) (d := ExampleReg.ptr F) (i := ExampleReg.ptr F)
        (j := ExampleReg.one F) (x := x₂)
        (by simpa only [BinOp.eval, hx₂_ptr, hx₂_one] using hfit_p1)
  exact (h1.seq (h2.seq (h3.seq hy))).mono (by omega)

/-- Executing `writeStaticList F ws` writes `ws` into `[p, p + ws.length)`, leaves all other
memory cells unchanged, and preserves all registers outside `ptr` and `val`. -/
private theorem exec_writeStaticList (F : FlowOracle) {W p : ℕ} (ws : List ℕ)
    (x : Data (exampleRegs F)) (hptr : x.regs (ExampleReg.ptr F) = p)
    (hone : x.regs (ExampleReg.one F) = 1) (hfit_end : p + ws.length < 2 ^ W)
    (hfit_ws : ∀ v ∈ ws, Fits W v) :
    ∃ y, ExecWithin W (writeStaticList F ws) x y (3 * ws.length + 1) ∧
      (∀ (i : ℕ) (hi : i < ws.length), y.mem (p + i) = ws[i]) ∧
      (∀ a, a < p ∨ p + ws.length ≤ a → y.mem a = x.mem a) ∧
      (∀ q : Fin (exampleRegs F), q ≠ ExampleReg.ptr F → q ≠ ExampleReg.val F →
        y.regs q = x.regs q) := by
  induction ws generalizing p x with
  | nil =>
    refine ⟨x.set (ExampleReg.ptr F) (x.regs (ExampleReg.ptr F)), ExecWithin.copy,
      fun i hi => by simp only [List.length_nil] at hi; omega, fun _ _ => rfl, ?_⟩
    intro q hqp _
    rw [Data.set_regs, Function.update_of_ne hqp]
  | cons v vs ih =>
    let x₃ := ((x.set (ExampleReg.val F) v).write p v).set (ExampleReg.ptr F) (p + 1)
    have hfit_p1 : Fits W (p + 1) := by
      rw [fits_iff]; simp only [List.length_cons] at hfit_end; omega
    have hx₃_ptr : x₃.regs (ExampleReg.ptr F) = p + 1 := by rw [Data.set_regs, Function.update_self]
    have hx₃_one : x₃.regs (ExampleReg.one F) = 1 := by
      rw [ex_reg_set_ne (by simp only [ExampleReg.one, ExampleReg.ptr]; omega), Data.write_regs,
        ex_reg_set_ne (by simp only [ExampleReg.one, ExampleReg.val]; omega)]
      exact hone
    obtain ⟨y, hy, hwords, hframe, hregs⟩ := ih (p := p + 1) x₃ hx₃_ptr hx₃_one
      (by simp only [List.length_cons] at hfit_end; omega)
      (fun u hu => hfit_ws u (List.mem_cons_of_mem v hu))
    refine ⟨y, (exec_writeStaticWord F hptr hone (hfit_ws v List.mem_cons_self) hfit_p1 hy).mono
      (by simp only [List.length_cons]; omega), ?_, ?_, ?_⟩
    · intro i hi
      rcases i with _ | k
      · rw [add_zero, hframe p (by omega)]
        simp only [x₃, Data.set_mem, Data.write_mem, Function.update_self, List.getElem_cons_zero]
      · have hk : k < vs.length := by simp only [List.length_cons] at hi; omega
        rw [show p + (k + 1) = (p + 1) + k by omega, hwords k hk, List.getElem_cons_succ]
    · intro a ha
      rw [hframe a (by simp only [List.length_cons] at ha; omega)]
      have hne : a ≠ p := by simp only [List.length_cons] at ha; omega
      simp only [x₃, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
    · intro q hqp hqv
      rw [hregs q hqp hqv, Data.set_regs, Function.update_of_ne hqp, Data.write_regs,
        Data.set_regs, Function.update_of_ne hqv]

/-- Postcondition of `exampleCaller F`. -/
structure ExamplePost (F : FlowOracle) (b : ℕ) (x y : Data (exampleRegs F)) : Prop where
  /-- The first word of `F.answer exampleInstance` is loaded into `ExampleReg.val F` and is `1`. -/
  first_word_eq : y.regs (ExampleReg.val F) = 1
  /-- The width `wordSize F.c exampleInstance.encode` is available for advancing the frontier. -/
  width_eq : y.regs (ExampleReg.flow F (FlowReg.width F)) =
    wordSize F.c exampleInstance.encode
  /-- The caller's `saved` register is preserved across the flow call. -/
  saved_eq : y.regs (ExampleReg.saved F) = x.regs (ExampleReg.saved F)
  /-- Every memory cell outside `[b, b + 2 ^ wordSize F.c exampleInstance.encode)` is unchanged. -/
  mem_frame : ∀ a, a < b ∨ b + 2 ^ wordSize F.c exampleInstance.encode ≤ a →
    y.mem a = x.mem a

/-- Build `FlowWindow` for `exampleInstance.encode` from the writes of `writeStaticList`. -/
private theorem flowWindow_of_writeStaticList (F : FlowOracle) {b : ℕ} {mem₀ mem₃ : ℕ → ℕ}
    (hzero : ∀ a, b ≤ a → a < b + 2 ^ wordSize F.c exampleInstance.encode → mem₀ a = 0)
    (h3_words : ∀ i (hi : i < (exampleInstance.encode.length :: exampleInstance.encode).length),
      mem₃ (b + i) = (exampleInstance.encode.length :: exampleInstance.encode)[i]'hi)
    (h3_frame : ∀ a,
      a < b ∨ b + (exampleInstance.encode.length :: exampleInstance.encode).length ≤ a →
      mem₃ a = mem₀ a) :
    FlowWindow mem₃ b (wordSize F.c exampleInstance.encode) exampleInstance.encode where
  len_eq := by
    have h0 := h3_words 0 (by simp only [List.length_cons]; omega)
    rw [add_zero, List.getElem_cons_zero] at h0
    exact h0
  word_eq i hi := by
    have haddr : b + 1 + i = b + (i + 1) := by omega
    have hi' := h3_words (i + 1) (by simp only [List.length_cons]; omega)
    rw [List.getElem_cons_succ] at hi'
    rw [haddr]
    exact hi'
  zero_tail a ha₁ ha₂ := by
    rw [h3_frame a (by simp only [List.length_cons]; omega)]
    exact hzero a (by omega) ha₂

/-- Phase 1 of `exampleCaller`: write `exampleInstance.encode.length :: exampleInstance.encode`
into `[b, b + 1 + len)` and establish `FlowWindow`. -/
private theorem exec_example_write (F : FlowOracle) {W b : ℕ} {x : Data (exampleRegs F)}
    (hbase : x.regs (ExampleReg.flow F (FlowReg.base F)) = b)
    (hzero : ∀ a, b ≤ a → a < b + 2 ^ wordSize F.c exampleInstance.encode → x.mem a = 0)
    (hwin : b + 2 ^ wordSize F.c exampleInstance.encode ≤ 2 ^ W) :
    ∃ x₃, ExecWithin W
        (.seq (.op (.copy (ExampleReg.ptr F) (ExampleReg.flow F (FlowReg.base F))))
          (.seq (.op (.const (ExampleReg.one F) 1))
            (writeStaticList F (exampleInstance.encode.length :: exampleInstance.encode))))
        x x₃ (3 * exampleInstance.encode.length + 6) ∧
      x₃.regs (ExampleReg.flow F (FlowReg.base F)) = b ∧
      x₃.regs (ExampleReg.one F) = 1 ∧
      x₃.regs (ExampleReg.saved F) = x.regs (ExampleReg.saved F) ∧
      FlowWindow x₃.mem b (wordSize F.c exampleInstance.encode) exampleInstance.encode ∧
      ∀ a, a < b ∨ b + 2 ^ wordSize F.c exampleInstance.encode ≤ a → x₃.mem a = x.mem a := by
  have hw_le : wordSize F.c exampleInstance.encode ≤ W :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hw2 : 2 ≤ wordSize F.c exampleInstance.encode :=
    FlowOracle.two_le_wordSize F.c_pos exampleInstance.encode
  have hlt_win := FlowOracle.lt_two_pow_wordSize F.c_pos exampleInstance.encode
  have hfits_in : InputFits W exampleInstance.encode :=
    (FlowOracle.inputFits_wordSize F.c_pos exampleInstance.encode).mono hw_le
  let x₁ := x.set (ExampleReg.ptr F) b
  let x₂ := x₁.set (ExampleReg.one F) 1
  have h1 : ExecWithin (B := .standard) W
      (.op (.copy (ExampleReg.ptr F) (ExampleReg.flow F (FlowReg.base F)))) x x₁ 1 := by
    simpa only [x₁, hbase] using ExecWithin.copy (w := W) (B := .standard)
      (d := ExampleReg.ptr F) (s := ExampleReg.flow F (FlowReg.base F)) (x := x)
  have h2 : ExecWithin (B := .standard) W (.op (.const (ExampleReg.one F) 1)) x₁ x₂ 1 :=
    ExecWithin.const (fits_one (by omega))
  have hx₂_ptr : x₂.regs (ExampleReg.ptr F) = b := by
    rw [ex_reg_set_ne (by simp only [ExampleReg.ptr, ExampleReg.one]; omega), Data.set_regs,
      Function.update_self]
  have hx₂_one : x₂.regs (ExampleReg.one F) = 1 := by rw [Data.set_regs, Function.update_self]
  have hws_fit : ∀ v ∈ exampleInstance.encode.length :: exampleInstance.encode, Fits W v := by
    intro v hv; rcases List.mem_cons.mp hv with rfl | hv'
    · exact hfits_in.left
    · exact hfits_in.right v hv'
  obtain ⟨x₃, h3, h3_words, h3_frame, h3_regs⟩ := exec_writeStaticList F
    (exampleInstance.encode.length :: exampleInstance.encode) x₂ hx₂_ptr hx₂_one
    (by simp only [List.length_cons]; omega) hws_fit
  have hb_lt : (ExampleReg.flow F (FlowReg.base F)).1 < flowRegs F := (FlowReg.base F).isLt
  refine ⟨x₃, (h1.seq (h2.seq h3)).mono (by simp only [List.length_cons]; omega),
    ?_, ?_, ?_, flowWindow_of_writeStaticList F hzero h3_words h3_frame,
    fun a ha => h3_frame a (by simp only [List.length_cons]; omega)⟩
  · rw [h3_regs _ (ex_fin_ne (by simp only [ExampleReg.ptr]; omega))
        (ex_fin_ne (by simp only [ExampleReg.val]; omega)),
      ex_reg_set_ne (by simp only [ExampleReg.one]; omega),
      ex_reg_set_ne (by simp only [ExampleReg.ptr]; omega), hbase]
  · rw [h3_regs _ (ex_fin_ne (by simp only [ExampleReg.one, ExampleReg.ptr]; omega))
      (ex_fin_ne (by simp only [ExampleReg.one, ExampleReg.val]; omega)), hx₂_one]
  · rw [h3_regs _ (ex_fin_ne (by simp only [ExampleReg.saved, ExampleReg.ptr]; omega))
        (ex_fin_ne (by simp only [ExampleReg.saved, ExampleReg.val]; omega)),
      ex_reg_set_ne (by simp only [ExampleReg.saved, ExampleReg.one]; omega),
      ex_reg_set_ne (by simp only [ExampleReg.saved, ExampleReg.ptr]; omega)]

/-- Assemble `ExamplePost` after the final `ptr`/`val` updates of `exampleCaller`. -/
private theorem examplePost_of_steps (F : FlowOracle) {b : ℕ} {x x₃ x₄ : Data (exampleRegs F)}
    (hx₃_saved : x₃.regs (ExampleReg.saved F) = x.regs (ExampleReg.saved F))
    (h3_frame : ∀ a, a < b ∨ b + 2 ^ wordSize F.c exampleInstance.encode ≤ a → x₃.mem a = x.mem a)
    (hpost₄ : FlowCallPost F exampleInstance b x₃.mem (x₄.comap (ExampleReg.flow F)))
    (hframe₄ : ∀ i, (∀ j, ExampleReg.flow F j ≠ i) → x₄.regs i = x₃.regs i) (p : ℕ) :
    ExamplePost F b x ((x₄.set (ExampleReg.ptr F) p).set (ExampleReg.val F) 1) where
  first_word_eq := by rw [Data.set_regs, Function.update_self]
  width_eq := by
    have hw_lt : (ExampleReg.flow F (FlowReg.width F)).1 < flowRegs F := (FlowReg.width F).isLt
    rw [ex_reg_set_ne (by simp only [ExampleReg.val]; omega),
      ex_reg_set_ne (by simp only [ExampleReg.ptr]; omega)]
    exact hpost₄.width_eq
  saved_eq := by
    have hne : ∀ j, ExampleReg.flow F j ≠ ExampleReg.saved F := fun j =>
      ex_fin_ne (by simp only [ExampleReg.flow, Fin.val_castAdd, ExampleReg.saved]; omega)
    rw [ex_reg_set_ne (by simp only [ExampleReg.saved, ExampleReg.val]; omega),
      ex_reg_set_ne (by simp only [ExampleReg.saved, ExampleReg.ptr]; omega),
      hframe₄ _ hne, hx₃_saved]
  mem_frame a ha := by
    have hmf : x₄.mem a = x₃.mem a := hpost₄.mem_frame a ha
    rw [Data.set_mem, Data.set_mem, hmf, h3_frame a ha]

/-- End-to-end `ExecWithin` specification of `exampleCaller F`: from any state with `base = b` and
a zeroed window `[b, b + 2 ^ w_P)` satisfying `b + 2 ^ w_P ≤ 2 ^ W`, `exampleCaller F` writes
`exampleInstance`, calls `F.P` via `callFlow F`, and reads the first output word `1`. -/
theorem exec_exampleCaller (F : FlowOracle) {W b : ℕ} {x : Data (exampleRegs F)}
    (hbase : x.regs (ExampleReg.flow F (FlowReg.base F)) = b)
    (hzero : ∀ a, b ≤ a → a < b + 2 ^ wordSize F.c exampleInstance.encode → x.mem a = 0)
    (hwin : b + 2 ^ wordSize F.c exampleInstance.encode ≤ 2 ^ W) :
    ∃ y T, ExecWithin W (exampleCaller F) x y T ∧
      ExamplePost F b x y ∧
      (T : ℝ) ≤ (flowCallConst F : ℝ) *
        (timeBound F.K F.ε exampleInstance + exampleInstance.encode.length + 1) +
        (3 * exampleInstance.encode.length + 8) := by
  obtain ⟨x₃, h123, hx₃_base, hx₃_one, hx₃_saved, hwin₃, h3_frame⟩ :=
    exec_example_write F hbase hzero hwin
  obtain ⟨x₄, Tflow, h4, ⟨hpost₄, hframe₄⟩, hTflow⟩ := exec_callFlow_rename F (ExampleReg.flow F)
    (ExampleReg.flow_injective F) exampleInstance_isValid hx₃_base hwin₃ hwin
  have h4_one : x₄.regs (ExampleReg.one F) = 1 := by
    have hne : ∀ j, ExampleReg.flow F j ≠ ExampleReg.one F := fun j =>
      ex_fin_ne (by simp only [ExampleReg.flow, Fin.val_castAdd, ExampleReg.one]; omega)
    rw [hframe₄ _ hne, hx₃_one]
  have hhead := head_eq_one_of_exampleInstance_correct hpost₄.isCorrect
  let outA := x₄.regs (ExampleReg.flow F (FlowReg.outAddr F))
  let x₅ := x₄.set (ExampleReg.ptr F) (outA + 1)
  have h5 : ExecWithin W (.op (.bin .add (ExampleReg.ptr F)
      (ExampleReg.flow F (FlowReg.outAddr F)) (ExampleReg.one F))) x₄ x₅ 1 := by
    have hfit : Fits W (outA + 1) := by
      have hend : outA + (F.answer exampleInstance).length <
          b + 2 ^ wordSize F.c exampleInstance.encode := hpost₄.outAddr_end_lt
      rw [fits_iff]; omega
    simpa only [x₅, outA, BinOp.eval, h4_one] using ExecWithin.bin (w := W) (f := .add)
      (d := ExampleReg.ptr F) (i := ExampleReg.flow F (FlowReg.outAddr F))
      (j := ExampleReg.one F) (x := x₄) (by simpa only [outA, BinOp.eval, h4_one] using hfit)
  have hmem_first : x₅.mem (outA + 1) = 1 := by
    have hout₄ : outputList x₄.mem outA = F.answer exampleInstance := hpost₄.output_eq
    have hget := getElem_outputList x₄.mem outA 0 (by rw [hout₄]; exact hhead.left)
    have hval : (outputList x₄.mem outA)[0]'(by rw [hout₄]; exact hhead.left) =
        (F.answer exampleInstance).getD 0 0 := by
      simp only [hout₄, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhead.left,
        Option.getD_some]
    rw [Data.set_mem, ← add_zero (outA + 1), ← hget, hval, hhead.right]
  let y := x₅.set (ExampleReg.val F) 1
  have h6 : ExecWithin (B := .standard) W
      (.op (.load (ExampleReg.val F) (ExampleReg.ptr F))) x₅ y 1 := by
    have hp5 : x₅.regs (ExampleReg.ptr F) = outA + 1 := by rw [Data.set_regs, Function.update_self]
    simpa only [y, hp5, hmem_first] using ExecWithin.load (w := W) (B := .standard)
      (d := ExampleReg.val F) (a := ExampleReg.ptr F) (x := x₅)
  let T := Tflow + (3 * exampleInstance.encode.length + 8)
  have hex : ExecWithin W (exampleCaller F) x y T := by
    unfold exampleCaller
    rcases h123 with ⟨n₁, hn₁, he₁⟩
    rcases h4.seq (h5.seq h6) with ⟨n₂, hn₂, he₂⟩
    cases he₁ with
    | seq ha hb =>
      cases hb with
      | seq hc hd => exact ⟨_, by dsimp only [T]; omega, .seq ha (.seq hc (.seq hd he₂))⟩
  refine ⟨y, T, hex, examplePost_of_steps F hx₃_saved h3_frame hpost₄ hframe₄ (outA + 1), ?_⟩
  dsimp only [T]; push_cast; linarith

end Papers.arxiv_2608_30945.RAM
