/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Essential.ReachDecode
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Papers.arxiv_2608_30945.RAM.Bridge.Essential

/-!
# Extracting the non-return arcs of `essentialFlowInstance` in `O(n + m + k)`

This file implements `emitArcsCode` and the combined `decodeAndEmitCode` on `ReachReg` (`Fin 20`),
writing the `M_H = n + 1 + m + k` non-return arcs of `essentialFlowInstance adj ts v` into parallel
arrays `tailBase`, `headBase`, `capBase` in linear time.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM MinCostFlow

/-! ## Phase 3: Emit the `M_H` non-return arcs into `tail`, `head`, `cap` -/

/-- Phase 3a: write split arcs `0 .. n - 1` (`(2x, 2x + 1, if x = v then k + 1 else 1)`) and
source arc `n` (`(2n, 2v, k + 1)`). -/
@[expose] def emitSplitSrcBody : Code Basis.standard 20 :=
  ram[
    ReachReg.rD ← ReachReg.rC + ReachReg.rC;
    *ReachReg.rP ← ReachReg.rD;
    ReachReg.rD ← ReachReg.rD + ReachReg.rOne;
    *ReachReg.rQ ← ReachReg.rD;
    if ReachReg.rC = ReachReg.rV then [
      *ReachReg.rS ← ReachReg.rF
    ] else [
      *ReachReg.rS ← ReachReg.rOne
    ];
    ReachReg.rP ← ReachReg.rP + ReachReg.rOne;
    ReachReg.rQ ← ReachReg.rQ + ReachReg.rOne;
    ReachReg.rS ← ReachReg.rS + ReachReg.rOne;
    ReachReg.rC ← ReachReg.rC + ReachReg.rOne
  ]

/-- Phase 3a code: split arcs and source arc. -/
@[expose] def emitSplitSrcCode : Code Basis.standard 20 :=
  ram[
    ReachReg.rP ← ReachReg.rFr + ReachReg.rMH;
    ReachReg.rQ ← ReachReg.rP + ReachReg.rMH;
    ReachReg.rS ← ReachReg.rQ + ReachReg.rMH;
    ReachReg.rF ← ReachReg.rK + ReachReg.rOne;
    ReachReg.rC ← #0;
    ⟪.loop (.lt ReachReg.rC ReachReg.rN) emitSplitSrcBody⟫;
    ReachReg.rD ← ReachReg.rN + ReachReg.rN;
    *ReachReg.rP ← ReachReg.rD;
    ReachReg.rD ← ReachReg.rV + ReachReg.rV;
    *ReachReg.rQ ← ReachReg.rD;
    *ReachReg.rS ← ReachReg.rF;
    ReachReg.rP ← ReachReg.rP + ReachReg.rOne;
    ReachReg.rQ ← ReachReg.rQ + ReachReg.rOne;
    ReachReg.rS ← ReachReg.rS + ReachReg.rOne
  ]

/-- Phase 3b inner loop: write all outgoing graph arcs of vertex `x`. -/
@[expose] def emitGraphInnerBody : Code Basis.standard 20 :=
  ram[
    ReachReg.rOut ← *ReachReg.rE;
    ReachReg.rOut ← ReachReg.rOut + ReachReg.rOut;
    *ReachReg.rP ← ReachReg.rF;
    *ReachReg.rQ ← ReachReg.rOut;
    ReachReg.rOut ← ReachReg.rK + ReachReg.rOne;
    *ReachReg.rS ← ReachReg.rOut;
    ReachReg.rP ← ReachReg.rP + ReachReg.rOne;
    ReachReg.rQ ← ReachReg.rQ + ReachReg.rOne;
    ReachReg.rS ← ReachReg.rS + ReachReg.rOne;
    ReachReg.rE ← ReachReg.rE + ReachReg.rOne;
    ReachReg.rD ← ReachReg.rD + ReachReg.rOne
  ]

/-- Phase 3b outer loop: advance vertex `x` and iterate over its outgoing CSR slice. -/
@[expose] def emitGraphOuterBody : Code Basis.standard 20 :=
  ram[
    ReachReg.rB ← ReachReg.rB + ReachReg.rOne;
    ReachReg.rA ← *ReachReg.rB;
    ReachReg.rF ← ReachReg.rC + ReachReg.rC;
    ReachReg.rF ← ReachReg.rF + ReachReg.rOne;
    ⟪.loop (.lt ReachReg.rD ReachReg.rA) emitGraphInnerBody⟫;
    ReachReg.rC ← ReachReg.rC + ReachReg.rOne
  ]

/-- Phase 3b code: write all `m` graph arcs `(2x + 1, 2y, k + 1)` at indices `n + 1 .. n + m`. -/
@[expose] def emitGraphArcsCode : Code Basis.standard 20 :=
  ram[
    ReachReg.rA ← #3;
    ReachReg.rB ← ReachReg.rG + ReachReg.rA;
    ReachReg.rB ← ReachReg.rB + ReachReg.rK;
    ReachReg.rB ← ReachReg.rB + ReachReg.rN;
    ReachReg.rE ← ReachReg.rB + ReachReg.rN;
    ReachReg.rE ← ReachReg.rE + ReachReg.rOne;
    ReachReg.rC ← #0;
    ReachReg.rD ← #0;
    ⟪.loop (.lt ReachReg.rC ReachReg.rN) emitGraphOuterBody⟫
  ]

/-- Phase 3c loop body: write one terminal arc `(2t + 1, 2n + 1, k + 1)`. -/
@[expose] def emitTermArcsBody : Code Basis.standard 20 :=
  ram[
    ReachReg.rD ← *ReachReg.rB;
    ReachReg.rD ← ReachReg.rD + ReachReg.rD;
    ReachReg.rD ← ReachReg.rD + ReachReg.rOne;
    *ReachReg.rP ← ReachReg.rD;
    *ReachReg.rQ ← ReachReg.rA;
    *ReachReg.rS ← ReachReg.rF;
    ReachReg.rP ← ReachReg.rP + ReachReg.rOne;
    ReachReg.rQ ← ReachReg.rQ + ReachReg.rOne;
    ReachReg.rS ← ReachReg.rS + ReachReg.rOne;
    ReachReg.rB ← ReachReg.rB + ReachReg.rOne;
    ReachReg.rC ← ReachReg.rC + ReachReg.rOne
  ]

/-- Phase 3c code: write all `k` terminal arcs at indices `n + 1 + m .. n + m + k`. -/
@[expose] def emitTermArcsCode : Code Basis.standard 20 :=
  ram[
    ReachReg.rA ← #3;
    ReachReg.rB ← ReachReg.rG + ReachReg.rA;
    ReachReg.rA ← ReachReg.rN + ReachReg.rN;
    ReachReg.rA ← ReachReg.rA + ReachReg.rOne;
    ReachReg.rF ← ReachReg.rK + ReachReg.rOne;
    ReachReg.rC ← #0;
    ⟪.loop (.lt ReachReg.rC ReachReg.rK) emitTermArcsBody⟫
  ]

/-- Full Phase 3 code: emit all `M_H` non-return arcs into `tail`, `head`, `cap`. -/
@[expose] def emitArcsCode : Code Basis.standard 20 :=
  .seq emitSplitSrcCode (.seq emitGraphArcsCode emitTermArcsCode)

/-- `emitArcsCode` uses no `rand` instruction. -/
theorem isRandFree_emitArcsCode : emitArcsCode.IsRandFree := by
  unfold emitArcsCode emitSplitSrcCode emitSplitSrcBody emitGraphArcsCode emitGraphOuterBody
    emitGraphInnerBody emitTermArcsCode emitTermArcsBody
  decide

/-- Partial arc-array invariant covering indices `[0, cnt)` of `nonRetEdges`. -/
private structure PartialArcs (mem mem₀ : ℕ → ℕ) (fr : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (v cnt : ℕ) : Prop where
  cnt_le : cnt ≤ reachMH adj.length (edgeCount adj) ts.length
  tail_eq : ∀ j (hj : j < cnt),
    mem (tailBase fr adj.length (edgeCount adj) ts.length + j) =
      ((nonRetEdges adj ts v)[j]'(by rw [length_nonRetEdges]; exact lt_of_lt_of_le hj cnt_le)).tail
  head_eq : ∀ j (hj : j < cnt),
    mem (headBase fr adj.length (edgeCount adj) ts.length + j) =
      ((nonRetEdges adj ts v)[j]'(by rw [length_nonRetEdges]; exact lt_of_lt_of_le hj cnt_le)).head
  cap_eq : ∀ j (hj : j < cnt),
    (mem (capBase fr adj.length (edgeCount adj) ts.length + j) : ℤ) =
      ((nonRetEdges adj ts v)[j]'(by rw [length_nonRetEdges]; exact lt_of_lt_of_le hj cnt_le)).upper
  frame_lo : ∀ a, a < tailBase fr adj.length (edgeCount adj) ts.length → mem a = mem₀ a
  zero_hi : ∀ a, revDegBase fr adj.length (edgeCount adj) ts.length ≤ a → mem a = 0

/-- Preserve `ReachBaseRegs` when all ten base registers are unchanged. -/
private theorem reachBaseRegs_frame {g v ansAddr fr n k m : ℕ} {d z : Data 20}
    (hb : ReachBaseRegs d g v ansAddr fr n k m)
    (h : ∀ r : Fin 20,
      r = ReachReg.rG ∨ r = ReachReg.rV ∨ r = ReachReg.rAns ∨ r = ReachReg.rFr ∨
      r = ReachReg.rN ∨ r = ReachReg.rK ∨ r = ReachReg.rM ∨ r = ReachReg.rMH ∨
      r = ReachReg.rNH ∨ r = ReachReg.rOne → z.regs r = d.regs r) :
    ReachBaseRegs z g v ansAddr fr n k m :=
  ⟨(h _ (by simp only [true_or])).trans hb.reg_g,
   (h _ (by simp only [true_or, or_true])).trans hb.reg_v,
   (h _ (by simp only [true_or, or_true])).trans hb.reg_ans,
   (h _ (by simp only [true_or, or_true])).trans hb.reg_fr,
   (h _ (by simp only [true_or, or_true])).trans hb.reg_n,
   (h _ (by simp only [true_or, or_true])).trans hb.reg_k,
   (h _ (by simp only [true_or, or_true])).trans hb.reg_m,
   (h _ (by simp only [true_or, or_true])).trans hb.reg_mh,
   (h _ (by simp only [true_or, or_true])).trans hb.reg_nh,
   (h _ (by simp only [or_true])).trans hb.reg_one⟩

/-- Evaluating three nested `Function.update`s at an address distinct from all three targets. -/
private theorem update3_of_ne {mem : ℕ → ℕ} {a₁ a₂ a₃ v₁ v₂ v₃ a : ℕ}
    (h₁ : a ≠ a₁) (h₂ : a ≠ a₂) (h₃ : a ≠ a₃) :
    Function.update (Function.update (Function.update mem a₁ v₁) a₂ v₂) a₃ v₃ a = mem a := by
  simp only [Function.update_of_ne h₃, Function.update_of_ne h₂, Function.update_of_ne h₁]

/-- Helper: writing one arc `(t, h, c)` at index `cnt < M_H` extends `PartialArcs` from `cnt`
to `cnt + 1`. -/
private theorem partialArcs_step {mem mem₀ : ℕ → ℕ} {fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {v cnt t h c : ℕ} (hpa : PartialArcs mem mem₀ fr adj ts v cnt)
    (hcnt : cnt < reachMH adj.length (edgeCount adj) ts.length)
    (he : (nonRetEdges adj ts v)[cnt]'(by rw [length_nonRetEdges]; exact hcnt) = arc t h c 0) :
    let n := adj.length; let m := edgeCount adj; let k := ts.length
    let mem' := Function.update
      (Function.update
        (Function.update mem (tailBase fr n m k + cnt) t)
        (headBase fr n m k + cnt) h)
      (capBase fr n m k + cnt) c
    PartialArcs mem' mem₀ fr adj ts v (cnt + 1) := by
  intro n m k mem'
  have hcnt' : cnt < reachMH n m k := hcnt
  have hdisj : tailBase fr n m k + cnt < headBase fr n m k ∧
      headBase fr n m k + cnt < capBase fr n m k ∧
      capBase fr n m k + cnt < revDegBase fr n m k := by
    unfold tailBase headBase capBase revDegBase; omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · dsimp only [mem']
      rw [update3_of_ne (by dsimp only [n, m, k]; omega)
        (by dsimp only [n, m, k]; unfold tailBase headBase; omega)
        (by dsimp only [n, m, k]; unfold tailBase capBase; omega)]
      exact hpa.tail_eq j hlt
    · have h1 : tailBase fr n m k + j ≠ capBase fr n m k + j := by unfold tailBase capBase; omega
      have h2 : tailBase fr n m k + j ≠ headBase fr n m k + j := by unfold tailBase headBase; omega
      dsimp only [mem', n, m, k] at h1 h2 ⊢
      simp only [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_self, he, arc]
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · dsimp only [mem']
      rw [update3_of_ne (by dsimp only [n, m, k]; unfold tailBase headBase; omega)
        (by dsimp only [n, m, k]; omega)
        (by dsimp only [n, m, k]; unfold headBase capBase; omega)]
      exact hpa.head_eq j hlt
    · have h1 : headBase fr n m k + j ≠ capBase fr n m k + j := by unfold headBase capBase; omega
      dsimp only [mem', n, m, k] at h1 ⊢
      simp only [Function.update_of_ne h1, Function.update_self, he, arc]
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · dsimp only [mem']
      rw [update3_of_ne (by dsimp only [n, m, k]; unfold tailBase capBase; omega)
        (by dsimp only [n, m, k]; unfold headBase capBase; omega)
        (by dsimp only [n, m, k]; omega)]
      exact hpa.cap_eq j hlt
    · dsimp only [mem', n, m, k]; simp only [Function.update_self, he, arc]
  · intro a ha
    have ha' : a < tailBase fr n m k := ha
    dsimp only [mem']
    rw [update3_of_ne (by omega) (by unfold tailBase headBase at *; omega)
      (by unfold tailBase capBase at *; omega)]
    exact hpa.frame_lo a ha
  · intro a ha
    have ha' : revDegBase fr n m k ≤ a := ha
    dsimp only [mem']
    rw [update3_of_ne (by omega) (by omega) (by omega)]
    exact hpa.zero_hi a ha

/-- Invariant for Phase 3a split-arc loop. -/
private structure SplitArcInv (g v ansAddr fr : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (mem₀ : ℕ → ℕ) (d : Data 20) : Prop where
  base : ReachBaseRegs d g v ansAddr fr adj.length ts.length (edgeCount adj)
  x_le : d.regs ReachReg.rC ≤ adj.length
  reg_p : d.regs ReachReg.rP = tailBase fr adj.length (edgeCount adj) ts.length + d.regs ReachReg.rC
  reg_q : d.regs ReachReg.rQ = headBase fr adj.length (edgeCount adj) ts.length + d.regs ReachReg.rC
  reg_s : d.regs ReachReg.rS = capBase fr adj.length (edgeCount adj) ts.length + d.regs ReachReg.rC
  reg_f : d.regs ReachReg.rF = ts.length + 1
  arcs : PartialArcs d.mem mem₀ fr adj ts v (d.regs ReachReg.rC)

/-- One step of `emitSplitSrcBody`. -/
private theorem emitSplitSrcBody_step {w g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {mem₀ : ℕ → ℕ} {d : Data 20}
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length))
    (hinv : SplitArcInv g v ansAddr fr adj ts mem₀ d)
    (hcond : (Cond.lt ReachReg.rC ReachReg.rN).Holds d) :
    ∃ z, ExecWithin w emitSplitSrcBody d z 12 ∧
      SplitArcInv g v ansAddr fr adj ts mem₀ z ∧
      adj.length - z.regs ReachReg.rC < adj.length - d.regs ReachReg.rC := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set x := d.regs ReachReg.rC with hx_eq
  have hx : x < n := by simpa only [Cond.holds_lt, hinv.base.reg_n] using hcond
  have hbase := hinv.base
  have hf : ∀ z, z ≤ fr + reachScratchSize n m k → Fits w z := fun z hz => hfit.of_le hz
  have hf_2x : Fits w (x + x) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_2x1 : Fits w (x + x + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_x1 : Fits w (x + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_p : Fits w (tailBase fr n m k + x + 1) :=
    hf _ (by unfold tailBase reachScratchSize reachMH reachNH; omega)
  have hf_q : Fits w (headBase fr n m k + x + 1) :=
    hf _ (by unfold headBase reachScratchSize reachMH reachNH; omega)
  have hf_s : Fits w (capBase fr n m k + x + 1) :=
    hf _ (by unfold capBase reachScratchSize reachMH reachNH; omega)
  have hstep := partialArcs_step hinv.arcs (by unfold reachMH; omega) (nonRetEdges_split hx)
  unfold emitSplitSrcBody; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_one, hbase.reg_v, hinv.reg_p, hinv.reg_q, hinv.reg_s, hinv.reg_f, hx_eq.symm]
  · refine ⟨⟨reachBaseRegs_frame hbase
        (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp),
        by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
        by wram_simp; exact hinv.reg_f, ?_⟩, by wram_simp; omega⟩
    wram_simp
    simpa only [ite_eq_left hc, show x + x = 2 * x by omega, Data.set_mem, Data.write_mem]
      using hstep
  · refine ⟨⟨reachBaseRegs_frame hbase
        (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp),
        by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
        by wram_simp; exact hinv.reg_f, ?_⟩, by wram_simp; omega⟩
    wram_simp
    simpa only [ite_eq_right hc, show x + x = 2 * x by omega, Data.set_mem, Data.write_mem]
      using hstep

/-- Initial `SplitArcInv` right after the preamble of `emitSplitSrcCode`. -/
private theorem splitArcInv_init {g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x d : Data 20}
    (hbase : ReachBaseRegs x g v ansAddr fr adj.length ts.length (edgeCount adj))
    (hzero : ∀ a, revDegBase fr adj.length (edgeCount adj) ts.length ≤ a → x.mem a = 0)
    (hd : d = ((((((x.set ReachReg.rP (fr + reachMH adj.length (edgeCount adj) ts.length)).set
      ReachReg.rQ (fr + reachMH adj.length (edgeCount adj) ts.length +
        reachMH adj.length (edgeCount adj) ts.length)).set
      ReachReg.rS (fr + reachMH adj.length (edgeCount adj) ts.length +
        reachMH adj.length (edgeCount adj) ts.length +
        reachMH adj.length (edgeCount adj) ts.length)).set
      ReachReg.rF (ts.length + 1)).set ReachReg.rC 0))) :
    SplitArcInv g v ansAddr fr adj ts x.mem d := by
  rw [hd]
  exact
    { base := reachBaseRegs_frame hbase
        (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp)
      x_le := by wram_simp; exact Nat.zero_le _
      reg_p := by wram_simp; unfold tailBase; rfl
      reg_q := by wram_simp; unfold headBase; omega
      reg_s := by wram_simp; unfold capBase; omega
      reg_f := by wram_simp
      arcs := by
        wram_simp
        exact ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _),
          fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _),
          fun _ _ => rfl, hzero⟩ }

/-- Specification of Phase 3a (`emitSplitSrcCode`). -/
private theorem emitSplitSrcCode_spec {w g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 20} (hv : v < adj.length)
    (hbase : ReachBaseRegs x g v ansAddr fr adj.length ts.length (edgeCount adj))
    (hzero : ∀ a, revDegBase fr adj.length (edgeCount adj) ts.length ≤ a → x.mem a = 0)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length)) :
    ∃ y, ExecWithin w emitSplitSrcCode x y (14 * adj.length + 15) ∧
      ReachBaseRegs y g v ansAddr fr adj.length ts.length (edgeCount adj) ∧
      y.regs ReachReg.rP = tailBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1) ∧
      y.regs ReachReg.rQ = headBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1) ∧
      y.regs ReachReg.rS = capBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1) ∧
      PartialArcs y.mem x.mem fr adj ts v (adj.length + 1) := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  have hf : ∀ z, z ≤ fr + reachScratchSize n m k → Fits w z := fun z hz => hfit.of_le hz
  have hf_p0 : Fits w (fr + reachMH n m k) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_q0 : Fits w (fr + reachMH n m k + reachMH n m k) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_s0 : Fits w (fr + reachMH n m k + reachMH n m k + reachMH n m k) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_k1 : Fits w (k + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  unfold emitSplitSrcCode
  refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_fr, hbase.reg_mh, hbase.reg_k, hbase.reg_one]
  refine WP.name fun d hd => ?_
  have hinv0 := splitArcInv_init hbase hzero hd
  obtain ⟨y₁, hy₁, hinv₁, hdone⟩ := ExecWithin.loop_invariant
    (SplitArcInv g v ansAddr fr adj ts x.mem)
    (fun z => n - z.regs ReachReg.rC)
    (fun z hz hc => emitSplitSrcBody_step hfit hz hc) hinv0
  have hc_eq : y₁.regs ReachReg.rC = n := by
    simp only [Cond.holds_lt, hinv₁.base.reg_n, not_lt] at hdone
    have := hinv₁.x_le; omega
  have hb₁ := hinv₁.base
  have hp1 : y₁.regs ReachReg.rP = tailBase fr n m k + n := by rw [hinv₁.reg_p, hc_eq]
  have hq1 : y₁.regs ReachReg.rQ = headBase fr n m k + n := by rw [hinv₁.reg_q, hc_eq]
  have hs1 : y₁.regs ReachReg.rS = capBase fr n m k + n := by rw [hinv₁.reg_s, hc_eq]
  have hf_2n : Fits w (n + n) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_2v : Fits w (v + v) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_pn : Fits w (tailBase fr n m k + n + 1) :=
    hf _ (by unfold tailBase reachScratchSize reachMH reachNH; omega)
  have hf_qn : Fits w (headBase fr n m k + n + 1) :=
    hf _ (by unfold headBase reachScratchSize reachMH reachNH; omega)
  have hf_sn : Fits w (capBase fr n m k + n + 1) :=
    hf _ (by unfold capBase reachScratchSize reachMH reachNH; omega)
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hb₁.reg_n, hb₁.reg_v, hb₁.reg_one, hp1, hq1, hs1, hinv₁.reg_f]
  have hsrc := partialArcs_step (hc_eq ▸ hinv₁.arcs) (by unfold reachMH; omega)
    (nonRetEdges_src adj ts v)
  refine ⟨reachBaseRegs_frame hb₁
      (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp),
    by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, ?_⟩
  simpa only [show adj.length + adj.length = 2 * adj.length by omega,
    show v + v = 2 * v by omega, Data.set_mem, Data.write_mem] using hsrc

/-- Inner loop invariant for Phase 3b (`emitGraphInnerBody`). -/
private structure GraphInnerInv (g v ansAddr fr : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (mem₀ : ℕ → ℕ) (x : ℕ) (d : Data 20) : Prop where
  base : ReachBaseRegs d g v ansAddr fr adj.length ts.length (edgeCount adj)
  reg_c : d.regs ReachReg.rC = x
  reg_b : d.regs ReachReg.rB = offAddr g adj.length ts.length + (x + 1)
  reg_a : d.regs ReachReg.rA = fwdOffset adj (x + 1)
  reg_f : d.regs ReachReg.rF = 2 * x + 1
  e_ge : fwdOffset adj x ≤ d.regs ReachReg.rD
  e_le : d.regs ReachReg.rD ≤ fwdOffset adj (x + 1)
  reg_e : d.regs ReachReg.rE = tgtAddr g adj.length ts.length + d.regs ReachReg.rD
  reg_p : d.regs ReachReg.rP =
    tailBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1 + d.regs ReachReg.rD)
  reg_q : d.regs ReachReg.rQ =
    headBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1 + d.regs ReachReg.rD)
  reg_s : d.regs ReachReg.rS =
    capBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1 + d.regs ReachReg.rD)
  arcs : PartialArcs d.mem mem₀ fr adj ts v (adj.length + 1 + d.regs ReachReg.rD)

/-- One step of `emitGraphInnerBody`. -/
private theorem emitGraphInnerBody_step {w g v ansAddr fr x : ℕ} {adj : List (List ℕ)}
    {ts : List ℕ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hg : HoldsGraph mem₀ g adj ts) (hv_adj : GraphValid adj ts) (hx : x < adj.length)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length))
    (hinv : GraphInnerInv g v ansAddr fr adj ts mem₀ x d)
    (hcond : (Cond.lt ReachReg.rD ReachReg.rA).Holds d) :
    ∃ z, ExecWithin w emitGraphInnerBody d z 11 ∧
      GraphInnerInv g v ansAddr fr adj ts mem₀ x z ∧
      fwdOffset adj (x + 1) - z.regs ReachReg.rD <
        fwdOffset adj (x + 1) - d.regs ReachReg.rD := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set e := d.regs ReachReg.rD with he_eq
  have he_lt : e < fwdOffset adj (x + 1) := by simpa only [Cond.holds_lt, hinv.reg_a] using hcond
  have he_m : e < m := lt_of_lt_of_le he_lt (fwdOffset_le_edgeCount adj (x + 1))
  have hbase := hinv.base
  have hf : ∀ z, z ≤ fr + reachScratchSize n m k → Fits w z := fun z hz => hfit.of_le hz
  have hmem_e : d.mem (tgtAddr g n k + e) = adj.flatten[e]'(by
      rw [length_flatten_eq_edgeCount]; exact he_m) := by
    have hlt_tail : tgtAddr g n k + e < tailBase fr n m k := by
      unfold graphSize at hg_le; unfold tgtAddr tailBase at *; omega
    rw [hinv.arcs.frame_lo _ hlt_tail]
    exact hg.targets e (by rw [length_flatten_eq_edgeCount]; exact he_m)
  have hy_lt : adj.flatten[e]'(by rw [length_flatten_eq_edgeCount]; exact he_m) < n := by
    have hmem_f : adj.flatten[e]'(by rw [length_flatten_eq_edgeCount]; exact he_m) ∈ adj.flatten :=
      List.getElem_mem _
    obtain ⟨row, hrow, hy⟩ := List.mem_flatten.mp hmem_f
    exact hv_adj.adj_lt row hrow _ hy
  have hstep := partialArcs_step hinv.arcs (by unfold reachMH; omega)
    (nonRetEdges_graph hx hinv.e_ge he_lt)
  have hf_2y : Fits w (adj.flatten[e]'(by rw [length_flatten_eq_edgeCount]; exact he_m) +
      adj.flatten[e]'(by rw [length_flatten_eq_edgeCount]; exact he_m)) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_k1 : Fits w (k + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_p : Fits w (tailBase fr n m k + (n + 1 + e) + 1) :=
    hf _ (by unfold tailBase reachScratchSize reachMH reachNH; omega)
  have hf_q : Fits w (headBase fr n m k + (n + 1 + e) + 1) :=
    hf _ (by unfold headBase reachScratchSize reachMH reachNH; omega)
  have hf_s : Fits w (capBase fr n m k + (n + 1 + e) + 1) :=
    hf _ (by unfold capBase reachScratchSize reachMH reachNH; omega)
  have hf_e1 : Fits w (tgtAddr g n k + e + 1) :=
    hf _ (by unfold graphSize at hg_le; unfold tgtAddr reachScratchSize reachMH reachNH; omega)
  have hf_d1 : Fits w (e + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  unfold emitGraphInnerBody; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_k, hbase.reg_one, hinv.reg_e, hinv.reg_f, hinv.reg_p, hinv.reg_q,
    hinv.reg_s, he_eq.symm, hmem_e]
  refine ⟨⟨reachBaseRegs_frame hbase
      (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp),
    by wram_simp; exact hinv.reg_c, by wram_simp; exact hinv.reg_b, by wram_simp; exact hinv.reg_a,
    by wram_simp; exact hinv.reg_f, by wram_simp; have := hinv.e_ge; omega, by wram_simp; omega,
    by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, ?_⟩,
    by wram_simp; omega⟩
  wram_simp
  have hidx_eq : n + 1 + (e + 1) = (n + 1 + e) + 1 := by omega
  rw [hidx_eq]
  have h2y : adj.flatten[e]'(by rw [length_flatten_eq_edgeCount]; exact he_m) +
      adj.flatten[e]'(by rw [length_flatten_eq_edgeCount]; exact he_m) =
      2 * adj.flatten[e]'(by rw [length_flatten_eq_edgeCount]; exact he_m) := by omega
  dsimp only [n, k, m] at hmem_e hstep ⊢
  simpa only [hmem_e, h2y, he_eq.symm, Data.set_mem, Data.write_mem] using hstep

/-- Outer loop invariant for Phase 3b (`emitGraphOuterBody`). -/
private structure GraphOuterInv (g v ansAddr fr : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (mem₀ : ℕ → ℕ) (d : Data 20) : Prop where
  base : ReachBaseRegs d g v ansAddr fr adj.length ts.length (edgeCount adj)
  x_le : d.regs ReachReg.rC ≤ adj.length
  reg_b : d.regs ReachReg.rB = offAddr g adj.length ts.length + d.regs ReachReg.rC
  reg_d : d.regs ReachReg.rD = fwdOffset adj (d.regs ReachReg.rC)
  reg_e : d.regs ReachReg.rE = tgtAddr g adj.length ts.length + fwdOffset adj (d.regs ReachReg.rC)
  reg_p : d.regs ReachReg.rP = tailBase fr adj.length (edgeCount adj) ts.length +
    (adj.length + 1 + fwdOffset adj (d.regs ReachReg.rC))
  reg_q : d.regs ReachReg.rQ = headBase fr adj.length (edgeCount adj) ts.length +
    (adj.length + 1 + fwdOffset adj (d.regs ReachReg.rC))
  reg_s : d.regs ReachReg.rS = capBase fr adj.length (edgeCount adj) ts.length +
    (adj.length + 1 + fwdOffset adj (d.regs ReachReg.rC))
  arcs : PartialArcs d.mem mem₀ fr adj ts v (adj.length + 1 + fwdOffset adj (d.regs ReachReg.rC))

/-- Initial `GraphInnerInv` after the outer-body preamble before the inner loop. -/
private theorem graphInnerInv_init {g v ansAddr fr x : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {mem₀ : ℕ → ℕ} {d d₁ : Data 20}
    (hinv : GraphOuterInv g v ansAddr fr adj ts mem₀ d) (hx_eq : d.regs ReachReg.rC = x)
    (hdeg_le : fwdOffset adj x ≤ fwdOffset adj (x + 1))
    (hd₁ : d₁ = ((((d.set ReachReg.rB (offAddr g adj.length ts.length + x + 1)).set
      ReachReg.rA (fwdOffset adj (x + 1))).set ReachReg.rF (x + x)).set
      ReachReg.rF (x + x + 1))) :
    GraphInnerInv g v ansAddr fr adj ts mem₀ x d₁ := by
  rw [hd₁]
  exact
    { base := reachBaseRegs_frame hinv.base
        (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp)
      reg_c := by wram_simp; exact hx_eq
      reg_b := by wram_simp; omega
      reg_a := by wram_simp
      reg_f := by wram_simp; omega
      e_ge := by wram_simp; rw [hinv.reg_d, hx_eq]
      e_le := by wram_simp; rw [hinv.reg_d, hx_eq]; exact hdeg_le
      reg_e := by wram_simp; rw [hinv.reg_d, hx_eq]; exact hx_eq ▸ hinv.reg_e
      reg_p := by wram_simp; rw [hinv.reg_d, hx_eq]; exact hx_eq ▸ hinv.reg_p
      reg_q := by wram_simp; rw [hinv.reg_d, hx_eq]; exact hx_eq ▸ hinv.reg_q
      reg_s := by wram_simp; rw [hinv.reg_d, hx_eq]; exact hx_eq ▸ hinv.reg_s
      arcs := by wram_simp; rw [hinv.reg_d, hx_eq]; exact hx_eq ▸ hinv.arcs }

/-- Re-establish `GraphOuterInv` after the inner loop completes and `rC` becomes `x + 1`. -/
private theorem graphOuterInv_of_inner {g v ansAddr fr x : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {mem₀ : ℕ → ℕ} {y₁ : Data 20} (hx : x < adj.length)
    (hinv₁ : GraphInnerInv g v ansAddr fr adj ts mem₀ x y₁)
    (hd_eq : y₁.regs ReachReg.rD = fwdOffset adj (x + 1)) :
    GraphOuterInv g v ansAddr fr adj ts mem₀ (y₁.set ReachReg.rC (x + 1)) :=
  { base := reachBaseRegs_frame hinv₁.base
      (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp)
    x_le := by wram_simp; omega
    reg_b := by wram_simp; exact hinv₁.reg_b
    reg_d := by wram_simp; exact hd_eq
    reg_e := by wram_simp; rw [hinv₁.reg_e, hd_eq]
    reg_p := by wram_simp; rw [hinv₁.reg_p, hd_eq]
    reg_q := by wram_simp; rw [hinv₁.reg_q, hd_eq]
    reg_s := by wram_simp; rw [hinv₁.reg_s, hd_eq]
    arcs := by wram_simp; rw [← hd_eq]; exact hinv₁.arcs }

/-- One outer iteration of `emitGraphOuterBody` with exact amortized cost. -/
private theorem emitGraphOuterBody_step {w g v ansAddr fr : ℕ} {adj : List (List ℕ)}
    {ts : List ℕ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hg : HoldsGraph mem₀ g adj ts) (hv_adj : GraphValid adj ts)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length))
    (hinv : GraphOuterInv g v ansAddr fr adj ts mem₀ d)
    (hcond : (Cond.lt ReachReg.rC ReachReg.rN).Holds d) :
    ∃ z t, ExecWithin w emitGraphOuterBody d z t ∧
      GraphOuterInv g v ansAddr fr adj ts mem₀ z ∧
      t + 2 + (9 * (adj.length - z.regs ReachReg.rC) +
        13 * (edgeCount adj - fwdOffset adj (z.regs ReachReg.rC))) ≤
      9 * (adj.length - d.regs ReachReg.rC) +
        13 * (edgeCount adj - fwdOffset adj (d.regs ReachReg.rC)) := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set x := d.regs ReachReg.rC with hx_eq
  have hx : x < n := by simpa only [Cond.holds_lt, hinv.base.reg_n] using hcond
  have hbase := hinv.base
  have hf : ∀ z, z ≤ fr + reachScratchSize n m k → Fits w z := fun z hz => hfit.of_le hz
  have hoff_mem : d.mem (offAddr g n k + x + 1) = fwdOffset adj (x + 1) := by
    have hlt_tail : offAddr g n k + x + 1 < tailBase fr n m k := by
      unfold graphSize at hg_le; unfold offAddr tailBase at *; omega
    rw [hinv.arcs.frame_lo _ hlt_tail,
      show offAddr g n k + x + 1 = offAddr g n k + (x + 1) by omega]
    exact hg.offsets (x + 1) (by omega)
  have hdeg_le : fwdOffset adj x ≤ fwdOffset adj (x + 1) := fwdOffset_mono adj (by omega)
  have hoff_le_m : fwdOffset adj (x + 1) ≤ m := fwdOffset_le_edgeCount adj (x + 1)
  have hf_b1 : Fits w (offAddr g n k + x + 1) :=
    hf _ (by unfold graphSize at hg_le; unfold offAddr reachScratchSize reachMH reachNH; omega)
  have hf_2x : Fits w (x + x) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_2x1 : Fits w (x + x + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_x1 : Fits w (x + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hstep_cost : ∃ z, ExecWithin w emitGraphOuterBody d z
      (13 * (fwdOffset adj (x + 1) - fwdOffset adj x) + 7) ∧
      GraphOuterInv g v ansAddr fr adj ts mem₀ z ∧ z.regs ReachReg.rC = x + 1 := by
    unfold emitGraphOuterBody
    refine WP.exists_execWithin ?_
    wram_exec [hbase.reg_one, hinv.reg_b, hx_eq.symm, hoff_mem]
    refine WP.name fun d₁ hd₁ => ?_
    have hin0 : GraphInnerInv g v ansAddr fr adj ts mem₀ x d₁ :=
      graphInnerInv_init hinv hx_eq.symm hdeg_le (by rw [hd₁, hoff_mem])
    obtain ⟨y₁, hy₁, hinv₁, hdone⟩ := ExecWithin.loop_invariant
      (GraphInnerInv g v ansAddr fr adj ts mem₀ x)
      (fun z => fwdOffset adj (x + 1) - z.regs ReachReg.rD)
      (fun z hz hc => emitGraphInnerBody_step hg hv_adj hx hg_le hfit hz hc) hin0
    have hd_eq : y₁.regs ReachReg.rD = fwdOffset adj (x + 1) := by
      simp only [Cond.holds_lt, hinv₁.reg_a, not_lt] at hdone
      have := hinv₁.e_le; omega
    have hb₁ := hinv₁.base
    refine WP.of_execWithin hy₁ ?_
    wram_exec [hinv₁.reg_c, hb₁.reg_one]
    exact ⟨by rw [hd₁]; wram_simp; rw [hinv.reg_d, ← hx_eq]; omega,
      graphOuterInv_of_inner hx hinv₁ hd_eq, by wram_simp⟩
  obtain ⟨z, hz, hinv_z, hzc⟩ := hstep_cost
  refine ⟨z, 13 * (fwdOffset adj (x + 1) - fwdOffset adj x) + 7, hz, hinv_z, ?_⟩
  rw [hzc]; omega

/-- Specification of Phase 3b (`emitGraphArcsCode`). -/
private theorem emitGraphArcsCode_spec {w g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {mem₀ : ℕ → ℕ} {x : Data 20}
    (hg : HoldsGraph mem₀ g adj ts) (hv_adj : GraphValid adj ts)
    (hbase : ReachBaseRegs x g v ansAddr fr adj.length ts.length (edgeCount adj))
    (hrP : x.regs ReachReg.rP = tailBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1))
    (hrQ : x.regs ReachReg.rQ = headBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1))
    (hrS : x.regs ReachReg.rS = capBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1))
    (harcs : PartialArcs x.mem mem₀ fr adj ts v (adj.length + 1))
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length)) :
    ∃ y, ExecWithin w emitGraphArcsCode x y (9 * adj.length + 13 * edgeCount adj + 10) ∧
      ReachBaseRegs y g v ansAddr fr adj.length ts.length (edgeCount adj) ∧
      y.regs ReachReg.rP =
        tailBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1 + edgeCount adj) ∧
      y.regs ReachReg.rQ =
        headBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1 + edgeCount adj) ∧
      y.regs ReachReg.rS =
        capBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1 + edgeCount adj) ∧
      PartialArcs y.mem mem₀ fr adj ts v (adj.length + 1 + edgeCount adj) := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  have hf : ∀ z, z ≤ fr + reachScratchSize n m k → Fits w z := fun z hz => hfit.of_le hz
  have hf3 : Fits w 3 := hf 3 (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_g3 : Fits w (g + 3) :=
    hf _ (by unfold graphSize at hg_le; unfold reachScratchSize reachMH reachNH; omega)
  have hf_g3k : Fits w (g + 3 + k) :=
    hf _ (by unfold graphSize at hg_le; unfold reachScratchSize reachMH reachNH; omega)
  have hf_g3kn : Fits w (g + 3 + k + n) :=
    hf _ (by unfold graphSize at hg_le; unfold reachScratchSize reachMH reachNH; omega)
  have hf_g3knn : Fits w (g + 3 + k + n + n) :=
    hf _ (by unfold graphSize at hg_le; unfold reachScratchSize reachMH reachNH; omega)
  have hf_tgt : Fits w (g + 3 + k + n + n + 1) :=
    hf _ (by unfold graphSize at hg_le; unfold reachScratchSize reachMH reachNH; omega)
  unfold emitGraphArcsCode
  refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_g, hbase.reg_k, hbase.reg_n, hbase.reg_one]
  refine WP.name fun d hd => ?_
  have hinv0 : GraphOuterInv g v ansAddr fr adj ts mem₀ d := by
    rw [hd]
    exact
      { base := ⟨by wram_simp; exact hbase.reg_g, by wram_simp; exact hbase.reg_v,
          by wram_simp; exact hbase.reg_ans, by wram_simp; exact hbase.reg_fr,
          by wram_simp; exact hbase.reg_n, by wram_simp; exact hbase.reg_k,
          by wram_simp; exact hbase.reg_m, by wram_simp; exact hbase.reg_mh,
          by wram_simp; exact hbase.reg_nh, by wram_simp; exact hbase.reg_one⟩
        x_le := by wram_simp; exact Nat.zero_le _
        reg_b := by wram_simp; unfold offAddr; omega
        reg_d := by wram_simp; rw [fwdOffset_zero]
        reg_e := by wram_simp; rw [fwdOffset_zero]; unfold tgtAddr; omega
        reg_p := by wram_simp; rw [fwdOffset_zero, hrP]
        reg_q := by wram_simp; rw [fwdOffset_zero, hrQ]
        reg_s := by wram_simp; rw [fwdOffset_zero, hrS]
        arcs := by wram_simp; rw [fwdOffset_zero, Nat.add_zero]; exact harcs }
  obtain ⟨y, hy, hinv_y, hdone⟩ := ExecWithin.loop_potential
    (GraphOuterInv g v ansAddr fr adj ts mem₀)
    (fun z => 9 * (n - z.regs ReachReg.rC) + 13 * (m - fwdOffset adj (z.regs ReachReg.rC)))
    (fun z hz hc => emitGraphOuterBody_step hg hv_adj hg_le hfit hz hc) hinv0
  have hc_eq : y.regs ReachReg.rC = n := by
    simp only [Cond.holds_lt, hinv_y.base.reg_n, not_lt] at hdone
    have := hinv_y.x_le; omega
  refine WP.of_execWithin hy ?_
  refine ⟨by rw [hd]; wram_simp; rw [fwdOffset_zero]; omega, hinv_y.base,
    by rw [hinv_y.reg_p, hc_eq, fwdOffset_length],
    by rw [hinv_y.reg_q, hc_eq, fwdOffset_length],
    by rw [hinv_y.reg_s, hc_eq, fwdOffset_length],
    by have h := hinv_y.arcs; rw [hc_eq, fwdOffset_length] at h; exact h⟩

/-- Invariant for Phase 3c (`emitTermArcsBody`). -/
private structure TermArcInv (g v ansAddr fr : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (mem₀ : ℕ → ℕ) (d : Data 20) : Prop where
  base : ReachBaseRegs d g v ansAddr fr adj.length ts.length (edgeCount adj)
  i_le : d.regs ReachReg.rC ≤ ts.length
  reg_b : d.regs ReachReg.rB = termAddr g + d.regs ReachReg.rC
  reg_a : d.regs ReachReg.rA = 2 * adj.length + 1
  reg_f : d.regs ReachReg.rF = ts.length + 1
  reg_p : d.regs ReachReg.rP = tailBase fr adj.length (edgeCount adj) ts.length +
    (adj.length + 1 + edgeCount adj + d.regs ReachReg.rC)
  reg_q : d.regs ReachReg.rQ = headBase fr adj.length (edgeCount adj) ts.length +
    (adj.length + 1 + edgeCount adj + d.regs ReachReg.rC)
  reg_s : d.regs ReachReg.rS = capBase fr adj.length (edgeCount adj) ts.length +
    (adj.length + 1 + edgeCount adj + d.regs ReachReg.rC)
  arcs : PartialArcs d.mem mem₀ fr adj ts v (adj.length + 1 + edgeCount adj + d.regs ReachReg.rC)

/-- One step of `emitTermArcsBody`. -/
private theorem emitTermArcsBody_step {w g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {mem₀ : ℕ → ℕ} {d : Data 20}
    (hg : HoldsGraph mem₀ g adj ts) (hv_adj : GraphValid adj ts)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length))
    (hinv : TermArcInv g v ansAddr fr adj ts mem₀ d)
    (hcond : (Cond.lt ReachReg.rC ReachReg.rK).Holds d) :
    ∃ z, ExecWithin w emitTermArcsBody d z 11 ∧
      TermArcInv g v ansAddr fr adj ts mem₀ z ∧
      ts.length - z.regs ReachReg.rC < ts.length - d.regs ReachReg.rC := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set i := d.regs ReachReg.rC with hi_eq
  have hi : i < k := by simpa only [Cond.holds_lt, hinv.base.reg_k] using hcond
  have hbase := hinv.base
  have hf : ∀ z, z ≤ fr + reachScratchSize n m k → Fits w z := fun z hz => hfit.of_le hz
  have hmem_t : d.mem (termAddr g + i) = ts[i] := by
    have hlt_tail : termAddr g + i < tailBase fr n m k := by
      unfold graphSize at hg_le; unfold termAddr tailBase at *; omega
    rw [hinv.arcs.frame_lo _ hlt_tail]
    exact hg.terms i hi
  have ht_lt : ts[i] < n := hv_adj.terminals_lt ts[i] (List.getElem_mem hi)
  have hstep := partialArcs_step hinv.arcs (by unfold reachMH; omega) (nonRetEdges_term hi)
  have hf_2t : Fits w (ts[i] + ts[i]) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_2t1 : Fits w (ts[i] + ts[i] + 1) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_p : Fits w (tailBase fr n m k + (n + 1 + m + i) + 1) :=
    hf _ (by unfold tailBase reachScratchSize reachMH reachNH; omega)
  have hf_q : Fits w (headBase fr n m k + (n + 1 + m + i) + 1) :=
    hf _ (by unfold headBase reachScratchSize reachMH reachNH; omega)
  have hf_s : Fits w (capBase fr n m k + (n + 1 + m + i) + 1) :=
    hf _ (by unfold capBase reachScratchSize reachMH reachNH; omega)
  have hf_b1 : Fits w (termAddr g + i + 1) :=
    hf _ (by unfold graphSize at hg_le; unfold termAddr reachScratchSize reachMH reachNH; omega)
  have hf_i1 : Fits w (i + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  unfold emitTermArcsBody
  refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_one, hinv.reg_b, hinv.reg_a, hinv.reg_f, hinv.reg_p, hinv.reg_q,
    hinv.reg_s, hi_eq.symm, hmem_t]
  refine ⟨?_, by wram_simp; omega⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
  · exact hbase.reg_g
  · exact hbase.reg_v
  · exact hbase.reg_ans
  · exact hbase.reg_fr
  · exact hbase.reg_n
  · exact hbase.reg_k
  · exact hbase.reg_m
  · exact hbase.reg_mh
  · exact hbase.reg_nh
  · exact hbase.reg_one
  · omega
  · omega
  · exact hinv.reg_a
  · exact hinv.reg_f
  · omega
  · omega
  · omega
  · have hidx_eq : n + 1 + m + (i + 1) = (n + 1 + m + i) + 1 := by omega
    rw [hidx_eq]
    simpa only [show ts[i] + ts[i] = 2 * ts[i] by omega, Data.set_mem, Data.write_mem] using hstep

/-- Specification of Phase 3c (`emitTermArcsCode`). -/
private theorem emitTermArcsCode_spec {w g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {mem₀ : ℕ → ℕ} {x : Data 20}
    (hg : HoldsGraph mem₀ g adj ts) (hv_adj : GraphValid adj ts)
    (hbase : ReachBaseRegs x g v ansAddr fr adj.length ts.length (edgeCount adj))
    (hrP : x.regs ReachReg.rP =
      tailBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1 + edgeCount adj))
    (hrQ : x.regs ReachReg.rQ =
      headBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1 + edgeCount adj))
    (hrS : x.regs ReachReg.rS =
      capBase fr adj.length (edgeCount adj) ts.length + (adj.length + 1 + edgeCount adj))
    (harcs : PartialArcs x.mem mem₀ fr adj ts v (adj.length + 1 + edgeCount adj))
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length)) :
    ∃ y, ExecWithin w emitTermArcsCode x y (13 * ts.length + 8) ∧
      ReachBaseRegs y g v ansAddr fr adj.length ts.length (edgeCount adj) ∧
      PartialArcs y.mem mem₀ fr adj ts v (reachMH adj.length (edgeCount adj) ts.length) := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  have hf : ∀ z, z ≤ fr + reachScratchSize n m k → Fits w z := fun z hz => hfit.of_le hz
  have hf3 : Fits w 3 := hf 3 (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_g3 : Fits w (g + 3) :=
    hf _ (by unfold graphSize at hg_le; unfold reachScratchSize reachMH reachNH; omega)
  have hf_2n : Fits w (n + n) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_2n1 : Fits w (n + n + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_k1 : Fits w (k + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  unfold emitTermArcsCode
  refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_g, hbase.reg_n, hbase.reg_k, hbase.reg_one]
  refine WP.name fun d hd => ?_
  have hinv0 : TermArcInv g v ansAddr fr adj ts mem₀ d := by
    rw [hd]
    exact
      { base := ⟨by wram_simp; exact hbase.reg_g, by wram_simp; exact hbase.reg_v,
          by wram_simp; exact hbase.reg_ans, by wram_simp; exact hbase.reg_fr,
          by wram_simp; exact hbase.reg_n, by wram_simp; exact hbase.reg_k,
          by wram_simp; exact hbase.reg_m, by wram_simp; exact hbase.reg_mh,
          by wram_simp; exact hbase.reg_nh, by wram_simp; exact hbase.reg_one⟩
        i_le := by wram_simp; exact Nat.zero_le _
        reg_b := by wram_simp; unfold termAddr; omega
        reg_a := by wram_simp; omega
        reg_f := by wram_simp; rfl
        reg_p := by wram_simp; rw [hrP]
        reg_q := by wram_simp; rw [hrQ]
        reg_s := by wram_simp; rw [hrS]
        arcs := by wram_simp; rw [Nat.add_zero]; exact harcs }
  obtain ⟨y, hy, hinv_y, hdone⟩ := ExecWithin.loop_invariant
    (TermArcInv g v ansAddr fr adj ts mem₀)
    (fun z => k - z.regs ReachReg.rC)
    (fun z hz hc => emitTermArcsBody_step hg hv_adj hg_le hfit hz hc) hinv0
  have hc_eq : y.regs ReachReg.rC = k := by
    simp only [Cond.holds_lt, hinv_y.base.reg_k, not_lt] at hdone
    have := hinv_y.i_le; omega
  refine WP.of_execWithin hy ?_
  refine ⟨by rw [hd]; wram_simp; omega, hinv_y.base, ?_⟩
  have h := hinv_y.arcs; rw [hc_eq] at h; exact h

/-! ## Combined decode + emit routine -/

/-- Combined Phases 1–3: initialize base registers, decode flows, and emit all `M_H` non-return
arcs. -/
@[expose] def decodeAndEmitCode : Code Basis.standard 20 :=
  .seq initReachRegsCode (.seq decodeFlowsCode emitArcsCode)

/-- `decodeAndEmitCode` uses no `rand` instruction. -/
theorem isRandFree_decodeAndEmitCode : decodeAndEmitCode.IsRandFree :=
  ⟨isRandFree_initReachRegsCode, isRandFree_decodeFlowsCode, isRandFree_emitArcsCode⟩

/-- Postcondition of `decodeAndEmitCode`: witnesses an integral minimum-cost flow `f` whose
non-return arcs and flow values are written at the frontier, preserving memory below `fr` and
leaving memory at or above `revDegBase` equal to `0`. -/
structure DecodeAndEmitPost (g v ansAddr fr : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (f : Fin (essentialFlowInstance adj ts v).m → ℤ) (x y : Data 20) : Prop where
  /-- `f` is an integral minimum-cost flow of `essentialFlowInstance adj ts v`. -/
  isMinCost : (essentialFlowInstance adj ts v).IsMinCostFlow (fun j => (f j : ℝ))
  /-- Base registers hold the reachability layout parameters. -/
  base_regs : ReachBaseRegs y g v ansAddr fr adj.length ts.length (edgeCount adj)
  /-- Memory holds all `M_H` non-return arcs. -/
  holds_arcs : HoldsNonRetArcs y.mem fr adj.length (edgeCount adj) ts.length (nonRetEdges adj ts v)
  /-- Memory holds all `M_H` decoded non-return flow values. -/
  holds_flows : HoldsNonRetFlows y.mem fr adj.length (edgeCount adj) ts.length
    ((List.finRange (essentialFlowInstance adj ts v).m).map f)
  /-- Every memory cell strictly below `fr` is unchanged. -/
  frame_below : ∀ a, a < fr → y.mem a = x.mem a
  /-- Every memory cell at or above `revDegBase` is `0`. -/
  zero_above : ∀ a, revDegBase fr adj.length (edgeCount adj) ts.length ≤ a → y.mem a = 0

/-- Specification of `decodeAndEmitCode`: from `HoldsGraph` and a correct answer `out` for
`essentialFlowInstance adj ts v`, decodes an integral minimum-cost flow `f` and writes all `M_H`
non-return arcs and flow values at the frontier in `O(n + m + k)` instructions. -/
theorem decodeAndEmitCode_spec {w g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 20} (hg : HoldsGraph x.mem g adj ts) (hv_adj : GraphValid adj ts)
    (hv : v < adj.length)
    (hrG : x.regs ReachReg.rG = g) (hrV : x.regs ReachReg.rV = v)
    (hrAns : x.regs ReachReg.rAns = ansAddr) (hrFr : x.regs ReachReg.rFr = fr)
    (hcorr : (essentialFlowInstance adj ts v).IsCorrectAnswer (outputList x.mem ansAddr))
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hans_end : ansAddr + 1 + (outputList x.mem ansAddr).length ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length)) :
    ∃ (y : Data 20) (f : Fin (essentialFlowInstance adj ts v).m → ℤ),
      ExecWithin w decodeAndEmitCode x y
        (37 * adj.length + 27 * edgeCount adj + 27 * ts.length + 65) ∧
      DecodeAndEmitPost g v ansAddr fr adj ts f x y := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  obtain ⟨f, hf_min, hout⟩ := essentialFlowInstance_answer_exists_minCostFlow hcorr
  obtain ⟨x₁, h1, hb₁, hm₁⟩ := initReachRegsCode_spec hg hrG hrV hrAns hrFr hg_le hfit
  have hx₁_out : outputList x₁.mem ansAddr = outputList x.mem ansAddr := by rw [hm₁]
  obtain ⟨x₂, h2, ⟨hb₂, hflows₂, hframe₂, hzero₂⟩⟩ :=
    decodeFlowsCode_spec hb₁ hf_min.left (hx₁_out.trans hout) (by rw [hx₁_out]; exact hans_end)
      (by rw [hm₁]; exact hzero) hfit
  have hg₂ : HoldsGraph x₂.mem g adj ts :=
    hg.frame fun a _ ha => (hframe₂ a (by dsimp only [n, k, m] at hg_le; omega)).trans (by rw [hm₁])
  obtain ⟨x₃, h3, hb₃, hrP₃, hrQ₃, hrS₃, harcs₃⟩ := emitSplitSrcCode_spec hv hb₂
    (fun a ha => hzero₂ a (by unfold tailBase revDegBase at *; omega)) hfit
  obtain ⟨x₄, h4, hb₄, hrP₄, hrQ₄, hrS₄, harcs₄⟩ :=
    emitGraphArcsCode_spec hg₂ hv_adj hb₃ hrP₃ hrQ₃ hrS₃ harcs₃ hg_le hfit
  obtain ⟨y, h5, hb₅, harcs₅⟩ :=
    emitTermArcsCode_spec hg₂ hv_adj hb₄ hrP₄ hrQ₄ hrS₄ harcs₄ hg_le hfit
  have hval := essentialFlowInstance_isValid hv_adj.adj_lt hv_adj.terminals_lt hv
  have hlen_nr := length_nonRetEdges adj ts v
  have hflows_y : HoldsNonRetFlows y.mem fr n m k
      ((List.finRange (essentialFlowInstance adj ts v).m).map f) :=
    ⟨hflows₂.len_ge, fun j hj => by
      have hlt : flowBase fr + j < tailBase fr n m k := by unfold flowBase tailBase; omega
      rw [harcs₅.frame_lo _ hlt]
      exact hflows₂.flow_eq j hj⟩
  have harcs_y : HoldsNonRetArcs y.mem fr n m k (nonRetEdges adj ts v) :=
    ⟨hlen_nr,
      fun j hj => harcs₅.tail_eq j (by omega),
      fun j hj => harcs₅.head_eq j (by omega),
      fun j hj => harcs₅.cap_eq j (by omega),
      fun j hj => hval.left _ (List.dropLast_subset _ (List.getElem_mem hj))⟩
  have hex : ExecWithin w decodeAndEmitCode x y (37 * n + 27 * m + 27 * k + 65) :=
    (h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono (by dsimp only [n, k, m]; unfold reachMH; omega)
  refine ⟨y, f, hex, ⟨hf_min, hb₅, harcs_y, hflows_y, ?_, harcs₅.zero_hi⟩⟩
  intro a ha
  have hlt : a < tailBase fr n m k := by unfold tailBase; omega
  rw [harcs₅.frame_lo a hlt, hframe₂ a ha, hm₁]

end Papers.arxiv_2608_30945.RAM

end
