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
public import Papers.arxiv_2608_30945.RAM.Essential.Layout
public import Papers.arxiv_2608_30945.RAM.Essential.ReachDecode
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Papers.arxiv_2608_30945.RAM.Essential.ReachArcs
import Papers.arxiv_2608_30945.RAM.Essential.ReachBFS
import Papers.arxiv_2608_30945.RAM.Essential.ReachCSR

/-!
# Residual reachability and essential-terminal extraction on the word RAM

Combines the four phases of the post-flow pass for Proposition 3.2:
1. `decodeAndEmitCode` (`ReachArcs.lean`): decode the integral flow and emit all non-return arcs.
2. `buildRevCSRCode` (`ReachCSR.lean`): build the reverse-residual CSR adjacency structure.
3. `bfsRevCSRCode` (`ReachBFS.lean`): run backward BFS from `s_out = 2 * n + 1`.
4. `filterEssentialCode` (this file): scan `ts`, keep each terminal `t` with `reach[2*t + 1] = 1`
   and `reach[2*t] = 0`, write the resulting length-prefixed list at `outListBase fr n m k`, and
   advance the frontier.

## Main definitions

* `reachEssentialCode`: the combined `O(n + m + k)` routine.
* `ReachPost`: the postcondition structure linking the output list to `essentialTerminalsOfFlow`
  for an integral minimum-cost flow of `essentialFlowInstance adj ts v`.

## Main results

* `isRandFree_reachEssentialCode`: `reachEssentialCode` uses no `rand` instruction.
* `reachEssentialCode_spec`: correctness, frame, zero-tail, and `O(n + m + k)` running time.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM MinCostFlow

/-! ## Phase 4: filter essential terminals to the frontier -/

/-- One iteration of the terminal-filtering loop: inspect `t = ts[i]`, append `t` to the output
list when `reach[2*t] = 0` and `reach[2*t + 1] = 1`, and advance pointers. -/
private def filterTermBody : Code Basis.standard 20 :=
  ram[
    ReachReg.rE ← *ReachReg.rA;
    ReachReg.rF ← ReachReg.rE + ReachReg.rE;
    ReachReg.rF ← ReachReg.rP + ReachReg.rF;
    ReachReg.rQ ← *ReachReg.rF;
    ReachReg.rF ← ReachReg.rF + ReachReg.rOne;
    ReachReg.rS ← *ReachReg.rF;
    ReachReg.rF ← #0;
    if ReachReg.rQ = ReachReg.rF then [
      if ReachReg.rS = ReachReg.rOne then [
        *ReachReg.rB ← ReachReg.rE;
        ReachReg.rB ← ReachReg.rB + ReachReg.rOne;
        ReachReg.rD ← ReachReg.rD + ReachReg.rOne
      ] else [
        ReachReg.rF ← ReachReg.rF
      ]
    ] else [
      ReachReg.rF ← ReachReg.rF
    ];
    ReachReg.rA ← ReachReg.rA + ReachReg.rOne;
    ReachReg.rC ← ReachReg.rC + ReachReg.rOne
  ]

/-- Phase 4 code: scan `ts[0 .. k - 1]`, emit every terminal with `reach[2*t] = 0` and
`reach[2*t + 1] = 1` as a length-prefixed list at `outListBase fr n m k`, and set `rFr` past the
list. -/
private def filterEssentialCode : Code Basis.standard 20 :=
  .seq
    ram[
      ReachReg.rP ← ReachReg.rFr + ReachReg.rMH;
      ReachReg.rP ← ReachReg.rP + ReachReg.rMH;
      ReachReg.rP ← ReachReg.rP + ReachReg.rMH;
      ReachReg.rP ← ReachReg.rP + ReachReg.rMH;
      ReachReg.rP ← ReachReg.rP + ReachReg.rMH;
      ReachReg.rP ← ReachReg.rP + ReachReg.rMH;
      ReachReg.rP ← ReachReg.rP + ReachReg.rNH;
      ReachReg.rP ← ReachReg.rP + ReachReg.rNH;
      ReachReg.rP ← ReachReg.rP + ReachReg.rNH;
      ReachReg.rP ← ReachReg.rP + ReachReg.rOne;
      ReachReg.rOut ← ReachReg.rP + ReachReg.rNH;
      ReachReg.rOut ← ReachReg.rOut + ReachReg.rNH;
      ReachReg.rA ← #3;
      ReachReg.rA ← ReachReg.rG + ReachReg.rA;
      ReachReg.rB ← ReachReg.rOut + ReachReg.rOne;
      ReachReg.rC ← #0;
      ReachReg.rD ← #0
    ]
    (.seq (.loop (.lt ReachReg.rC ReachReg.rK) filterTermBody)
      ram[
        *ReachReg.rOut ← ReachReg.rD;
        ReachReg.rFr ← ReachReg.rB
      ])

/-- Loop invariant for `filterTermBody`. -/
private structure FilterInv (g v ansAddr fr n k m : ℕ) (ts : List ℕ) (mem₀ : ℕ → ℕ)
    (pred : ℕ → Bool) (d : Data 20) : Prop where
  base : ReachBaseRegs d g v ansAddr fr n k m
  i_le : d.regs ReachReg.rC ≤ k
  reg_p : d.regs ReachReg.rP = reachArrBase fr n m k
  reg_out : d.regs ReachReg.rOut = outListBase fr n m k
  reg_a : d.regs ReachReg.rA = termAddr g + d.regs ReachReg.rC
  reg_d : d.regs ReachReg.rD = ((ts.take (d.regs ReachReg.rC)).filter pred).length
  reg_b : d.regs ReachReg.rB = outListBase fr n m k + 1 + d.regs ReachReg.rD
  out_vals : ∀ j (hj : j < ((ts.take (d.regs ReachReg.rC)).filter pred).length),
    d.mem (outListBase fr n m k + 1 + j) = ((ts.take (d.regs ReachReg.rC)).filter pred)[j]
  frame_lo : ∀ a, a < outListBase fr n m k → d.mem a = mem₀ a
  zero_hi : ∀ a, d.regs ReachReg.rB ≤ a → d.mem a = 0

/-- Helper: appending a terminal that satisfies `pred` extends `(ts.take i).filter pred`. -/
private theorem filter_take_succ_true {ts : List ℕ} {pred : ℕ → Bool} {i : ℕ}
    (hi : i < ts.length) (hp : pred ts[i] = true) :
    (ts.take (i + 1)).filter pred = (ts.take i).filter pred ++ [ts[i]] := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.filter_cons, hp,
    List.filter_nil]
  simp only [↓reduceIte]

/-- Helper: skipping a terminal that fails `pred` leaves `(ts.take i).filter pred` unchanged. -/
private theorem filter_take_succ_false {ts : List ℕ} {pred : ℕ → Bool} {i : ℕ}
    (hi : i < ts.length) (hp : pred ts[i] = false) :
    (ts.take (i + 1)).filter pred = (ts.take i).filter pred := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.filter_cons, hp,
    List.filter_nil]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- Helper: preserving `FilterInv` when the current terminal is not appended. -/
private theorem filterInv_skip {g v ansAddr fr n m : ℕ} {ts : List ℕ} {mem₀ : ℕ → ℕ}
    {pred : ℕ → Bool} {d : Data 20} {i : ℕ}
    (hinv : FilterInv g v ansAddr fr n ts.length m ts mem₀ pred d)
    (hi_eq : d.regs ReachReg.rC = i) (hi : i < ts.length) (hp : pred ts[i] = false)
    {z : Data 20} (hmem : z.mem = d.mem)
    (hbase_z : ReachBaseRegs z g v ansAddr fr n ts.length m)
    (hrP : z.regs ReachReg.rP = reachArrBase fr n m ts.length)
    (hrOut : z.regs ReachReg.rOut = outListBase fr n m ts.length)
    (hrA : z.regs ReachReg.rA = termAddr g + i + 1)
    (hrC : z.regs ReachReg.rC = i + 1)
    (hrD : z.regs ReachReg.rD = d.regs ReachReg.rD)
    (hrB : z.regs ReachReg.rB = d.regs ReachReg.rB) :
    FilterInv g v ansAddr fr n ts.length m ts mem₀ pred z := by
  have hfilt := filter_take_succ_false hi hp
  exact
    { base := hbase_z
      i_le := by rw [hrC]; omega
      reg_p := hrP
      reg_out := hrOut
      reg_a := by rw [hrA, hrC]; omega
      reg_d := by rw [hrD, hrC, hfilt, ← hi_eq]; exact hinv.reg_d
      reg_b := by rw [hrB, hrD]; exact hinv.reg_b
      out_vals := fun j hj => by
        rw [hmem]
        have hj' : j < ((ts.take (d.regs ReachReg.rC)).filter pred).length := by
          rw [hi_eq]; rwa [hrC, hfilt] at hj
        have hget := hinv.out_vals j hj'
        simpa only [hrC, hfilt, hi_eq] using hget
      frame_lo := fun a ha => by rw [hmem]; exact hinv.frame_lo a ha
      zero_hi := fun a ha => by rw [hmem]; exact hinv.zero_hi a (by rw [← hrB]; exact ha) }

/-- Advancing `FilterInv` when `pred ts[i] = true` and `ts[i]` is appended to the output buffer. -/
private theorem filterInv_take {g v ansAddr fr n k m i cnt : ℕ} {ts : List ℕ} {mem₀ : ℕ → ℕ}
    {pred : ℕ → Bool} {d z : Data 20}
    (hinv : FilterInv g v ansAddr fr n k m ts mem₀ pred d)
    (hi_eq : i = d.regs ReachReg.rC) (hcnt_eq : cnt = d.regs ReachReg.rD)
    (hi_lt : i < ts.length) (hk_eq : k = ts.length) (hpred : pred ts[i] = true)
    (hmem : z.mem = Function.update d.mem (outListBase fr n m k + 1 + cnt) ts[i])
    (hbase_z : ReachBaseRegs z g v ansAddr fr n k m)
    (hrP : z.regs ReachReg.rP = reachArrBase fr n m k)
    (hrOut : z.regs ReachReg.rOut = outListBase fr n m k)
    (hrA : z.regs ReachReg.rA = termAddr g + (i + 1))
    (hrC : z.regs ReachReg.rC = i + 1)
    (hrD : z.regs ReachReg.rD = cnt + 1)
    (hrB : z.regs ReachReg.rB = outListBase fr n m k + 1 + (cnt + 1)) :
    FilterInv g v ansAddr fr n k m ts mem₀ pred z := by
  have hfilt := filter_take_succ_true hi_lt hpred
  have hcnt_len : cnt = ((ts.take i).filter pred).length := by rw [hcnt_eq, hinv.reg_d, hi_eq]
  exact
    { base := hbase_z, i_le := by omega, reg_p := hrP, reg_out := hrOut,
      reg_a := by rw [hrC]; exact hrA,
      reg_d := by rw [hrC, hfilt, List.length_append, List.length_singleton]; omega,
      reg_b := by rw [hrD]; exact hrB,
      out_vals := fun j hj => by
        rw [hrC] at hj
        have hj' : j < ((ts.take i).filter pred).length + 1 := by
          rw [hfilt, List.length_append, List.length_singleton] at hj; exact hj
        rw [hmem]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
        · rw [Function.update_of_ne (by omega)]
          have hget := hinv.out_vals j (by rw [← hi_eq]; exact hlt)
          simp only [← hi_eq] at hget
          rw [hget]; symm; simpa only [hrC, hfilt] using List.getElem_append_left hlt
        · rw [show outListBase fr n m k + 1 + ((ts.take i).filter pred).length =
              outListBase fr n m k + 1 + cnt by omega, Function.update_self]
          symm
          have h1 := List.getElem_append_right (as := (ts.take i).filter pred) (bs := [ts[i]])
            le_rfl (h₂ := by simp only [List.length_append, List.length_singleton]; omega)
          simp only [Nat.sub_self, List.getElem_cons_zero] at h1
          simpa only [hrC, hfilt] using h1
      frame_lo := fun a ha => by
        rw [hmem, Function.update_of_ne (by omega)]; exact hinv.frame_lo a ha
      zero_hi := fun a ha => by
        rw [hrB] at ha; rw [hmem, Function.update_of_ne (by omega)]
        exact hinv.zero_hi a (by rw [hinv.reg_b, ← hcnt_eq]; omega) }

/-- Helper: transport `ReachBaseRegs` when every base register is unchanged. -/
private theorem filter_base_frame {g v ansAddr fr n k m : ℕ} {d z : Data 20}
    (hb : ReachBaseRegs d g v ansAddr fr n k m)
    (h : ∀ r, r = ReachReg.rG ∨ r = ReachReg.rV ∨ r = ReachReg.rAns ∨ r = ReachReg.rFr ∨
      r = ReachReg.rN ∨ r = ReachReg.rK ∨ r = ReachReg.rM ∨ r = ReachReg.rMH ∨
      r = ReachReg.rNH ∨ r = ReachReg.rOne → z.regs r = d.regs r) :
    ReachBaseRegs z g v ansAddr fr n k m :=
  ⟨(h _ (Or.inl rfl)).trans hb.reg_g,
   (h _ (Or.inr (Or.inl rfl))).trans hb.reg_v,
   (h _ (Or.inr (Or.inr (Or.inl rfl)))).trans hb.reg_ans,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hb.reg_fr,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hb.reg_n,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hb.reg_k,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans hb.reg_m,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))).trans
     hb.reg_mh,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))).trans
     hb.reg_nh,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))).trans
     hb.reg_one⟩

/-- Memory reads and word-width bounds needed for one iteration of `filterTermBody`. -/
private theorem filterTermBody_reads {w g v ansAddr fr i cnt : ℕ} {adj : List (List ℕ)}
    {ts : List ℕ} {mem₀ : ℕ → ℕ} {pred : ℕ → Bool} {d : Data 20}
    (hg : HoldsGraph mem₀ g adj ts) (hv_adj : GraphValid adj ts)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length + ts.length + 2))
    (hinv : FilterInv g v ansAddr fr adj.length ts.length (edgeCount adj) ts mem₀ pred d)
    (hi_lt : i < ts.length) (hcnt_le : cnt ≤ i) :
    let n := adj.length; let k := ts.length; let m := edgeCount adj; let t := ts[i]
    d.mem (termAddr g + i) = t ∧
    d.mem (reachArrBase fr n m k + (t + t)) = mem₀ (reachArrBase fr n m k + 2 * t) ∧
    d.mem (reachArrBase fr n m k + (t + t) + 1) = mem₀ (reachArrBase fr n m k + (2 * t + 1)) ∧
    t < n ∧ Fits w (t + t) ∧ Fits w (reachArrBase fr n m k + (t + t)) ∧
    Fits w (reachArrBase fr n m k + (t + t) + 1) ∧ Fits w (termAddr g + i + 1) ∧
    Fits w (i + 1) ∧ Fits w (outListBase fr n m k + 1 + cnt + 1) ∧ Fits w (cnt + 1) := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj; set t := ts[i]
  have ht_lt : t < n := hv_adj.terminals_lt t (List.getElem_mem hi_lt)
  refine ⟨?_, ?_, ?_, ht_lt,
    hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
    hfit.of_le (by unfold reachArrBase reachScratchSize reachMH reachNH; omega),
    hfit.of_le (by unfold reachArrBase reachScratchSize reachMH reachNH; omega),
    hfit.of_le (by unfold termAddr graphSize reachScratchSize at *; omega),
    hfit.of_le (by omega),
    hfit.of_le (by unfold outListBase reachScratchSize; omega),
    hfit.of_le (by omega)⟩
  · rw [hinv.frame_lo _ (by unfold termAddr outListBase graphSize at *; omega)]
    exact hg.terms i hi_lt
  · rw [show t + t = 2 * t by omega]
    exact hinv.frame_lo _ (by unfold reachArrBase outListBase reachNH at *; omega)
  · rw [show reachArrBase fr n m k + (t + t) + 1 = reachArrBase fr n m k + (2 * t + 1) by omega]
    exact hinv.frame_lo _ (by unfold reachArrBase outListBase reachNH at *; omega)

/-- One iteration of `filterTermBody` takes at most 16 instructions and advances `rC` by `1`. -/
private theorem filterTermBody_step {w g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {mem₀ : ℕ → ℕ} {d : Data 20}
    (hg : HoldsGraph mem₀ g adj ts) (hv_adj : GraphValid adj ts)
    (h01 : ∀ z, z < reachNH adj.length →
      mem₀ (reachArrBase fr adj.length (edgeCount adj) ts.length + z) = 0 ∨
      mem₀ (reachArrBase fr adj.length (edgeCount adj) ts.length + z) = 1)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length + ts.length + 2))
    (hinv : FilterInv g v ansAddr fr adj.length ts.length (edgeCount adj) ts mem₀
      (fun t => decide (mem₀ (reachArrBase fr adj.length (edgeCount adj) ts.length + (2 * t + 1)) =
        1) && !decide (mem₀ (reachArrBase fr adj.length (edgeCount adj) ts.length + 2 * t) = 1)) d)
    (hcond : (Cond.lt ReachReg.rC ReachReg.rK).Holds d) :
    ∃ z, ExecWithin w filterTermBody d z 16 ∧
      FilterInv g v ansAddr fr adj.length ts.length (edgeCount adj) ts mem₀
        (fun t => decide (mem₀ (reachArrBase fr adj.length (edgeCount adj) ts.length +
          (2 * t + 1)) = 1) &&
          !decide (mem₀ (reachArrBase fr adj.length (edgeCount adj) ts.length + 2 * t) = 1)) z ∧
      ts.length - z.regs ReachReg.rC < ts.length - d.regs ReachReg.rC := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set pred : ℕ → Bool := fun t =>
    decide (mem₀ (reachArrBase fr n m k + (2 * t + 1)) = 1) &&
    !decide (mem₀ (reachArrBase fr n m k + 2 * t) = 1)
  set i := d.regs ReachReg.rC with hi_eq
  set cnt := d.regs ReachReg.rD with hcnt_eq
  have hbase := hinv.base
  have hi_lt : i < k := by simp only [Cond.holds_lt, hbase.reg_k] at hcond; exact hcond
  have hcnt_le : cnt ≤ i := by
    rw [hcnt_eq, hinv.reg_d, hi_eq]
    exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
  set t := ts[i]
  obtain ⟨(hmem_t : d.mem (termAddr g + i) = t),
      (hmem_in : d.mem (reachArrBase fr n m k + (t + t)) = mem₀ (reachArrBase fr n m k + 2 * t)),
      (hmem_out : d.mem (reachArrBase fr n m k + (t + t) + 1) =
        mem₀ (reachArrBase fr n m k + (2 * t + 1))),
      ht_lt, hf_2t, hf_in, hf_out, hf_a1, hf_i1, hf_b1, hf_d1⟩ :=
    filterTermBody_reads hg hv_adj hg_le hfit hinv hi_lt hcnt_le
  have hin01 := h01 (2 * t) (by unfold reachNH; omega)
  unfold filterTermBody; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_one, hinv.reg_p, hinv.reg_a, hinv.reg_b, hi_eq.symm, hcnt_eq.symm,
    hmem_t, hmem_in, hmem_out]
  · have hpred_t : pred t = true := by
      simp only [pred, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]; exact ⟨hc, by omega⟩
    exact ⟨filterInv_take hinv hi_eq hcnt_eq hi_lt rfl hpred_t
      (by simp only [Data.set_mem, Data.write_mem]; rfl)
      (filter_base_frame hbase
        (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp))
      (by wram_simp; exact hinv.reg_p) (by wram_simp; exact hinv.reg_out)
      (by wram_simp; omega) (by wram_simp) (by wram_simp) (by wram_simp; omega),
      by wram_simp; omega⟩
  · have hpred_f : pred t = false := by
      simp only [pred, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact Or.inl hc
    exact ⟨filterInv_skip hinv hi_eq hi_lt hpred_f (by simp only [Data.set_mem])
      (filter_base_frame hbase
        (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp))
      (by wram_simp; exact hinv.reg_p) (by wram_simp; exact hinv.reg_out)
      (by wram_simp; rw [hi_eq]) (by wram_simp; rw [hi_eq]) (by wram_simp) (by wram_simp),
      by wram_simp; omega⟩
  · have hpred_f : pred t = false := by
      simp only [pred, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
      exact Or.inr (by omega)
    exact ⟨filterInv_skip hinv hi_eq hi_lt hpred_f (by simp only [Data.set_mem])
      (filter_base_frame hbase
        (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp))
      (by wram_simp; exact hinv.reg_p) (by wram_simp; exact hinv.reg_out)
      (by wram_simp; rw [hi_eq]) (by wram_simp; rw [hi_eq]) (by wram_simp) (by wram_simp),
      by wram_simp; omega⟩

/-- Final postcondition after writing the output list length at `outListBase fr n m k`. -/
private theorem filterEssential_finalize {g v ansAddr fr n k m : ℕ} {ts : List ℕ} {mem₀ : ℕ → ℕ}
    {pred : ℕ → Bool} {z : Data 20}
    (hinv_z : FilterInv g v ansAddr fr n k m ts mem₀ pred z)
    (hk_eq : k = ts.length) (hzc : z.regs ReachReg.rC = k) :
    let m' := Function.update z.mem (outListBase fr n m k) (ts.filter pred).length
    outputList m' (outListBase fr n m k) = ts.filter pred ∧
      (∀ a, a < outListBase fr n m k → m' a = mem₀ a) ∧
      (∀ a, outListBase fr n m k + 1 + (ts.filter pred).length ≤ a → m' a = 0) := by
  have htake : ts.take (z.regs ReachReg.rC) = ts := by rw [hzc, hk_eq]; exact List.take_length
  have hzb : z.regs ReachReg.rB = outListBase fr n m k + 1 + (ts.filter pred).length := by
    rw [hinv_z.reg_b, hinv_z.reg_d, htake]
  refine ⟨?_, ?_, ?_⟩
  · rw [outputList_eq_iff]
    refine ⟨by simp only [Function.update_self], fun j => ?_⟩
    have hne : outListBase fr n m k + 1 + j.val ≠ outListBase fr n m k := by omega
    simp only [Block.read, Function.update_of_ne hne]
    have hget := hinv_z.out_vals j.val (by rw [htake]; exact j.isLt)
    simp only [htake] at hget
    exact hget
  · intro a ha
    rw [Function.update_of_ne (by omega)]; exact hinv_z.frame_lo a ha
  · intro a ha
    rw [Function.update_of_ne (by omega)]; exact hinv_z.zero_hi a (by rw [hzb]; exact ha)

/-- Word-width fits bounds for all intermediate addresses computed in the preamble of
`filterEssentialCode`. -/
private theorem filterEssential_preamble_fits {w g fr n k m : ℕ}
    (hg_le : g + graphSize n k m ≤ fr) (hfit : Fits w (fr + reachScratchSize n m k + k + 2)) :
    let mh := reachMH n m k; let nh := reachNH n
    Fits w (fr + mh) ∧ Fits w (fr + mh + mh) ∧ Fits w (fr + mh + mh + mh) ∧
    Fits w (fr + mh + mh + mh + mh) ∧ Fits w (fr + mh + mh + mh + mh + mh) ∧
    Fits w (fr + mh + mh + mh + mh + mh + mh) ∧
    Fits w (fr + mh + mh + mh + mh + mh + mh + nh) ∧
    Fits w (fr + mh + mh + mh + mh + mh + mh + nh + nh) ∧
    Fits w (fr + mh + mh + mh + mh + mh + mh + nh + nh + nh) ∧
    Fits w (fr + mh + mh + mh + mh + mh + mh + nh + nh + nh + 1) ∧
    Fits w (fr + mh + mh + mh + mh + mh + mh + nh + nh + nh + 1 + nh) ∧
    Fits w (fr + mh + mh + mh + mh + mh + mh + nh + nh + nh + 1 + nh + nh) ∧
    Fits w (fr + mh + mh + mh + mh + mh + mh + nh + nh + nh + 1 + nh + nh + 1) ∧
    Fits w 3 ∧ Fits w (g + 3) :=
  ⟨hfit.of_le (by unfold reachScratchSize; omega), hfit.of_le (by unfold reachScratchSize; omega),
   hfit.of_le (by unfold reachScratchSize; omega), hfit.of_le (by unfold reachScratchSize; omega),
   hfit.of_le (by unfold reachScratchSize; omega), hfit.of_le (by unfold reachScratchSize; omega),
   hfit.of_le (by unfold reachScratchSize; omega), hfit.of_le (by unfold reachScratchSize; omega),
   hfit.of_le (by unfold reachScratchSize; omega), hfit.of_le (by unfold reachScratchSize; omega),
   hfit.of_le (by unfold reachScratchSize; omega), hfit.of_le (by unfold reachScratchSize; omega),
   hfit.of_le (by unfold reachScratchSize; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold graphSize reachScratchSize at *; omega)⟩

/-- Specification of `filterEssentialCode`: writes the filtered essential terminals as a
length-prefixed list at `outListBase fr n m k` in `18 * k + 22` instructions. -/
private theorem filterEssentialCode_spec {w g v ansAddr fr : ℕ} {adj : List (List ℕ)}
    {ts : List ℕ} {x : Data 20}
    (hg : HoldsGraph x.mem g adj ts) (hv_adj : GraphValid adj ts)
    (hbase : ReachBaseRegs x g v ansAddr fr adj.length ts.length (edgeCount adj))
    (h01 : ∀ z, z < reachNH adj.length →
      x.mem (reachArrBase fr adj.length (edgeCount adj) ts.length + z) = 0 ∨
      x.mem (reachArrBase fr adj.length (edgeCount adj) ts.length + z) = 1)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hzero : ∀ a, outListBase fr adj.length (edgeCount adj) ts.length ≤ a → x.mem a = 0)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length + ts.length + 2)) :
    let n := adj.length
    let k := ts.length
    let m := edgeCount adj
    let out := ts.filter fun t =>
      decide (x.mem (reachArrBase fr n m k + (2 * t + 1)) = 1) &&
      !decide (x.mem (reachArrBase fr n m k + 2 * t) = 1)
    ∃ y, ExecWithin w filterEssentialCode x y (18 * k + 22) ∧
      outputList y.mem (y.regs ReachReg.rOut) = out ∧
      y.regs ReachReg.rG = g ∧ y.regs ReachReg.rV = v ∧
      y.regs ReachReg.rOut = outListBase fr n m k ∧
      y.regs ReachReg.rFr = outListBase fr n m k + 1 + out.length ∧
      (∀ a, a < outListBase fr n m k → y.mem a = x.mem a) ∧
      (∀ a, y.regs ReachReg.rFr ≤ a → y.mem a = 0) := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set pred : ℕ → Bool := fun t =>
    decide (x.mem (reachArrBase fr n m k + (2 * t + 1)) = 1) &&
    !decide (x.mem (reachArrBase fr n m k + 2 * t) = 1)
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf3g, hf_g3⟩ :=
    filterEssential_preamble_fits hg_le hfit
  unfold filterEssentialCode; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_g, hbase.reg_fr, hbase.reg_mh, hbase.reg_nh, hbase.reg_one]
  refine WP.name fun d hd => ?_
  have hrb_eq : fr + reachMH n m k + reachMH n m k + reachMH n m k + reachMH n m k +
      reachMH n m k + reachMH n m k + reachNH n + reachNH n + reachNH n + 1 =
      reachArrBase fr n m k := by unfold reachArrBase; omega
  have hob_eq : fr + reachMH n m k + reachMH n m k + reachMH n m k + reachMH n m k +
      reachMH n m k + reachMH n m k + reachNH n + reachNH n + reachNH n + 1 + reachNH n +
      reachNH n = outListBase fr n m k := by unfold outListBase; omega
  have hinv0 : FilterInv g v ansAddr fr n k m ts x.mem pred d := by
    rw [hd]
    exact
      { base := filter_base_frame hbase
          (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp)
        i_le := by wram_simp; exact Nat.zero_le _, reg_p := by wram_simp; exact hrb_eq,
        reg_out := by wram_simp; exact hob_eq, reg_a := by wram_simp; unfold termAddr; omega,
        reg_d := by wram_simp; rfl, reg_b := by wram_simp; rw [hob_eq],
        out_vals := fun _ hj => by
          wram_simp at hj; simp only [List.take_zero, List.filter_nil, List.length_nil] at hj; omega
        frame_lo := fun _ _ => rfl,
        zero_hi := fun a ha => by wram_simp at ha; exact hzero a (by omega) }
  obtain ⟨z, hz, hinv_z, hdone⟩ := ExecWithin.loop_invariant
    (FilterInv g v ansAddr fr n k m ts x.mem pred)
    (fun s => k - s.regs ReachReg.rC)
    (fun s hs hc => filterTermBody_step hg hv_adj h01 hg_le hfit hs hc) hinv0
  have hzc : z.regs ReachReg.rC = k := by
    simp only [Cond.holds_lt, hinv_z.base.reg_k, not_lt] at hdone; have := hinv_z.i_le; omega
  have hzd : z.regs ReachReg.rD = (ts.filter pred).length := by
    rw [hinv_z.reg_d, hzc, List.take_length]
  have hzb : z.regs ReachReg.rB = outListBase fr n m k + 1 + (ts.filter pred).length := by
    rw [hinv_z.reg_b, hzd]
  obtain ⟨hout_eq, hlo', hhi'⟩ := filterEssential_finalize hinv_z rfl hzc
  refine WP.of_execWithin hz ?_
  wram_exec [hinv_z.reg_out, hzd, hzb]
  exact ⟨by wram_simp; rw [hinv_z.reg_out]; exact hout_eq, by wram_simp; exact hinv_z.base.reg_g,
    by wram_simp; exact hinv_z.base.reg_v, by wram_simp; exact hinv_z.reg_out, by wram_simp; rfl,
    fun a ha => by simp only [Data.set_mem, Data.write_mem]; exact hlo' a ha,
    fun a ha => by wram_simp at ha; simp only [Data.set_mem, Data.write_mem]; exact hhi' a ha⟩

/-! ## Combined residual-reachability and essential-terminal routine -/

/-- Complete post-flow routine for Proposition 3.2: decodes the flow answer, builds the
reverse-residual CSR, runs backward BFS from `s_out = 2 * n + 1`, and writes the essential
terminals as a length-prefixed list at the frontier. -/
def reachEssentialCode : Code Basis.standard 20 :=
  .seq decodeAndEmitCode
  (.seq buildRevCSRCode
  (.seq bfsRevCSRCode filterEssentialCode))

/-- `reachEssentialCode` uses no `rand` instruction. -/
theorem isRandFree_reachEssentialCode : reachEssentialCode.IsRandFree := by
  have h4 : filterEssentialCode.IsRandFree := by
    unfold filterEssentialCode filterTermBody; decide
  exact ⟨isRandFree_decodeAndEmitCode, isRandFree_buildRevCSRCode, isRandFree_bfsRevCSRCode, h4⟩

/-- Postcondition of `reachEssentialCode`: outputs `essentialTerminalsOfFlow` for an integral
minimum-cost flow of `essentialFlowInstance adj ts v`, preserves memory below `fr`, and leaves
memory at or above the new frontier zero. -/
structure ReachPost (adj : List (List ℕ)) (ts : List ℕ) (g v fr : ℕ) (mem₀ : ℕ → ℕ)
    (y : Data 20) (f : Fin (essentialFlowInstance adj ts v).m → ℤ) : Prop where
  /-- `f` is an integral minimum-cost flow of `essentialFlowInstance adj ts v`. -/
  isMinCost : (essentialFlowInstance adj ts v).IsMinCostFlow (fun j => (f j : ℝ))
  /-- The length-prefixed output list at `rOut` equals `essentialTerminalsOfFlow`. -/
  output_eq : outputList y.mem (y.regs ReachReg.rOut) =
    essentialTerminalsOfFlow adj ts v
      ((List.finRange (essentialFlowInstance adj ts v).m).map f)
  /-- Register `rG` still holds the graph base address `g`. -/
  reg_g : y.regs ReachReg.rG = g
  /-- Register `rV` still holds the query vertex `v`. -/
  reg_v : y.regs ReachReg.rV = v
  /-- Register `rOut` holds `outListBase fr n m k`. -/
  reg_out : y.regs ReachReg.rOut = outListBase fr adj.length (edgeCount adj) ts.length
  /-- Register `rFr` points immediately after the output list. -/
  reg_fr : y.regs ReachReg.rFr =
    y.regs ReachReg.rOut + 1 + (outputList y.mem (y.regs ReachReg.rOut)).length
  /-- Every memory cell strictly below `fr` is unchanged. -/
  mem_frame : ∀ a, a < fr → y.mem a = mem₀ a
  /-- Every memory cell at or above the new frontier is `0`. -/
  zero_tail : ∀ a, y.regs ReachReg.rFr ≤ a → y.mem a = 0

/-- Specification of `reachEssentialCode`: from a held graph `(adj, ts)` and a correct minimum-cost
flow answer for `essentialFlowInstance adj ts v`, computes and writes `essentialTerminalsOfFlow` at
the frontier in `165 * n + 113 * m + 131 * k + 269` instructions. -/
theorem reachEssentialCode_spec {w g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 20} (hg : HoldsGraph x.mem g adj ts) (hv_adj : GraphValid adj ts)
    (hv : v < adj.length)
    (hrG : x.regs ReachReg.rG = g) (hrV : x.regs ReachReg.rV = v)
    (hrAns : x.regs ReachReg.rAns = ansAddr) (hrFr : x.regs ReachReg.rFr = fr)
    (hcorr : (essentialFlowInstance adj ts v).IsCorrectAnswer (outputList x.mem ansAddr))
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hans_end : ansAddr + 1 + (outputList x.mem ansAddr).length ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length + ts.length + 2)) :
    ∃ (y : Data 20) (f : Fin (essentialFlowInstance adj ts v).m → ℤ),
      ExecWithin w reachEssentialCode x y
        (165 * adj.length + 113 * edgeCount adj + 131 * ts.length + 269) ∧
      ReachPost adj ts g v fr x.mem y f := by
  set n := adj.length
  set k := ts.length
  set m := edgeCount adj
  have hfit0 : Fits w (fr + reachScratchSize n m k) := hfit.of_le (by omega)
  obtain ⟨x₁, f, h1, ⟨hf_min, hb₁, harcs₁, hflows₁, hfr₁, hzero₁⟩⟩ :=
    decodeAndEmitCode_spec hg hv_adj hv hrG hrV hrAns hrFr hcorr hg_le hans_end hzero hfit0
  obtain ⟨x₂, h2, ⟨hb₂, hcsr₂, hfr₂, hzero₂⟩⟩ :=
    buildRevCSRCode_spec hb₁ harcs₁ hflows₁ hzero₁ hfit0
  obtain ⟨x₃, h3, ⟨hb₃, h01, hreach₃, hfr₃, hzero₃⟩⟩ :=
    bfsRevCSRCode_spec hb₂ hcsr₂ hzero₂ hfit0
  have hframe3 : ∀ a, a < fr → x₃.mem a = x.mem a := fun a ha => by
    rw [hfr₃ a (by unfold reachArrBase; omega), hfr₂ a (by unfold revDegBase; omega), hfr₁ a ha]
  have hg₃ : HoldsGraph x₃.mem g adj ts := hg.frame_below hg_le hframe3
  obtain ⟨y, h4, hout_y, hrg_y, hrv_y, hrout_y, hrfr_y, hfr₄, hzero₄⟩ :=
    filterEssentialCode_spec hg₃ hv_adj hb₃ h01 hg_le hzero₃ hfit
  have hval := essentialFlowInstance_isValid hv_adj.adj_lt hv_adj.terminals_lt hv
  have hends : ∀ e ∈ (essentialFlowInstance adj ts v).edges.dropLast,
      e.tail < 2 * n + 2 ∧ e.head < 2 * n + 2 :=
    fun e he => hval.left e (List.dropLast_subset _ he)
  have hout_eq : outputList y.mem (y.regs ReachReg.rOut) =
      essentialTerminalsOfFlow adj ts v
        ((List.finRange (essentialFlowInstance adj ts v).m).map f) := by
    rw [hout_y]
    unfold essentialTerminalsOfFlow
    refine List.filter_congr fun t ht => ?_
    have ht_lt : t < n := hv_adj.terminals_lt t ht
    have h2t : 2 * t < reachNH n := by unfold reachNH; omega
    have h2t1 : 2 * t + 1 < reachNH n := by unfold reachNH; omega
    have hiff_in : x₃.mem (reachArrBase fr n m k + 2 * t) = 1 ↔
        (reachOfFlow (2 * n + 2) (essentialFlowInstance adj ts v).edges.dropLast
          ((List.finRange (essentialFlowInstance adj ts v).m).map f) (2 * n + 1)).getD
          (2 * t) false = true := by
      rw [getD_reachOfFlow_iff hends (by omega)]
      exact hreach₃ (2 * t) h2t
    have hiff_out : x₃.mem (reachArrBase fr n m k + (2 * t + 1)) = 1 ↔
        (reachOfFlow (2 * n + 2) (essentialFlowInstance adj ts v).edges.dropLast
          ((List.finRange (essentialFlowInstance adj ts v).m).map f) (2 * n + 1)).getD
          (2 * t + 1) false = true := by
      rw [getD_reachOfFlow_iff hends (by omega)]
      exact hreach₃ (2 * t + 1) h2t1
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    rw [Bool.eq_false_iff]
    exact and_congr hiff_out (not_congr hiff_in)
  have hex : ExecWithin w reachEssentialCode x y (165 * n + 113 * m + 131 * k + 269) :=
    (h1.seq (h2.seq (h3.seq h4))).mono (by unfold reachMH reachNH; omega)
  refine ⟨y, f, hex, ⟨hf_min, hout_eq, hrg_y, hrv_y, hrout_y, ?_, ?_, hzero₄⟩⟩
  · rw [hrfr_y, hout_y, hrout_y]
  · intro a ha
    rw [hfr₄ a (by unfold outListBase; omega), hframe3 a ha]

end Papers.arxiv_2608_30945.RAM

end
