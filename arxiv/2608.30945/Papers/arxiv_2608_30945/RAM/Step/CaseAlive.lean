/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Step.Dispatch

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2608_30945.Bridge.Choices
import Papers.arxiv_2608_30945.Bridge.Output
import Papers.arxiv_2608_30945.Weighted.Contraction

/-!
# Verification of Operations (i) and (ii) (`removeTerminal` and `contract`)

Proves the `stepCode` specification for the two flow-free operations of Algorithm 4
(`StepAccountAlive` with `topM = roundM = ess = split = []`):

* `contractStepCode_spec`: verifies `contractStepCode` using `Lib.SubNum.exec` so that only
  `Fits w (2 ^ ℓ)` is needed (matching `WeightedSubroutines.IsValid.step_spec`).
* `exec_stepPrefix` and `exec_findLeafPrefix`: reusable front-end specifications for the
  zero-capacity and leaf-pre-terminal tests of `stepCode`, shared with `CaseSafe` and `CaseRound`.
* `stepCode_case_removeTerm`: Operation (i) (`S.capacities.findIdx? (· = 0) = some i`).
* `stepCode_case_contract`: Operation (ii) (`Algorithm.findLeaf ... = some p`).

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Step

open Cslib.WordRAM MinCostFlow
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Arithmetic and graph helpers -/

/-- `(Real.log 2)⁻¹ ≤ 2`, since `Real.exp (1 / 2) < 2`. -/
theorem inv_log_two_le_two : (Real.log 2)⁻¹ ≤ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf_le : (1 : ℝ) / 2 ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) < 2 * 2 := by
      rw [← Real.exp_add]
      have h1 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
      rw [h1]
      linarith
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  rw [inv_le_comm₀ hlog2_pos (by norm_num)]
  linarith

/-- Digit count monotonicity in base `b ≥ 2`. -/
theorem digits_length_mono {b x y : ℕ} (hb : 2 ≤ b) (hxy : x ≤ y) :
    (Nat.digits b x).length ≤ (Nat.digits b y).length := by
  by_contra hgt
  have hlt := lt_of_digits_length_lt hb (Nat.lt_of_not_ge hgt)
  omega

/-- `0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2)`. -/
private theorem log_wmax_nonneg (I : WeightedInstance) :
    0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) := by
  have hmul : (0 : ℝ) ≤ (I.n : ℝ) * maxWeight I.terminalSet I.weight := by positivity
  exact Real.log_nonneg (by linarith)

/-- Logarithmic upper bound on `(Nat.digits (2 ^ ℓ) c).length` for any `1 ≤ ℓ` and
`c ≤ nontermWeightSum I + 1`. -/
theorem numDigits_le_two_mul_log {I : WeightedInstance} {ℓ c : ℕ} (hℓ : 1 ≤ ℓ)
    (hc : c ≤ nontermWeightSum I + 1) :
    ((Nat.digits (2 ^ ℓ) c).length : ℝ) ≤
      2 * (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1) := by
  have hdig : (Nat.digits (2 ^ ℓ) c).length ≤
      Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) + 1 := by
    have h1 : (Nat.digits (2 ^ ℓ) c).length ≤ Lib.numDigits ℓ (nontermWeightSum I + 1) :=
      digits_length_mono (two_le_two_pow hℓ) hc
    exact h1.trans ((SplitCost.numDigits_le_numBits hℓ).trans
      (SplitCost.numBits_mono (Nat.add_le_add_right (liveWeight_initialWState_le I) 1)))
  have h1r : ((Nat.digits (2 ^ ℓ) c).length : ℝ) ≤
      (Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) : ℝ) + 1 := by
    exact_mod_cast hdig
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) ≤
      (I.n : ℝ) * maxWeight I.terminalSet I.weight + 2 := by
    have hp : 2 ^ Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) ≤
        I.n * maxWeight I.terminalSet I.weight + 1 := Nat.pow_log_le_self 2 (by omega)
    have hpr : ((2 ^ Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) : ℕ) : ℝ) ≤
        ((I.n * maxWeight I.terminalSet I.weight + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hp
    push_cast at hpr; linarith
  have hlog_le : (Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) : ℝ) * Real.log 2 ≤
      Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
  have hdiv : (Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) : ℝ) ≤
      (Real.log 2)⁻¹ * Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ hlog2]; exact hlog_le
  have hLnn := log_wmax_nonneg I
  have hinv := inv_log_two_le_two
  nlinarith

/-- Under `GLWInv I S`, a leaf pre-terminal `p` returned by `Algorithm.findLeaf` satisfies
`p < S.adj.length`, `p ∈ S.alive`, `t ∈ S.terminals`, and `w_p ≤ c_t` (Lemma 5.2). -/
private theorem leaf_properties {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    {p : ℕ} (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = some p) :
    let t := (S.adj.getD p []).headD 0
    ∃ ht : t ∈ S.terminals,
      p < S.adj.length ∧ p ∈ S.alive ∧
      S.weights.getD p 0 ≤
        S.capacities[S.terminals.idxOf t]'(h.capacities_len.symm ▸
          List.idxOf_lt_length_of_mem ht) := by
  intro t
  obtain ⟨_, _, ht_mem⟩ := findLeaf_eq_some_mem hleaf
  obtain ⟨hp_lt, hp_alive, ht_lt, ht_alive, hchoice⟩ :=
    findLeaf_eq_some_liveGraph h.isNormalized h.isLiveAdj
      (fun u hu => h.adj_len.symm ▸ h.alive_lt u hu) hleaf
  have h52 := lemma_5_2 (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
    (fun v => capacityOf S.terminals S.capacities v.1) (fun v => S.weights.getD v.1 0)
    h.split_cond hchoice.isPreTerminal hchoice.adj hchoice.outDegree_eq_one
  have hcap_eq : capacityOf S.terminals S.capacities ⟨t, ht_lt⟩ =
      S.capacities[S.terminals.idxOf t]'(h.capacities_len.symm ▸
        List.idxOf_lt_length_of_mem ht_mem) := by
    have hidx := List.idxOf_lt_length_of_mem ht_mem
    have hget := capacityOf_getElem h.terminals_nodup h.capacities_len hidx
      (by rw [List.getElem_idxOf hidx]; exact ht_lt)
    simpa only [List.getElem_idxOf hidx] using hget
  refine ⟨ht_mem, hp_lt, hp_alive, ?_⟩
  rw [← hcap_eq]
  exact h52.weight_le_cap

/-! ## Verification of `contractStepCode` (requiring only `Fits w (2 ^ ℓ)`) -/

section ContractStep

open Ops.ContractReg

/-- If `i` is the first index where `l[i] = t`, then `l.idxOf t = i`. -/
private theorem idxOf_eq_of_first : ∀ (l : List ℕ) (t i : ℕ) (hi : i < l.length),
    l[i] = t → (∀ j (hj : j < l.length), j < i → l[j] ≠ t) → l.idxOf t = i
  | [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: rest, t, 0, _, h0, _ => by
    simp only [List.getElem_cons_zero] at h0; subst h0; simp only [List.idxOf_cons_self]
  | a :: rest, t, i + 1, hi, hi_eq, hprev => by
    have hne : a ≠ t := hprev 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ i)
    have hbeq : (a == t) = false := beq_false_of_ne hne
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hrec := idxOf_eq_of_first rest t i hi' hi_eq
      fun j hj hji => hprev (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hji)
    simp only [List.idxOf_cons, hbeq, Bool.false_eq_true, ↓reduceIte, hrec]

/-- Loop invariant for scanning `S.terminals` to find the index `S.terminals.idxOf t`. -/
private structure FindTermIdxInv (mem0 : ℕ → ℕ) (st p t fr : ℕ) (S : Algorithm.GLWState)
    (d : Data 21) : Prop where
  mem_eq : d.mem = mem0
  regs_rSt_eq : d.regs rSt = st
  regs_rP_eq : d.regs rP = p
  regs_rT_eq : d.regs rT = t
  regs_rFr_eq : d.regs rFr = fr
  regs_rOne_eq : d.regs rOne = 1
  regs_rK_eq : d.regs rK = S.terminals.length
  regs_rTPtr_eq : d.regs rTPtr = termBase st S.adj.length
  rJ_le : d.regs rJ ≤ S.terminals.length
  state : (∀ q, q < d.regs rJ → (hq : q < S.terminals.length) → S.terminals[q] ≠ t) ∨
    (d.regs rJ = S.terminals.length ∧ d.regs rIdx = S.terminals.idxOf t)

/-- One iteration of `Ops.findTermIdxBody` preserves `FindTermIdxInv` and decreases the remaining
terminal count. -/
private theorem findTermIdxBody_step {mem0 : ℕ → ℕ} {w st ℓ capE fr p t : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w fr) {d : Data 21} (hI : FindTermIdxInv mem0 st p t fr S d)
    (hc : (Cond.lt rJ rK).Holds d) :
    ∃ z, ExecWithin w Ops.findTermIdxBody d z 6 ∧
      FindTermIdxInv mem0 st p t fr S z ∧
      S.terminals.length - z.regs rJ < S.terminals.length - d.regs rJ := by
  have hjlt : d.regs rJ < S.terminals.length := by
    simpa only [Cond.holds_lt, hI.regs_rK_eq] using hc
  set j := d.regs rJ with hj
  have hprev : ∀ q, q < j → (hq : q < S.terminals.length) → S.terminals[q] ≠ t := by
    rcases hI.state with h0 | ⟨hjk, _⟩
    · simpa only [← hj] using h0
    · omega
  have hTLen := hwf.terminals_length_le
  have hfr : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hmem_tj : mem0 (termBase st S.adj.length + j) = S.terminals[j] := hS.terms.get j hjlt
  have hfT : Fits w (termBase st S.adj.length + j) :=
    hfit.of_le (by dsimp only [termBase, stateEnd] at hfr ⊢; omega)
  have hfJ1 : Fits w (j + 1) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  refine WP.exists_execWithin ?_
  unfold Ops.findTermIdxBody
  wram_exec [hI.mem_eq, hI.regs_rSt_eq, hI.regs_rP_eq, hI.regs_rT_eq, hI.regs_rFr_eq,
    hI.regs_rOne_eq, hI.regs_rK_eq, hI.regs_rTPtr_eq, hj.symm, hmem_tj, hfT, hfJ1]
  · have hidx : S.terminals.idxOf t = j :=
      idxOf_eq_of_first S.terminals t j hjlt (by omega) fun q hq hqj => hprev q hqj hq
    refine ⟨⟨by wram_simp [hI.mem_eq], by wram_simp [hI.regs_rSt_eq], by wram_simp [hI.regs_rP_eq],
      by wram_simp [hI.regs_rT_eq], by wram_simp [hI.regs_rFr_eq], by wram_simp [hI.regs_rOne_eq],
      by wram_simp [hI.regs_rK_eq], by wram_simp [hI.regs_rTPtr_eq], by wram_simp; exact le_refl _,
      Or.inr ⟨by wram_simp, by wram_simp [hidx]⟩⟩, by wram_simp; omega⟩
  · have hne : S.terminals[j] ≠ t := by omega
    refine ⟨⟨by wram_simp [hI.mem_eq], by wram_simp [hI.regs_rSt_eq], by wram_simp [hI.regs_rP_eq],
      by wram_simp [hI.regs_rT_eq], by wram_simp [hI.regs_rFr_eq], by wram_simp [hI.regs_rOne_eq],
      by wram_simp [hI.regs_rK_eq], by wram_simp [hI.regs_rTPtr_eq], by wram_simp; omega,
      Or.inl fun q hq hqlt => ?_⟩, by wram_simp; omega⟩
    wram_simp at hq
    by_cases hqj : q = j
    · subst hqj; exact hne
    · exact hprev q (by omega) hqlt

/-- Specification of `Ops.contractPrepSubCode`: locates `idx = S.terminals.idxOf t` and loads
the capacity-slot address and pointers to `c_t` and `w_p` for multi-word subtraction. -/
private theorem contractPrepSubCode_spec {w st ℓ capE fr p t : ℕ} {S : Algorithm.GLWState}
    {s : Data 21} (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hp : p < S.adj.length) (ht : t ∈ S.terminals) (hfit : Fits w fr)
    (hrSt : s.regs rSt = st) (hrP : s.regs rP = p) (hrT : s.regs rT = t)
    (hrFr : s.regs rFr = fr) :
    let idx := S.terminals.idxOf t
    ∃ y, ExecWithin w Ops.contractPrepSubCode s y (8 * S.terminals.length + 25) ∧
      y.mem = s.mem ∧ y.regs rSt = st ∧ y.regs rP = p ∧ y.regs rT = t ∧ y.regs rFr = fr ∧
      y.regs rCapSlot = capPtrBase st S.adj.length + idx ∧
      y.regs rSubA = s.mem (capPtrBase st S.adj.length + idx) ∧
      y.regs rSubB = s.mem (wtPtrBase st S.adj.length + p) ∧
      y.regs rSubL = ℓ := by
  have hfr : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hTLen := hwf.terminals_length_le
  have hidx_lt : S.terminals.idxOf t < S.terminals.length := List.idxOf_lt_length_of_mem ht
  have hf9 : Fits w 9 := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa1 : Fits w (st + 1) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa5 : Fits w (st + 5) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa6 : Fits w (st + 6) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa8 : Fits w (st + 8) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa9 : Fits w (st + 9) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfCapS : Fits w (capPtrBase st S.adj.length + S.terminals.idxOf t) :=
    hfit.of_le (by dsimp only [capPtrBase, stateEnd] at hfr ⊢; omega)
  have hfWtP : Fits w (wtPtrBase st S.adj.length + p) :=
    hfit.of_le (by dsimp only [wtPtrBase, stateEnd] at hfr ⊢; omega)
  have hK : s.mem (st + 5) = S.terminals.length := hS.header.k_eq
  have hTP : s.mem (st + 6) = termBase st S.adj.length := hS.header.term_ptr_eq
  have hCP : s.mem (st + 8) = capPtrBase st S.adj.length := hS.header.cap_ptr_eq
  have hWP : s.mem (st + 9) = wtPtrBase st S.adj.length := hS.header.wt_ptr_eq
  have hL : s.mem (st + 1) = ℓ := hS.header.limb_width_eq
  refine WP.exists_execWithin ?_
  unfold Ops.contractPrepSubCode
  wram_exec [hrSt, hrP, hrT, hrFr, hK, hTP, hf9, hfa5, hfa6]
  refine WP.name fun z hz => ?_
  have hIz : FindTermIdxInv s.mem st p t fr S z := by
    rw [hz]
    refine ⟨by wram_simp, by wram_simp [hrSt], by wram_simp [hrP], by wram_simp [hrT],
      by wram_simp [hrFr], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp; exact Nat.zero_le _, Or.inl fun _ h => by wram_simp at h⟩
  obtain ⟨u, huExec, hIu, hnc⟩ := ExecWithin.loop_invariant (T := 6)
    (FindTermIdxInv s.mem st p t fr S) (fun d => S.terminals.length - d.regs rJ)
    (fun d hI hc => findTermIdxBody_step hwf hS hfit hI hc) hIz
  have hj_eq : u.regs rJ = S.terminals.length := by
    have hge : S.terminals.length ≤ u.regs rJ := by
      simpa only [Cond.holds_lt, hIu.regs_rK_eq, not_lt] using hnc
    exact Nat.le_antisymm hIu.rJ_le hge
  have huIdx : u.regs rIdx = S.terminals.idxOf t := by
    rcases hIu.state with hall | ⟨_, hidx⟩
    · exact absurd (List.getElem_idxOf hidx_lt) (hall _ (hj_eq ▸ hidx_lt) hidx_lt)
    · exact hidx
  have hzJ : z.regs rJ = 0 := by rw [hz]; wram_simp
  refine WP.of_execWithin (huExec.mono (by rw [hzJ])) ?_
  wram_exec [hIu.mem_eq, hIu.regs_rSt_eq, hIu.regs_rP_eq, hIu.regs_rT_eq, hIu.regs_rFr_eq, huIdx,
    hCP, hWP, hL, hf9, hfa1, hfa8, hfa9, hfCapS, hfWtP]
  refine ⟨by wram_simp [hIu.mem_eq], by wram_simp [hIu.regs_rSt_eq], by wram_simp [hIu.regs_rP_eq],
    by wram_simp [hIu.regs_rT_eq], by wram_simp [hIu.regs_rFr_eq], by wram_simp, by wram_simp,
    by wram_simp, by wram_simp⟩

/-- Helper: updated capacity pointers, weight pointers, and partition entries after storing the
new capacity pointer at `capPtrBase + idx` and `part[p] := t`. -/
private theorem holdsCapWtPart_after_sub_store {mem1 mem2 : ℕ → ℕ} {st ℓ capE fr p t : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S)
    (hp : p < S.adj.length) (ht : t ∈ S.terminals)
    (hS1 : HoldsState mem1 st ℓ capE
      (fr + (encodeNum ℓ (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
        List.idxOf_lt_length_of_mem ht) - S.weights.getD p 0)).length) S)
    (hfr : stateEnd st S.adj.length capE ≤ fr)
    (hSubNum : HoldsNum mem1 fr ℓ
      (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
          List.idxOf_lt_length_of_mem ht) -
        S.weights.getD p 0))
    (hmem2 : mem2 = Function.update (Function.update mem1 (capPtrBase st S.adj.length +
        S.terminals.idxOf t) fr) (partBase st S.adj.length + p) t)
    (houtside2 : ∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → mem2 a = mem1 a)
    (hne : ∀ a, a ≠ capPtrBase st S.adj.length + S.terminals.idxOf t →
        a ≠ partBase st S.adj.length + p → mem2 a = mem1 a) :
    let idx := S.terminals.idxOf t
    let newCap := S.capacities[idx]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht) -
      S.weights.getD p 0
    let fr' := fr + (encodeNum ℓ newCap).length
    (∀ (i : ℕ) (hi : i < (S.capacities.modify idx (· - S.weights.getD p 0)).length),
      HoldsNum mem2 (mem2 (capPtrBase st S.adj.length + i)) ℓ
        ((S.capacities.modify idx (· - S.weights.getD p 0))[i]'hi) ∧
      NumOutsideState (mem2 (capPtrBase st S.adj.length + i))
        (encodeNum ℓ ((S.capacities.modify idx (· - S.weights.getD p 0))[i]'hi)).length
        st (stateEnd st S.adj.length capE) fr') ∧
    (∀ (v : ℕ) (hv : v < S.weights.length),
      HoldsNum mem2 (mem2 (wtPtrBase st S.adj.length + v)) ℓ (S.weights[v]'hv) ∧
      NumOutsideState (mem2 (wtPtrBase st S.adj.length + v))
        (encodeNum ℓ (S.weights[v]'hv)).length st (stateEnd st S.adj.length capE) fr') ∧
    Block.HoldsList (partBase st S.adj.length) (S.part.set p t) mem2 := by
  set idx := S.terminals.idxOf t
  have hidx_lt : idx < S.terminals.length := List.idxOf_lt_length_of_mem ht
  have hidx_c : idx < S.capacities.length := hwf.capacities_len.symm ▸ hidx_lt
  set newCap := S.capacities[idx]'hidx_c - S.weights.getD p 0
  set fr' := fr + (encodeNum ℓ newCap).length
  have hTLen := hwf.terminals_length_le
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi_c : i < S.capacities.length := by rw [List.length_modify] at hi; exact hi
    rw [List.getElem_modify]
    split_ifs with hii
    · subst hii
      have hptr : mem2 (capPtrBase st S.adj.length + idx) = fr := by
        rw [hmem2, Function.update_of_ne (by dsimp only [capPtrBase, partBase]; omega),
          Function.update_self]
      rw [hptr]
      have hout : NumOutsideState fr (encodeNum ℓ newCap).length st
          (stateEnd st S.adj.length capE) fr' := Or.inr ⟨hfr, le_refl _⟩
      exact ⟨hSubNum.frame_of_inside hout houtside2, hout⟩
    · have := hwf.capacities_len
      rw [hne _ (by omega) (by dsimp only [capPtrBase, partBase]; omega)]
      obtain ⟨hnum, hout⟩ := hS1.cap i hi_c
      exact ⟨hnum.frame_of_inside hout houtside2, hout⟩
  · intro v hv
    have hv_lt : v < S.adj.length := hwf.weights_len ▸ hv
    rw [hne _ (by dsimp only [wtPtrBase, capPtrBase]; omega)
      (by dsimp only [wtPtrBase, partBase]; omega)]
    obtain ⟨hnum, hout⟩ := hS1.wt v hv
    exact ⟨hnum.frame_of_inside hout houtside2, hout⟩
  · refine (Ops.holdsList_set hS1.part p t).frame fun a ha1 _ => ?_
    have hne_c : a ≠ capPtrBase st S.adj.length + idx := by
      dsimp only [partBase, capPtrBase] at ha1 ⊢; omega
    by_cases hap : a = partBase st S.adj.length + p
    · subst hap; rw [hmem2, Function.update_self, Function.update_self]
    · rw [hmem2, Function.update_of_ne hap, Function.update_of_ne hne_c, Function.update_of_ne hap]

/-- Helper: transfers `HoldsHeader` across any memory update agreeing on `[st, st + 16)` when the
header dimensions (`adj.length`, `alive.length`, `terminals.length`) are unchanged. -/
private theorem holdsHeader_of_eq {mem1 mem2 : ℕ → ℕ} {st ℓ capE : ℕ}
    {S S' : Algorithm.GLWState} (h : HoldsHeader mem1 st ℓ capE S)
    (hadj : S'.adj.length = S.adj.length) (halive : S'.alive.length = S.alive.length)
    (hterms : S'.terminals.length = S.terminals.length)
    (heq : ∀ d < 16, mem2 (st + d) = mem1 (st + d)) :
    HoldsHeader mem2 st ℓ capE S' :=
  ⟨(heq 0 (by decide)).trans (hadj ▸ h.n_eq), (heq 1 (by decide)).trans h.limb_width_eq,
   (heq 2 (by decide)).trans (halive ▸ h.alive_len_eq), (heq 3 (by decide)).trans h.alive_ptr_eq,
   (heq 4 (by decide)).trans (hadj ▸ h.is_alive_ptr_eq),
   (heq 5 (by decide)).trans (hterms ▸ h.k_eq),
   (heq 6 (by decide)).trans (hadj ▸ h.term_ptr_eq),
   (heq 7 (by decide)).trans (hadj ▸ h.is_term_ptr_eq),
   (heq 8 (by decide)).trans (hadj ▸ h.cap_ptr_eq),
   (heq 9 (by decide)).trans (hadj ▸ h.wt_ptr_eq),
   (heq 10 (by decide)).trans (hadj ▸ h.part_ptr_eq),
   (heq 11 (by decide)).trans (hadj ▸ h.off_ptr_eq),
   (heq 12 (by decide)).trans (hadj ▸ h.edge_ptr_eq),
   (heq 13 (by decide)).trans (hadj ▸ h.seen_ptr_eq),
   (heq 15 (by decide)).trans h.cap_edges_eq⟩

/-- Helper: lifts `contractStoreCapPartCode` after `Lib.SubNum` to `HoldsState`. -/
private theorem holdsState_after_sub_store {mem0 mem1 mem2 : ℕ → ℕ} {st ℓ capE fr p t : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hp : p < S.adj.length) (ht : t ∈ S.terminals)
    (hSubNum : HoldsNum mem1 fr ℓ
      (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
          List.idxOf_lt_length_of_mem ht) -
        S.weights.getD p 0))
    (hSubPre : ∀ a, a < fr → mem1 a = mem0 a)
    (hSubPost : ∀ a, fr + (encodeNum ℓ
        (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
            List.idxOf_lt_length_of_mem ht) -
          S.weights.getD p 0)).length ≤ a →
      mem1 a = 0)
    (hmem2 : mem2 = Function.update (Function.update mem1 (capPtrBase st S.adj.length +
        S.terminals.idxOf t) fr) (partBase st S.adj.length + p) t) :
    let idx := S.terminals.idxOf t
    let newCap := S.capacities[idx]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht) -
      S.weights.getD p 0
    let fr' := fr + (encodeNum ℓ newCap).length
    HoldsState mem2 st ℓ capE fr'
      { S with
        capacities := S.capacities.modify idx (· - S.weights.getD p 0)
        part := S.part.set p t } := by
  set idx := S.terminals.idxOf t
  have hidx_lt : idx < S.terminals.length := List.idxOf_lt_length_of_mem ht
  have hidx_c : idx < S.capacities.length := hwf.capacities_len.symm ▸ hidx_lt
  set newCap := S.capacities[idx]'hidx_c - S.weights.getD p 0
  set fr' := fr + (encodeNum ℓ newCap).length
  have hS1 : HoldsState mem1 st ℓ capE fr' S :=
    hS.frame_above_fr hwf (Nat.le_add_right _ _) hSubPre hSubPost
  have hTLen := hwf.terminals_length_le
  have hAlLen := hwf.alive_length_le
  have houtside2 : ∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → mem2 a = mem1 a :=
    fun a ha => by
    have hpne : a ≠ partBase st S.adj.length + p := by
      dsimp only [partBase, stateEnd] at ha ⊢; rcases ha with h | h <;> omega
    have hcne : a ≠ capPtrBase st S.adj.length + idx := by
      dsimp only [capPtrBase, stateEnd] at ha ⊢; rcases ha with h | h <;> omega
    rw [hmem2, Function.update_of_ne hpne, Function.update_of_ne hcne]
  have hne : ∀ a, a ≠ capPtrBase st S.adj.length + idx → a ≠ partBase st S.adj.length + p →
      mem2 a = mem1 a := fun a h1 h2 => by
    rw [hmem2, Function.update_of_ne h2, Function.update_of_ne h1]
  have hhdr : ∀ d < 16, mem2 (st + d) = mem1 (st + d) := fun d hd =>
    hne _ (by dsimp only [capPtrBase]; omega) (by dsimp only [partBase]; omega)
  obtain ⟨hCap2, hWt2, hPart2⟩ :=
    holdsCapWtPart_after_sub_store hwf hp ht hS1 hS.state_end_le hSubNum hmem2 houtside2 hne
  exact ⟨hS1.one_le_limb_width, hS1.edges_le_cap, hS1.state_end_le,
    holdsHeader_of_eq hS1.header rfl rfl rfl hhdr,
    hS1.alive.frame (fun a _ ha2 =>
      hne a (by dsimp only [aliveBase, capPtrBase] at ha2 ⊢; omega)
        (by dsimp only [aliveBase, partBase] at ha2 ⊢; omega)),
    fun v hv => (hne _ (by dsimp only [isAliveBase, capPtrBase] at hv ⊢; omega)
      (by dsimp only [isAliveBase, partBase] at hv ⊢; omega)).trans (hS1.is_alive v hv),
    hS1.terms.frame (fun a _ ha2 =>
      hne a (by dsimp only [termBase, capPtrBase] at ha2 ⊢; omega)
        (by dsimp only [termBase, partBase] at ha2 ⊢; omega)),
    fun v hv => (hne _ (by dsimp only [isTermBase, capPtrBase] at hv ⊢; omega)
      (by dsimp only [isTermBase, partBase] at hv ⊢; omega)).trans (hS1.is_term v hv),
    hCap2, hWt2, hPart2,
    hS1.csr.frame
      (fun u _ => hne _ (by dsimp only [offBase, capPtrBase]; omega)
        (by dsimp only [offBase, partBase]; omega))
      (fun q _ => hne _ (by dsimp only [edgeBase, capPtrBase]; omega)
        (by dsimp only [edgeBase, partBase]; omega)),
    fun v hv => by
      rw [hne _ (by dsimp only [seenBase, capPtrBase]; omega)
        (by dsimp only [seenBase, partBase]; omega), hhdr 14 (by decide)]
      exact hS1.seen_le v hv,
    fun a ha => (houtside2 a (Or.inr (le_trans hS1.state_end_le ha))).trans (hS1.zero_above a ha)⟩

/-- Helper: instantiates `Lib.SubNum.exec` on `d1.comap fNumSub` for `exec_contractSubPhase`. -/
private theorem subNum_call_spec {w st ℓ capE fr p t : ℕ} {S : Algorithm.GLWState}
    {s d1 : Data 21} (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hp : p < S.adj.length) (ht : t ∈ S.terminals)
    (hle : S.weights.getD p 0 ≤
      S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht))
    (hPowFit : Fits w (2 ^ ℓ))
    (hFrFit : Fits w (fr + 2 + (Nat.digits (2 ^ ℓ)
      (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
        List.idxOf_lt_length_of_mem ht))).length))
    (hd1Mem : d1.mem = s.mem) (hd1Fr : d1.regs rFr = fr)
    (hd1SubA : d1.regs rSubA = s.mem (capPtrBase st S.adj.length + S.terminals.idxOf t))
    (hd1SubB : d1.regs rSubB = s.mem (wtPtrBase st S.adj.length + p))
    (hd1SubL : d1.regs rSubL = ℓ) :
    let idx := S.terminals.idxOf t
    let c_t := S.capacities[idx]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht)
    let w_p := S.weights.getD p 0
    ∃ d2₀, ExecWithin w Lib.SubNum.program (d1.comap fNumSub) d2₀
        (28 * Lib.numDigits ((d1.comap fNumSub).regs Lib.SubNum.ell) c_t + 36) ∧
      Lib.SubNum.Spec (d1.comap fNumSub) d2₀ c_t w_p := by
  set idx := S.terminals.idxOf t
  have hidx_c : idx < S.capacities.length :=
    hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht
  set c_t := S.capacities[idx]'hidx_c
  set w_p := S.weights.getD p 0
  have hwp_eq : S.weights[p]'(hwf.weights_len.symm ▸ hp) = w_p := by
    dsimp only [w_p]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hwf.weights_len.symm ▸ hp),
      Option.getD_some]
  obtain ⟨hCapNum, hCapOut⟩ := hS.cap idx hidx_c
  obtain ⟨hWtNum, hWtOut⟩ := hS.wt p (hwf.weights_len.symm ▸ hp)
  have haFr : s.mem (capPtrBase st S.adj.length + idx) + 2 + Lib.numDigits ℓ c_t ≤ fr := by
    have hfr_le := hS.state_end_le; rw [length_encodeNum] at hCapOut
    dsimp only [Lib.numDigits, c_t, NumOutsideState, stateEnd] at hCapOut hfr_le ⊢
    rcases hCapOut with h1 | ⟨_, h2⟩ <;> omega
  have hbFr : s.mem (wtPtrBase st S.adj.length + p) + 2 + Lib.numDigits ℓ w_p ≤ fr := by
    have hfr_le := hS.state_end_le; rw [hwp_eq, length_encodeNum] at hWtOut
    dsimp only [Lib.numDigits, NumOutsideState, stateEnd] at hWtOut hfr_le ⊢
    rcases hWtOut with h1 | ⟨_, h2⟩ <;> omega
  exact Lib.SubNum.exec (w := w) (u := c_t) (v := w_p) (d1.comap fNumSub)
    (by rw [Data.comap_regs, show fNumSub Lib.SubNum.ell = rSubL from rfl,
      hd1SubL]; exact hS.one_le_limb_width)
    (by rw [Data.comap_regs, show fNumSub Lib.SubNum.ell = rSubL from rfl, hd1SubL]; exact hPowFit)
    hle
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs,
          show fNumSub Lib.SubNum.a = rSubA from rfl, show fNumSub Lib.SubNum.ell = rSubL from rfl,
          hd1Mem, hd1SubA, hd1SubL]; exact hCapNum)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs,
          show fNumSub Lib.SubNum.b = rSubB from rfl, show fNumSub Lib.SubNum.ell = rSubL from rfl,
          hd1Mem, hd1SubB, hd1SubL]; exact hwp_eq ▸ hWtNum)
    (by rw [Data.comap_regs, Data.comap_regs, Data.comap_regs,
          show fNumSub Lib.SubNum.a = rSubA from rfl, show fNumSub Lib.SubNum.ell = rSubL from rfl,
          show fNumSub Lib.SubNum.fr = rFr from rfl, hd1SubA, hd1SubL, hd1Fr]; exact haFr)
    (by rw [Data.comap_regs, Data.comap_regs, Data.comap_regs,
          show fNumSub Lib.SubNum.b = rSubB from rfl, show fNumSub Lib.SubNum.ell = rSubL from rfl,
          show fNumSub Lib.SubNum.fr = rFr from rfl, hd1SubB, hd1SubL, hd1Fr]; exact hbFr)
    (by rw [Data.comap_regs, Data.comap_regs,
          show fNumSub Lib.SubNum.fr = rFr from rfl, show fNumSub Lib.SubNum.ell = rSubL from rfl,
          hd1Fr, hd1SubL]; exact hFrFit)

/-- Helper: executes the multiword subtraction phase (`Lib.SubNum.program.rename fNumSub`) inside
`contractStepCode`. -/
private theorem exec_contractSubPhase {w st ℓ capE fr p t : ℕ} {S : Algorithm.GLWState}
    {s d1 : Data 21} (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hp : p < S.adj.length) (ht : t ∈ S.terminals)
    (hle : S.weights.getD p 0 ≤
      S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht))
    (hPowFit : Fits w (2 ^ ℓ))
    (hFrFit : Fits w (fr + 2 + (Nat.digits (2 ^ ℓ)
      (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
        List.idxOf_lt_length_of_mem ht))).length))
    (hd1Mem : d1.mem = s.mem) (hd1St : d1.regs rSt = st) (hd1P : d1.regs rP = p)
    (hd1T : d1.regs rT = t) (hd1Fr : d1.regs rFr = fr)
    (hd1CapSlot : d1.regs rCapSlot = capPtrBase st S.adj.length + S.terminals.idxOf t)
    (hd1SubA : d1.regs rSubA = s.mem (capPtrBase st S.adj.length + S.terminals.idxOf t))
    (hd1SubB : d1.regs rSubB = s.mem (wtPtrBase st S.adj.length + p))
    (hd1SubL : d1.regs rSubL = ℓ) :
    let idx := S.terminals.idxOf t
    let c_t := S.capacities[idx]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht)
    let w_p := S.weights.getD p 0
    let fr' := fr + (encodeNum ℓ (c_t - w_p)).length
    ∃ d2, ExecWithin w (Lib.SubNum.program.rename fNumSub) d1 d2
        (28 * (Nat.digits (2 ^ ℓ) c_t).length + 36) ∧
      d2.regs rSt = st ∧ d2.regs rP = p ∧ d2.regs rT = t ∧
      d2.regs rCapSlot = capPtrBase st S.adj.length + idx ∧
      d2.regs rSubOut = fr ∧ d2.regs rFr = fr' ∧
      HoldsNum d2.mem fr ℓ (c_t - w_p) ∧
      (∀ a, a < fr → d2.mem a = s.mem a) ∧ (∀ a, fr' ≤ a → d2.mem a = 0) := by
  set idx := S.terminals.idxOf t
  have hidx_c : idx < S.capacities.length :=
    hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht
  set c_t := S.capacities[idx]'hidx_c
  set w_p := S.weights.getD p 0
  set fr' := fr + (encodeNum ℓ (c_t - w_p)).length
  have hSubSpec := subNum_call_spec hwf hS hp ht hle hPowFit hFrFit hd1Mem hd1Fr
    hd1SubA hd1SubB hd1SubL
  obtain ⟨d2, hd2Exec, hSubP, hd2Frame⟩ := ExecWithin.rename_post fNumSub_inj hSubSpec
  have hkeep : ∀ r : Fin 21, r = rSt ∨ r = rP ∨ r = rT ∨ r = rCapSlot → d2.regs r = d1.regs r :=
    fun r hr => hd2Frame r fun j hj => by
      rcases hr with rfl | rfl | rfl | rfl <;>
        (unfold fNumSub at hj; split_ifs at hj <;> simp only [Fin.ext_iff] at hj <;> omega)
  have hd2Fr : d2.regs rFr = fr' := by
    have h := hSubP.fr_eq
    simp only [Data.comap_regs, show fNumSub Lib.SubNum.fr = rFr from rfl,
      show fNumSub Lib.SubNum.ell = rSubL from rfl, hd1Fr, hd1SubL] at h
    dsimp only [fr']; rw [length_encodeNum]; dsimp only [Lib.numDigits, c_t, w_p, idx] at h ⊢; omega
  have hsubT : (d1.comap fNumSub).regs Lib.SubNum.ell = ℓ := by
    rw [Data.comap_regs, show fNumSub Lib.SubNum.ell = rSubL from rfl, hd1SubL]
  refine ⟨d2, hd2Exec.mono (by rw [hsubT]; dsimp only [Lib.numDigits, c_t, idx]; omega),
    (hkeep _ (Or.inl rfl)).trans hd1St, (hkeep _ (Or.inr (Or.inl rfl))).trans hd1P,
    (hkeep _ (Or.inr (Or.inr (Or.inl rfl)))).trans hd1T,
    (hkeep _ (Or.inr (Or.inr (Or.inr rfl)))).trans hd1CapSlot,
    by simpa only [Data.comap_regs, show fNumSub Lib.SubNum.outAddr = rSubOut from rfl,
      show fNumSub Lib.SubNum.fr = rFr from rfl, hd1Fr] using hSubP.out_eq, hd2Fr,
    by simpa only [Data.comap_mem, Data.comap_regs, show fNumSub Lib.SubNum.fr = rFr from rfl,
      show fNumSub Lib.SubNum.ell = rSubL from rfl, hd1Fr, hd1SubL] using hSubP.holds,
    fun a ha => (hSubP.frame.eq_of_lt (by rw [Data.comap_regs,
      show fNumSub Lib.SubNum.fr = rFr from rfl, hd1Fr]; exact ha)).trans (congrFun hd1Mem a),
    fun a ha => hSubP.zeroAbove (fun q hq => by
      rw [Data.comap_mem, hd1Mem]
      rw [Data.comap_regs, show fNumSub Lib.SubNum.fr = rFr from rfl, hd1Fr] at hq
      exact hS.zero_above q hq) a
      (by rw [Data.comap_regs, show fNumSub Lib.SubNum.fr = rFr from rfl, hd2Fr]; exact ha)⟩

/-- Helper: executes `eraseFromAliveCode` followed by `contractCSRCode` inside
`contractStepCode`, lifting the held state to `S.contract p t`. -/
private theorem exec_contractEraseCSRPhase {w st ℓ capE fr' p t : ℕ} {S : Algorithm.GLWState}
    {d3 : Data 21} (hwf : StateWellFormed S) (hnd : ∀ row ∈ S.adj, row.Nodup)
    (hp : p < S.adj.length) (hfitFr' : Fits w fr')
    (hS3 : HoldsState d3.mem st ℓ capE fr'
      { S with
        capacities := S.capacities.modify (S.terminals.idxOf t) (· - S.weights.getD p 0)
        part := S.part.set p t })
    (hd3St : d3.regs rSt = st) (hd3P : d3.regs rP = p) (hd3T : d3.regs rT = t)
    (hd3Fr : d3.regs rFr = fr') :
    ∃ d5, ExecWithin w
        (Code.seq (Ops.eraseFromAliveCode.rename fEraseAlive)
          (Ops.contractCSRCode.rename fContractCSR))
        d3 d5 (24 * S.adj.length + 18 * Algorithm.numEdges S.adj + 46) ∧
      d5.regs rFr = fr' ∧ d5.regs rSt = st ∧
      HoldsState d5.mem st ℓ capE fr' (S.contract p t) := by
  set idx := S.terminals.idxOf t
  set w_p := S.weights.getD p 0
  have hwf3 : StateWellFormed { S with
      capacities := S.capacities.modify idx (· - w_p)
      part := S.part.set p t } :=
    ⟨hwf.alive_nodup, hwf.alive_lt, hwf.terminals_nodup, hwf.terminals_lt,
     by rw [List.length_modify, hwf.capacities_len], hwf.weights_len,
     by rw [List.length_set, hwf.part_len], hwf.adj_lt⟩
  obtain ⟨d4, hd4Exec, ⟨hALen4, hAlive4, hIsA4, hOut4, hd4St, hd4P⟩, hd4Frame⟩ :=
    ExecWithin.rename_post fEraseAlive_inj
      (Ops.eraseFromAliveCode_spec hwf3 hS3 hp hfitFr' hd3St hd3P)
  have hd4T : d4.regs rT = t :=
    (hd4Frame rT fun j hj => by unfold fEraseAlive at hj; split_ifs at hj <;>
      simp only [Fin.ext_iff] at hj <;> omega).trans hd3T
  have hd4Fr : d4.regs rFr = fr' :=
    (hd4Frame rFr fun j hj => by unfold fEraseAlive at hj; split_ifs at hj <;>
      simp only [Fin.ext_iff] at hj <;> omega).trans hd3Fr
  obtain ⟨hS4, _⟩ := Ops.holdsState_of_eraseFromAlive hwf3 hS3 hp hALen4 hAlive4 hIsA4 hOut4
  have hwf4 : StateWellFormed { S with
      alive := S.alive.erase p
      capacities := S.capacities.modify idx (· - w_p)
      part := S.part.set p t } :=
    ⟨hwf.alive_nodup.erase p, fun x hx => hwf.alive_lt x (List.mem_of_mem_erase hx),
     hwf3.terminals_nodup, hwf3.terminals_lt, hwf3.capacities_len, hwf3.weights_len,
     hwf3.part_len, hwf3.adj_lt⟩
  obtain ⟨d5, hd5Exec, ⟨hCSR5, hOut5, hd5St, _, _⟩, hd5Frame⟩ :=
    ExecWithin.rename_post fContractCSR_inj
      (Ops.contractCSRCode_spec (S := { S with
          alive := S.alive.erase p
          capacities := S.capacities.modify idx (· - w_p)
          part := S.part.set p t })
        hnd hS4 hfitFr' hd4St hd4P hd4T)
  have hd5Fr : d5.regs rFr = fr' :=
    (hd5Frame rFr fun j hj => by unfold fContractCSR at hj; split_ifs at hj <;>
      simp only [Fin.ext_iff] at hj <;> omega).trans hd4Fr
  have hframe5 : ∀ q, q < offBase st S.adj.length ∨ stateEnd st S.adj.length capE ≤ q →
      d5.mem q = d4.mem q := fun q hq =>
    hOut5 q (by
      have hce : Algorithm.numEdges S.adj ≤ capE := hS3.edges_le_cap
      dsimp only [edgeBase, stateEnd] at hq ⊢
      rcases hq with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega))
  have hS5 : HoldsState d5.mem st ℓ capE fr' (S.contract p t) :=
    Ops.HoldsState.with_csr hwf4 hS4 (Ops.contractInto_length S.adj p t)
      (Nat.le_trans (Ops.numEdges_contractInto_le S.adj p t) hS3.edges_le_cap) hCSR5 hframe5
  have hAlLen := hwf.alive_length_le
  exact ⟨d5, (hd4Exec.seq hd5Exec).mono (by dsimp only; omega), hd5Fr, hd5St, hS5⟩

/-- Postcondition of `contractStepCode`: `rFr` advances to `fr'`, `rSt` is preserved, and memory
holds `S.contract p t` at frontier `fr'`. -/
structure ContractStepPost (st ℓ capE fr' p t : ℕ) (S : Algorithm.GLWState) (y : Data 21) :
    Prop where
  /-- Frontier register `rFr` equals `fr'`. -/
  regs_rFr_eq : y.regs rFr = fr'
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Updated memory holds `S.contract p t` with frontier `fr'`. -/
  holdsState : HoldsState y.mem st ℓ capE fr' (S.contract p t)

/-- Specification of `contractStepCode`: updates a held state at `rSt` to `S.contract p t` in
`32 * n + 18 * m + 28 * d_{c_t} + 114` instructions, requiring only `Fits w (2 ^ ℓ)`. -/
theorem contractStepCode_spec {w st ℓ capE fr p t : ℕ} {S : Algorithm.GLWState} {s : Data 21}
    (hwf : StateWellFormed S) (hnd : ∀ row ∈ S.adj, row.Nodup)
    (hS : HoldsState s.mem st ℓ capE fr S)
    (hp : p < S.adj.length) (ht : t ∈ S.terminals)
    (hle : S.weights.getD p 0 ≤
      S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht))
    (hPowFit : Fits w (2 ^ ℓ))
    (hFrFit : Fits w (fr + 2 + (Nat.digits (2 ^ ℓ)
      (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
        List.idxOf_lt_length_of_mem ht))).length))
    (hrSt : s.regs rSt = st) (hrP : s.regs rP = p) (hrT : s.regs rT = t)
    (hrFr : s.regs rFr = fr) :
    let idx := S.terminals.idxOf t
    let c_t := S.capacities[idx]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht)
    let fr' := fr + (encodeNum ℓ (c_t - S.weights.getD p 0)).length
    ∃ y, ExecWithin w contractStepCode s y
        (32 * S.adj.length + 18 * Algorithm.numEdges S.adj +
          28 * (Nat.digits (2 ^ ℓ) c_t).length + 114) ∧
      ContractStepPost st ℓ capE fr' p t S y := by
  set idx := S.terminals.idxOf t
  have hidx_c : idx < S.capacities.length :=
    hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht
  set c_t := S.capacities[idx]'hidx_c
  set w_p := S.weights.getD p 0
  set fr' := fr + (encodeNum ℓ (c_t - w_p)).length
  have hTLen := hwf.terminals_length_le
  have hfitFr : Fits w fr := hFrFit.of_le (by omega)
  have hdig_le : (Nat.digits (2 ^ ℓ) (c_t - w_p)).length ≤ (Nat.digits (2 ^ ℓ) c_t).length :=
    digits_length_mono (two_le_two_pow hS.one_le_limb_width) (Nat.sub_le _ _)
  have hfitFr' : Fits w fr' := hFrFit.of_le (by dsimp only [fr']; rw [length_encodeNum]; omega)
  obtain ⟨d1, hd1Exec, hd1Mem, hd1St, hd1P, hd1T, hd1Fr, hd1CapSlot, hd1SubA, hd1SubB, hd1SubL⟩ :=
    contractPrepSubCode_spec hwf hS hp ht hfitFr hrSt hrP hrT hrFr
  obtain ⟨d2, hd2Exec, hd2St, hd2P, hd2T, hd2CapSlot, hd2Out, hd2Fr, hSubNum, hSubPre, hSubPost⟩ :=
    exec_contractSubPhase hwf hS hp ht hle hPowFit hFrFit hd1Mem hd1St hd1P hd1T hd1Fr
      hd1CapSlot hd1SubA hd1SubB hd1SubL
  have hfr_st : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hfa10 : Fits w (st + 10) := hfitFr.of_le (by dsimp only [stateEnd] at hfr_st; omega)
  have hf10 : Fits w 10 := hfitFr.of_le (by dsimp only [stateEnd] at hfr_st; omega)
  have hfPartP : Fits w (partBase st S.adj.length + p) :=
    hfitFr.of_le (by dsimp only [partBase, stateEnd] at hfr_st ⊢; omega)
  have hmem_partPtr : d2.mem (st + 10) = partBase st S.adj.length :=
    (hSubPre _ (by dsimp only [stateEnd] at hfr_st; omega)).trans hS.header.part_ptr_eq
  have hne_10_cap : st + 10 ≠ capPtrBase st S.adj.length + idx := by dsimp only [capPtrBase]; omega
  obtain ⟨d3, hd3Exec, hd3Mem, hd3St, hd3P, hd3T, hd3Fr⟩ :
      ∃ d3, ExecWithin w Ops.contractStoreCapPartCode d2 d3 6 ∧
        d3.mem = Function.update (Function.update d2.mem (capPtrBase st S.adj.length + idx) fr)
          (partBase st S.adj.length + p) t ∧
        d3.regs rSt = st ∧ d3.regs rP = p ∧ d3.regs rT = t ∧ d3.regs rFr = fr' := by
    refine WP.exists_execWithin ?_; unfold Ops.contractStoreCapPartCode
    wram_exec [hd2St, hd2P, hd2T, hd2Fr, hd2CapSlot, hd2Out, hmem_partPtr, hne_10_cap,
      hf10, hfa10, hfPartP]
    exact ⟨by wram_simp; rfl, by wram_simp [hd2St], by wram_simp [hd2P], by wram_simp [hd2T],
      by wram_simp [hd2Fr]; rfl⟩
  have hS3 := holdsState_after_sub_store hwf hS hp ht hSubNum hSubPre hSubPost hd3Mem
  obtain ⟨d5, hd45Exec, hd5Fr, hd5St, hS5⟩ :=
    exec_contractEraseCSRPhase hwf hnd hp hfitFr' hS3 hd3St hd3P hd3T hd3Fr
  exact ⟨d5, (hd1Exec.seq (hd2Exec.seq (hd3Exec.seq hd45Exec))).mono (by omega),
    ⟨hd5Fr, hd5St, hS5⟩⟩

end ContractStep

/-! ## Reusable front-end prefix specifications for `stepCode` -/

section StepPrefixes

open StepReg

/-- Updating register `a` leaves any register `b` with `a.1 ≠ b.1` unchanged. -/
theorem set_regs_ne {F : FlowOracle} {C : StepCallees}
    {a b : Fin (stepRegs F C)} (h : a.1 ≠ b.1) (x : Data (stepRegs F C)) (v : ℕ) :
    (x.set a v).regs b = x.regs b :=
  Function.update_of_ne (fun hab => h (congrArg Fin.val hab.symm)) _ _

/-- Updating register `a` sets `a` to `v`. -/
theorem set_regs_self {F : FlowOracle} {C : StepCallees}
    (a : Fin (stepRegs F C)) (x : Data (stepRegs F C)) (v : ℕ) :
    (x.set a v).regs a = v :=
  Function.update_self _ _ _

/-- Postcondition after the zero-capacity test prefix of `stepCode`. -/
structure StepPrefixPost (F : FlowOracle) (C : StepCallees) (st fr : ℕ)
    (S : Algorithm.GLWState) (mem0 : ℕ → ℕ) (z : Data (stepRegs F C)) : Prop where
  /-- Memory is unchanged. -/
  mem_eq : z.mem = mem0
  /-- `rSt` is preserved. -/
  regs_rSt_eq : z.regs (rSt F C) = st
  /-- `rFr` is preserved. -/
  regs_rFr_eq : z.regs (rFr F C) = fr
  /-- `rZero` holds `0`. -/
  regs_rZero_eq : z.regs (rZero F C) = 0
  /-- `rOne` holds `1`. -/
  regs_rOne_eq : z.regs (rOne F C) = 1
  /-- `rFound` and `rArg1` match `S.capacities.findIdx? (· = 0)`. -/
  zero_cap : match S.capacities.findIdx? (· = 0) with
    | none => z.regs (rFound F C) = 0
    | some i => z.regs (rFound F C) = 1 ∧ z.regs (rArg1 F C) = i

/-- Helper: execute the first 3 instructions of `stepCode` (`rZero ← 0; rOne ← 1; copy st`). -/
private theorem exec_stepSetup (F : FlowOracle) (C : StepCallees) {w st fr : ℕ}
    {x : Data (stepRegs F C)} (hf1 : Fits w 1)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr) :
    let sb := smallBank F C (by decide : 11 ≤ 23)
    ∃ z, ExecWithin (B := .standard) w
        (Code.seq (.op (.const (rZero F C) 0)) <|
         Code.seq (.op (.const (rOne F C) 1)) <|
         .op (.copy (sb Ops.FindZeroCapReg.rSt) (rSt F C))) x z 3 ∧
      z.mem = x.mem ∧ z.regs (rSt F C) = st ∧ z.regs (rFr F C) = fr ∧
      z.regs (rZero F C) = 0 ∧ z.regs (rOne F C) = 1 ∧
      z.regs (sb Ops.FindZeroCapReg.rSt) = st := by
  intro sb
  have hf0 : Fits w 0 := hf1.of_le (Nat.zero_le 1)
  let z1 := x.set (rZero F C) 0
  let z2 := z1.set (rOne F C) 1
  let z3 := z2.set (sb Ops.FindZeroCapReg.rSt) (z2.regs (rSt F C))
  have h01 : ExecWithin (B := .standard) w (.op (.const (rZero F C) 0)) x z1 1 :=
    ExecWithin.const hf0
  have h12 : ExecWithin (B := .standard) w (.op (.const (rOne F C) 1)) z1 z2 1 :=
    ExecWithin.const hf1
  have h23 : ExecWithin (B := .standard) w (.op (.copy (sb Ops.FindZeroCapReg.rSt) (rSt F C)))
      z2 z3 1 := ExecWithin.copy
  have hz2St : z2.regs (rSt F C) = st := by
    dsimp only [z2, z1]
    rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega), hrSt]
  refine ⟨z3, (h01.seq (h12.seq h23)).mono (by omega), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [z3]; rw [set_regs_ne (by simp only [sb, smallBank]; omega), hz2St]
  · dsimp only [z3, z2, z1]
    rw [set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega), hrFr]
  · dsimp only [z3, z2, z1]
    rw [set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by dsimp only; omega), set_regs_self]
  · dsimp only [z3, z2]
    rw [set_regs_ne (by simp only [sb, smallBank]; omega), set_regs_self]
  · dsimp only [z3]; rw [set_regs_self, hz2St]

/-- Helper: extracts the `findZeroCapCode` outputs from `smallBank` into `(rFound, rArg1)` while
preserving `(rSt, rFr, rZero, rOne)` and memory. -/
private theorem exec_copyZeroCapResult (F : FlowOracle) (C : StepCallees) {w st fr : ℕ}
    {S : Algorithm.GLWState} {mem0 : ℕ → ℕ} {z2 : Data (stepRegs F C)}
    (h2Mem : z2.mem = mem0) (h2St : z2.regs (rSt F C) = st) (h2Fr : z2.regs (rFr F C) = fr)
    (h2Zero : z2.regs (rZero F C) = 0) (h2One : z2.regs (rOne F C) = 1)
    (h2Res : let sb := smallBank F C (by decide : 11 ≤ 23)
      match S.capacities.findIdx? (· = 0) with
      | none => z2.regs (sb Ops.FindZeroCapReg.rFound) = 0
      | some i => z2.regs (sb Ops.FindZeroCapReg.rFound) = 1 ∧
          z2.regs (sb Ops.FindZeroCapReg.rIdx) = i) :
    let sb := smallBank F C (by decide : 11 ≤ 23)
    ∃ z4, ExecWithin (B := .standard) w
        (Code.seq (.op (.copy (rFound F C) (sb Ops.FindZeroCapReg.rFound))) <|
         .op (.copy (rArg1 F C) (sb Ops.FindZeroCapReg.rIdx))) z2 z4 2 ∧
      StepPrefixPost F C st fr S mem0 z4 := by
  intro sb
  let z3 := z2.set (rFound F C) (z2.regs (sb Ops.FindZeroCapReg.rFound))
  let z4 := z3.set (rArg1 F C) (z3.regs (sb Ops.FindZeroCapReg.rIdx))
  have hkeep : ∀ r : Fin (stepRegs F C), r.1 < 4 → z4.regs r = z2.regs r := fun r hr => by
    dsimp only [z4, z3]
    rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega)]
  refine ⟨z4, (ExecWithin.copy).seq ExecWithin.copy, h2Mem,
    (hkeep _ (by dsimp only; omega)).trans h2St, (hkeep _ (by dsimp only; omega)).trans h2Fr,
    (hkeep _ (by dsimp only; omega)).trans h2Zero, (hkeep _ (by dsimp only; omega)).trans h2One, ?_⟩
  cases hcase : S.capacities.findIdx? (· = 0) with
  | none =>
    rw [hcase] at h2Res; dsimp only [z4, z3]
    rw [set_regs_ne (by dsimp only; omega), set_regs_self]; exact h2Res
  | some i =>
    rw [hcase] at h2Res; obtain ⟨hF, hI⟩ := h2Res
    exact ⟨by dsimp only [z4, z3]; rw [set_regs_ne (by dsimp only; omega), set_regs_self]; exact hF,
      by dsimp only [z4, z3]; rw [set_regs_self, set_regs_ne (by simp only [sb, smallBank]; omega)]
         exact hI⟩

/-- Executes the zero-capacity test prefix of `stepCode` in `12 * S.terminals.length + 18`
instructions, returning `StepPrefixPost`. -/
theorem exec_stepPrefix (F : FlowOracle) (C : StepCallees) {w st ℓ capE fr : ℕ}
    {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (hwf : StateWellFormed S) (hS : HoldsState x.mem st ℓ capE fr S) (hfit : Fits w fr)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr) :
    let sb := smallBank F C (by decide : 11 ≤ 23)
    ∃ z, ExecWithin (B := .standard) w
        (Code.seq (.op (.const (rZero F C) 0)) <|
         Code.seq (.op (.const (rOne F C) 1)) <|
         Code.seq (.op (.copy (sb Ops.FindZeroCapReg.rSt) (rSt F C))) <|
         Code.seq (Ops.findZeroCapCode.rename sb) <|
         Code.seq (.op (.copy (rFound F C) (sb Ops.FindZeroCapReg.rFound))) <|
         .op (.copy (rArg1 F C) (sb Ops.FindZeroCapReg.rIdx)))
        x z (12 * S.terminals.length + 18) ∧
      StepPrefixPost F C st fr S x.mem z := by
  intro sb
  have hf1 : Fits w 1 :=
    hfit.of_le (by have := hS.state_end_le; dsimp only [stateEnd] at this; omega)
  obtain ⟨z1, h1Exec, h1Mem, h1St, h1Fr, h1Zero, h1One, h1SbSt⟩ :=
    exec_stepSetup F C hf1 hrSt hrFr
  obtain ⟨z2, h2Exec, h2Post, h2Frame⟩ :=
    ExecWithin.rename_post (smallBank_inj F C (by decide : 11 ≤ 23))
      (Ops.findZeroCapCode_spec (s := z1.comap sb) hwf (by rw [Data.comap_mem, h1Mem]; exact hS)
        hfit (by rw [Data.comap_regs]; exact h1SbSt))
  have h2Cal : ∀ r : Fin (stepRegs F C), r.1 < 4 → z2.regs r = z1.regs r := fun r hr =>
    h2Frame r fun j => smallBank_ne_caller F C _ j (by omega)
  obtain ⟨z4, h34, hPost⟩ := exec_copyZeroCapResult F C (h2Post.mem_eq.trans h1Mem)
    ((h2Cal _ (by dsimp only; omega)).trans h1St) ((h2Cal _ (by dsimp only; omega)).trans h1Fr)
    ((h2Cal _ (by dsimp only; omega)).trans h1Zero) ((h2Cal _ (by dsimp only; omega)).trans h1One)
    h2Post.result
  refine ⟨z4, ?_, hPost⟩
  obtain ⟨_, _, he1⟩ := h1Exec
  cases he1 with
  | seq ha hbc =>
    cases hbc with
    | seq hb hc =>
      exact (ha.within.seq (hb.within.seq (hc.within.seq (h2Exec.seq h34)))).mono (by omega)

/-- Postcondition after the leaf-test prefix of `leafOrMatchCode`. -/
structure LeafPrefixPost (F : FlowOracle) (C : StepCallees) (st fr : ℕ)
    (S : Algorithm.GLWState) (mem0 : ℕ → ℕ) (z : Data (stepRegs F C)) : Prop where
  /-- Memory is unchanged. -/
  mem_eq : z.mem = mem0
  /-- `rSt` is preserved. -/
  regs_rSt_eq : z.regs (rSt F C) = st
  /-- `rFr` is preserved. -/
  regs_rFr_eq : z.regs (rFr F C) = fr
  /-- `rZero` holds `0`. -/
  regs_rZero_eq : z.regs (rZero F C) = 0
  /-- `rOne` holds `1`. -/
  regs_rOne_eq : z.regs (rOne F C) = 1
  /-- `rFound`, `rArg1`, and `rArg2` match `Algorithm.findLeaf`. -/
  leaf : match Algorithm.findLeaf S.adj S.terminals S.nonterminals with
    | none => z.regs (rFound F C) = 0
    | some p => z.regs (rFound F C) = 1 ∧ z.regs (rArg1 F C) = p ∧
        z.regs (rArg2 F C) = (S.adj.getD p []).headD 0

/-- Helper: extracts the `findLeafCode` outputs from `smallBank` into `(rFound, rArg1, rArg2)`
while preserving `(rSt, rFr, rZero, rOne)` and memory. -/
private theorem exec_copyLeafResult (F : FlowOracle) (C : StepCallees) {w st fr : ℕ}
    {S : Algorithm.GLWState} {mem0 : ℕ → ℕ} {z2 : Data (stepRegs F C)}
    (h2Mem : z2.mem = mem0) (h2St : z2.regs (rSt F C) = st) (h2Fr : z2.regs (rFr F C) = fr)
    (h2Zero : z2.regs (rZero F C) = 0) (h2One : z2.regs (rOne F C) = 1)
    (h2Res : let sb := smallBank F C (by decide : 14 ≤ 23)
      match Algorithm.findLeaf S.adj S.terminals S.nonterminals with
      | none => z2.regs (sb Ops.FindLeafReg.rFound) = 0
      | some p => z2.regs (sb Ops.FindLeafReg.rFound) = 1 ∧
          z2.regs (sb Ops.FindLeafReg.rLeaf) = p ∧
          z2.regs (sb Ops.FindLeafReg.rTarget) = (S.adj.getD p []).headD 0) :
    let sb := smallBank F C (by decide : 14 ≤ 23)
    ∃ z5, ExecWithin (B := .standard) w
        (Code.seq (.op (.copy (rFound F C) (sb Ops.FindLeafReg.rFound))) <|
         Code.seq (.op (.copy (rArg1 F C) (sb Ops.FindLeafReg.rLeaf))) <|
         .op (.copy (rArg2 F C) (sb Ops.FindLeafReg.rTarget))) z2 z5 3 ∧
      LeafPrefixPost F C st fr S mem0 z5 := by
  intro sb
  let z3 := z2.set (rFound F C) (z2.regs (sb Ops.FindLeafReg.rFound))
  let z4 := z3.set (rArg1 F C) (z3.regs (sb Ops.FindLeafReg.rLeaf))
  let z5 := z4.set (rArg2 F C) (z4.regs (sb Ops.FindLeafReg.rTarget))
  have hkeep : ∀ r : Fin (stepRegs F C), r.1 < 4 → z5.regs r = z2.regs r := fun r hr => by
    dsimp only [z5, z4, z3]
    rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega),
      set_regs_ne (by dsimp only; omega)]
  refine ⟨z5, (ExecWithin.copy).seq ((ExecWithin.copy).seq ExecWithin.copy), h2Mem,
    (hkeep _ (by dsimp only; omega)).trans h2St, (hkeep _ (by dsimp only; omega)).trans h2Fr,
    (hkeep _ (by dsimp only; omega)).trans h2Zero, (hkeep _ (by dsimp only; omega)).trans h2One, ?_⟩
  cases hcase : Algorithm.findLeaf S.adj S.terminals S.nonterminals with
  | none =>
    rw [hcase] at h2Res; dsimp only [z5, z4, z3]
    rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega), set_regs_self]
    exact h2Res
  | some p =>
    rw [hcase] at h2Res; obtain ⟨hF, hL, hT⟩ := h2Res; refine ⟨?_, ?_, ?_⟩
    · dsimp only [z5, z4, z3]
      rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega), set_regs_self]
      exact hF
    · dsimp only [z5, z4, z3]
      rw [set_regs_ne (by dsimp only; omega), set_regs_self,
        set_regs_ne (by simp only [sb, smallBank]; omega)]
      exact hL
    · dsimp only [z5, z4, z3]
      rw [set_regs_self, set_regs_ne (by simp only [sb, smallBank]; omega),
        set_regs_ne (by simp only [sb, smallBank]; omega)]
      exact hT

/-- Executes the leaf-test prefix of `leafOrMatchCode` in `23 * S.alive.length + 27` instructions,
returning `LeafPrefixPost`. -/
theorem exec_findLeafPrefix (F : FlowOracle) (C : StepCallees) {w st ℓ capE fr : ℕ}
    {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (hwf : StateWellFormed S) (hS : HoldsState x.mem st ℓ capE fr S) (hfit : Fits w fr)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hrZero : x.regs (rZero F C) = 0) (hrOne : x.regs (rOne F C) = 1) :
    let sb := smallBank F C (by decide : 14 ≤ 23)
    ∃ z, ExecWithin (B := .standard) w
        (Code.seq (.op (.copy (sb Ops.FindLeafReg.rSt) (rSt F C))) <|
         Code.seq (Ops.findLeafCode.rename sb) <|
         Code.seq (.op (.copy (rFound F C) (sb Ops.FindLeafReg.rFound))) <|
         Code.seq (.op (.copy (rArg1 F C) (sb Ops.FindLeafReg.rLeaf))) <|
         .op (.copy (rArg2 F C) (sb Ops.FindLeafReg.rTarget)))
        x z (23 * S.alive.length + 27) ∧
      LeafPrefixPost F C st fr S x.mem z := by
  intro sb
  let z1 := x.set (sb Ops.FindLeafReg.rSt) (x.regs (rSt F C))
  have h1Exec : ExecWithin (B := .standard) w (.op (.copy (sb Ops.FindLeafReg.rSt) (rSt F C)))
      x z1 1 := ExecWithin.copy
  have hsbCaller : ∀ r : Fin (stepRegs F C), r.1 < 18 → z1.regs r = x.regs r := fun r hr =>
    set_regs_ne (by simp only [sb, smallBank]; omega) _ _
  obtain ⟨z2, h2Exec, h2Post, h2Frame⟩ :=
    ExecWithin.rename_post (smallBank_inj F C (by decide : 14 ≤ 23))
      (Ops.findLeafCode_spec (s := z1.comap sb) hwf hS hfit
        (by rw [Data.comap_regs]; dsimp only [z1]; rw [set_regs_self, hrSt]))
  have h2Mem := h2Post.mem_eq
  have h2Res := h2Post.result
  have h2Keep : ∀ r : Fin (stepRegs F C), r.1 < 18 → z2.regs r = x.regs r := fun r hr =>
    (h2Frame r fun j => smallBank_ne_caller F C _ j hr).trans (hsbCaller r hr)
  obtain ⟨z5, h35, hpost⟩ := exec_copyLeafResult F C h2Mem
    ((h2Keep _ (by dsimp only; omega)).trans hrSt)
    ((h2Keep _ (by dsimp only; omega)).trans hrFr)
    ((h2Keep _ (by dsimp only; omega)).trans hrZero)
    ((h2Keep _ (by dsimp only; omega)).trans hrOne) h2Res
  exact ⟨z5, (h1Exec.seq (h2Exec.seq h35)).mono (by omega), hpost⟩

end StepPrefixes

/-! ## Operation (i): zero-capacity terminal removal (`removeTerminal`) -/

section CaseRemoveTerm

open StepReg

/-- Helper: execute `removeTermBranchCode` on `(rSt = st, rArg1 = i)`. -/
private theorem exec_removeTermBranch (F : FlowOracle) (C : StepCallees) {w st ℓ capE fr i : ℕ}
    {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (hwf : StateWellFormed S) (hS : HoldsState x.mem st ℓ capE fr S)
    (hi : i < S.terminals.length) (hfit : Fits w fr)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hrIdx : x.regs (rArg1 F C) = i) :
    ∃ y, ExecWithin w (removeTermBranchCode F C) x y
        (34 * S.adj.length + 11 * Algorithm.numEdges S.adj + 67) ∧
      HoldsState y.mem st ℓ capE fr (S.removeTerminal i) ∧
      y.regs (rSt F C) = st ∧ y.regs (rFr F C) = fr := by
  let sb := smallBank F C (by decide : 15 ≤ 23)
  let z1 := x.set (sb Ops.RemoveTermReg.rSt) (x.regs (rSt F C))
  let z2 := z1.set (sb Ops.RemoveTermReg.rIdx) (z1.regs (rArg1 F C))
  have h12 : ExecWithin (B := .standard) w
      (Code.seq (.op (.copy (sb Ops.RemoveTermReg.rSt) (rSt F C))) <|
       .op (.copy (sb Ops.RemoveTermReg.rIdx) (rArg1 F C))) x z2 2 :=
    (ExecWithin.copy).seq ExecWithin.copy
  have hz2St : z2.regs (sb Ops.RemoveTermReg.rSt) = st := by
    dsimp only [z2, z1]
    rw [set_regs_ne (by simp only [sb, smallBank]; omega), set_regs_self, hrSt]
  have hz2Idx : z2.regs (sb Ops.RemoveTermReg.rIdx) = i := by
    dsimp only [z2, z1]
    rw [set_regs_self, set_regs_ne (by simp only [sb, smallBank]; omega), hrIdx]
  obtain ⟨y, hyExec, ⟨hS', _, _, _⟩, hyFrame⟩ :=
    ExecWithin.rename_post (smallBank_inj F C (by decide : 15 ≤ 23))
      (Ops.removeTerminalCode_spec (s := z2.comap sb) hwf hS hi hfit hz2St hz2Idx)
  have hySt : y.regs (rSt F C) = st :=
    (hyFrame _ fun j => smallBank_ne_caller F C _ j (by dsimp only; omega)).trans (by
      dsimp only [z2, z1]
      rw [set_regs_ne (by simp only [sb, smallBank]; omega),
        set_regs_ne (by simp only [sb, smallBank]; omega), hrSt])
  have hyFr : y.regs (rFr F C) = fr :=
    (hyFrame _ fun j => smallBank_ne_caller F C _ j (by dsimp only; omega)).trans (by
      dsimp only [z2, z1]
      rw [set_regs_ne (by simp only [sb, smallBank]; omega),
        set_regs_ne (by simp only [sb, smallBank]; omega), hrFr])
  have hfull : ExecWithin w (removeTermBranchCode F C) x y
      (34 * S.adj.length + 11 * Algorithm.numEdges S.adj + 67) := by
    unfold removeTermBranchCode
    obtain ⟨_, _, he12⟩ := h12
    cases he12 with
    | seq ha hb => exact (ha.within.seq (hb.within.seq hyExec)).mono (by omega)
  exact ⟨y, hfull, hS', hySt, hyFr⟩

/-- Helper: time-bound accounting for Operation (i) (`removeTerminal`). -/
private theorem removeTerm_time_le {I : WeightedInstance} {S : Algorithm.GLWState} {cStep : ℕ}
    (hwf : StateWellFormed S) (hinv : GLWInv I S) (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hcStep : 100 ≤ cStep) :
    ((12 * S.terminals.length + 34 * S.adj.length + 11 * Algorithm.numEdges S.adj + 86 : ℕ) : ℝ) ≤
      (cStep : ℝ) * ((I.n : ℝ) + I.m + 1 +
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) := by
  have hTle : 12 * S.terminals.length + 34 * S.adj.length + 11 * Algorithm.numEdges S.adj + 86 ≤
      cStep * (I.n + I.m + 1) := by
    have hk := hwf.terminals_length_le; have hn := hinv.adj_len; nlinarith
  have hTleR : ((12 * S.terminals.length + 34 * S.adj.length + 11 * Algorithm.numEdges S.adj + 86
      : ℕ) : ℝ) ≤ (cStep : ℝ) * ((I.n : ℝ) + I.m + 1) := by exact_mod_cast hTle
  have hlog : 0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1 := by
    have := log_wmax_nonneg I; linarith
  nlinarith

/-- Postcondition of `stepCode` in the terminal-removal case (Operation (i)): memory holds
`S.removeTerminal i` at unchanged frontier `fr`, `rSt`/`rFr` are preserved, and `StepAccount`
holds. -/
structure StepRemoveTermPost (F : FlowOracle) (C : StepCallees) (I : WeightedInstance)
    (st ℓ fr cStep cRound cEss i T : ℕ) (S : Algorithm.GLWState)
    (y : Data (stepRegs F C)) : Prop where
  /-- Updated memory holds `S.removeTerminal i` at frontier `fr`. -/
  holdsState : HoldsState y.mem st ℓ I.m fr (S.removeTerminal i)
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs (rSt F C) = st
  /-- Frontier register `rFr` is unchanged. -/
  regs_rFr_eq : y.regs (rFr F C) = fr
  /-- Step accounting holds with empty flow-call lists. -/
  account : StepAccount F cStep cRound cEss I S (S.removeTerminal i) T [] [] [] []

/-- Postcondition of `stepCode` for any step transitioning from `S` at frontier `fr` to `S'` at
frontier `fr' ≤ frMax` with time `T` and oracle-call lists `topM`, `roundM`, `ess`, `split`. -/
structure StepCodePost (F : FlowOracle) (C : StepCallees) (I : WeightedInstance)
    (st ℓ fr fr' frMax cStep cRound cEss T : ℕ) (S S' : Algorithm.GLWState)
    (topM roundM ess split : List MinCostFlow.Instance) (y : Data (stepRegs F C)) : Prop where
  /-- Updated memory holds `S'` at frontier `fr'`. -/
  holdsState : HoldsState y.mem st ℓ I.m fr' S'
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs (rSt F C) = st
  /-- Frontier register `rFr` equals `fr'`. -/
  regs_rFr_eq : y.regs (rFr F C) = fr'
  /-- Frontier does not decrease. -/
  fr_ge : fr ≤ fr'
  /-- Frontier stays within `frMax`. -/
  fr_le : fr' ≤ frMax
  /-- Step accounting holds for the transition `S → S'` and time `T`. -/
  account : StepAccount F cStep cRound cEss I S S' T topM roundM ess split

/-- `stepCode` specification for Operation (i) (`S.capacities.findIdx? (· = 0) = some i`),
producing `StepAccount` with `StepAccountAlive` and `topM = []` for any `cStep ≥ 100`. -/
theorem stepCode_case_removeTerm (F : FlowOracle) (C : StepCallees)
    {I : WeightedInstance} {w st ℓ fr cStep cRound cEss : ℕ}
    {S : Algorithm.GLWState} {x : Data (stepRegs F C)} {i : ℕ}
    (hval : I.IsValid) (hinv : GLWInv I S) (hne : S.alive ≠ [])
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hcap : S.capacities.findIdx? (· = 0) = some i)
    (hcStep : 100 ≤ cStep)
    (hS : HoldsState x.mem st ℓ I.m fr S)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hfit : Fits w fr) :
    ∃ y T,
      ExecWithin w (stepCode F C) x y T ∧
      StepRemoveTermPost F C I st ℓ fr cStep cRound cEss i T S y := by
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  obtain ⟨hiC, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hcap
  have hi : i < S.terminals.length := hwf.capacities_len ▸ hiC
  obtain ⟨z, hzExec, hzP⟩ := exec_stepPrefix F C hwf hS hfit hrSt hrFr
  have hzCap := hzP.zero_cap; rw [hcap] at hzCap
  have hcond : (Cond.lt (rZero F C) (rFound F C)).Holds z := by
    simp only [Cond.Holds, hzP.regs_rZero_eq, hzCap.left]; decide
  obtain ⟨y, hyExec, hS', hySt, hyFr⟩ := exec_removeTermBranch F C hwf (hzP.mem_eq ▸ hS)
    hi hfit hzP.regs_rSt_eq hzP.regs_rFr_eq hzCap.right
  have hbr : ExecWithin w (Code.branch (.lt (rZero F C) (rFound F C))
      (removeTermBranchCode F C) (leafOrMatchCode F C)) z y
      (34 * S.adj.length + 11 * Algorithm.numEdges S.adj + 68) :=
    (ExecWithin.branch_pos hcond hyExec).mono (by omega)
  have hfull : ExecWithin w (stepCode F C) x y
      (12 * S.terminals.length + 34 * S.adj.length + 11 * Algorithm.numEdges S.adj + 86) := by
    unfold stepCode; obtain ⟨_, _, hze⟩ := hzExec
    cases hze with | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with
    | seq h3 h4 => cases h4 with | seq h4 h5 => cases h5 with | seq h5 h6 =>
      exact (h1.within.seq (h2.within.seq (h3.within.seq (h4.within.seq
        (h5.within.seq (h6.within.seq hbr)))))).mono (by omega)
  have ht_getD : S.terminals.getD i 0 = S.terminals[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have ht_alive : S.terminals[i] ∈ S.alive := hinv.terminals_sub_alive _ (List.getElem_mem hi)
  have hal_lt : (S.removeTerminal i).alive.length < S.alive.length := by
    dsimp only [Algorithm.GLWState.removeTerminal]
    rw [ht_getD, List.length_erase_of_mem ht_alive]
    have := List.length_pos_of_mem ht_alive; omega
  have ht_le : (S.removeTerminal i).terminals.length ≤ S.terminals.length := by
    dsimp only [Algorithm.GLWState.removeTerminal]; rw [List.length_eraseIdx_of_lt hi]; omega
  refine ⟨y, _, hfull, ⟨hS', hySt, hyFr,
    ⟨by unfold Algorithm.GLWState.stepWith; simp only [hne, ↓reduceIte, hcap],
     Ops.numEdges_deleteVertex_le S.adj _, Nat.le_of_lt hal_lt, ht_le, by decide,
     fun _ h => absurd h List.not_mem_nil, ⟨.removeTerm, hal_lt, rfl, rfl, rfl, ?_⟩⟩⟩⟩
  simp only [List.map_nil, List.sum_nil, zero_add]
  exact removeTerm_time_le hwf hinv hedges hcStep

end CaseRemoveTerm

/-! ## Operation (ii): leaf pre-terminal contraction (`contract`) -/

section CaseContract

open StepReg

/-- Helper: stages `(st, p, t, fr)` into `smallBank` for `contractStepCode`. -/
private theorem exec_stageContractArgs (F : FlowOracle) (C : StepCallees) {w st fr p t : ℕ}
    {x : Data (stepRegs F C)} (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hrP : x.regs (rArg1 F C) = p) (hrT : x.regs (rArg2 F C) = t) :
    let sb := smallBank F C (by decide : 21 ≤ 23)
    ∃ z4, ExecWithin (B := .standard) w
        (Code.seq (.op (.copy (sb Ops.ContractReg.rSt) (rSt F C))) <|
         Code.seq (.op (.copy (sb Ops.ContractReg.rP) (rArg1 F C))) <|
         Code.seq (.op (.copy (sb Ops.ContractReg.rT) (rArg2 F C))) <|
         .op (.copy (sb Ops.ContractReg.rFr) (rFr F C))) x z4 4 ∧
      z4.mem = x.mem ∧ z4.regs (rSt F C) = st ∧
      z4.regs (sb Ops.ContractReg.rSt) = st ∧ z4.regs (sb Ops.ContractReg.rP) = p ∧
      z4.regs (sb Ops.ContractReg.rT) = t ∧ z4.regs (sb Ops.ContractReg.rFr) = fr := by
  intro sb
  let z1 := x.set (sb Ops.ContractReg.rSt) (x.regs (rSt F C))
  let z2 := z1.set (sb Ops.ContractReg.rP) (z1.regs (rArg1 F C))
  let z3 := z2.set (sb Ops.ContractReg.rT) (z2.regs (rArg2 F C))
  let z4 := z3.set (sb Ops.ContractReg.rFr) (z3.regs (rFr F C))
  refine ⟨z4, (ExecWithin.copy).seq ((ExecWithin.copy).seq ((ExecWithin.copy).seq ExecWithin.copy)),
    rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [z4, z3, z2, z1]
    rw [set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by simp only [sb, smallBank]; omega), hrSt]
  · dsimp only [z4, z3, z2, z1]
    rw [set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by simp only [sb, smallBank]; omega), set_regs_self, hrSt]
  · dsimp only [z4, z3, z2, z1]
    rw [set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by simp only [sb, smallBank]; omega), set_regs_self,
      set_regs_ne (by simp only [sb, smallBank]; omega), hrP]
  · dsimp only [z4, z3, z2, z1]
    rw [set_regs_ne (by simp only [sb, smallBank]; omega), set_regs_self,
      set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by simp only [sb, smallBank]; omega), hrT]
  · dsimp only [z4, z3, z2, z1]
    rw [set_regs_self, set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by simp only [sb, smallBank]; omega), hrFr]

/-- Helper: execute `contractBranchCode` on `(rSt = st, rArg1 = p, rArg2 = t, rFr = fr)`. -/
private theorem exec_contractBranch (F : FlowOracle) (C : StepCallees) {w st ℓ capE fr p t : ℕ}
    {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (hwf : StateWellFormed S) (hnd : ∀ row ∈ S.adj, row.Nodup)
    (hS : HoldsState x.mem st ℓ capE fr S)
    (hp : p < S.adj.length) (ht : t ∈ S.terminals)
    (hle : S.weights.getD p 0 ≤
      S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht))
    (hPowFit : Fits w (2 ^ ℓ))
    (hFrFit : Fits w (fr + 2 + (Nat.digits (2 ^ ℓ)
      (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
        List.idxOf_lt_length_of_mem ht))).length))
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hrP : x.regs (rArg1 F C) = p) (hrT : x.regs (rArg2 F C) = t) :
    let c_t := S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
      List.idxOf_lt_length_of_mem ht)
    let fr' := fr + (encodeNum ℓ (c_t - S.weights.getD p 0)).length
    ∃ y, ExecWithin w (contractBranchCode F C) x y
        (32 * S.adj.length + 18 * Algorithm.numEdges S.adj +
          28 * (Nat.digits (2 ^ ℓ) c_t).length + 119) ∧
      HoldsState y.mem st ℓ capE fr' (S.contract p t) ∧
      y.regs (rSt F C) = st ∧ y.regs (rFr F C) = fr' := by
  let sb := smallBank F C (by decide : 21 ≤ 23)
  obtain ⟨z4, h14, hz4Mem, hz4CallerSt, hz4St, hz4P, hz4T, hz4Fr⟩ :=
    exec_stageContractArgs F C hrSt hrFr hrP hrT
  obtain ⟨z5, h5Exec, ⟨h5Fr, _, hS'⟩, h5Frame⟩ :=
    ExecWithin.rename_post (smallBank_inj F C (by decide : 21 ≤ 23))
      (contractStepCode_spec (s := z4.comap sb) hwf hnd (hz4Mem.symm ▸ hS) hp ht hle hPowFit hFrFit
        hz4St hz4P hz4T hz4Fr)
  have hz5St : z5.regs (rSt F C) = st :=
    (h5Frame _ fun j => smallBank_ne_caller F C _ j (by dsimp only; omega)).trans hz4CallerSt
  let y := z5.set (rFr F C) (z5.regs (sb Ops.ContractReg.rFr))
  have h56 : ExecWithin (B := .standard) w
      (.op (.copy (rFr F C) (sb Ops.ContractReg.rFr))) z5 y 1 := ExecWithin.copy
  have hfull : ExecWithin w (contractBranchCode F C) x y
      (32 * S.adj.length + 18 * Algorithm.numEdges S.adj +
        28 * (Nat.digits (2 ^ ℓ) (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
          List.idxOf_lt_length_of_mem ht))).length + 119) := by
    unfold contractBranchCode; obtain ⟨_, _, he⟩ := h14
    cases he with | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with | seq h3 h4 =>
      exact (h1.within.seq (h2.within.seq (h3.within.seq (h4.within.seq
        (h5Exec.seq h56))))).mono (by omega)
  exact ⟨y, hfull, hS', by dsimp only [y]; rw [set_regs_ne (by dsimp only; omega), hz5St],
    by dsimp only [y]; rw [set_regs_self]; exact h5Fr⟩

/-- Helper: time-bound accounting for Operation (ii) (`contract`). -/
private theorem contract_time_le {I : WeightedInstance} {S : Algorithm.GLWState} {ℓ c_t cStep : ℕ}
    (hwf : StateWellFormed S) (hinv : GLWInv I S) (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hℓ : 1 ≤ ℓ) (hct_le : c_t ≤ nontermWeightSum I + 1) (hcStep : 200 ≤ cStep) :
    ((12 * S.terminals.length + 23 * S.alive.length + 32 * S.adj.length +
        18 * Algorithm.numEdges S.adj + 28 * (Nat.digits (2 ^ ℓ) c_t).length + 170 : ℕ) : ℝ) ≤
      (cStep : ℝ) * ((I.n : ℝ) + I.m + 1 +
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) := by
  have hT_lin : 12 * S.terminals.length + 23 * S.alive.length + 32 * S.adj.length +
      18 * Algorithm.numEdges S.adj + 170 ≤ 170 * (I.n + I.m + 1) := by
    have hk := hwf.terminals_length_le; have ha := hwf.alive_length_le
    have hn := hinv.adj_len; omega
  have hT_linR : ((12 * S.terminals.length + 23 * S.alive.length + 32 * S.adj.length +
      18 * Algorithm.numEdges S.adj + 170 : ℕ) : ℝ) ≤ 170 * ((I.n : ℝ) + I.m + 1) := by
    exact_mod_cast hT_lin
  have hdigR := numDigits_le_two_mul_log (I := I) hℓ hct_le
  have hT_eq : ((12 * S.terminals.length + 23 * S.alive.length + 32 * S.adj.length +
      18 * Algorithm.numEdges S.adj + 28 * (Nat.digits (2 ^ ℓ) c_t).length + 170 : ℕ) : ℝ) =
      ((12 * S.terminals.length + 23 * S.alive.length + 32 * S.adj.length +
      18 * Algorithm.numEdges S.adj + 170 : ℕ) : ℝ) +
      28 * ((Nat.digits (2 ^ ℓ) c_t).length : ℝ) := by push_cast; ring
  have hlog_nn : 0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1 := by
    have := log_wmax_nonneg I; linarith
  have hcStepR : (200 : ℝ) ≤ (cStep : ℝ) := by exact_mod_cast hcStep
  have hnm_nn : (0 : ℝ) ≤ (I.n : ℝ) + I.m + 1 := by positivity
  nlinarith only [hT_eq, hT_linR, hdigR, hlog_nn, hcStepR, hnm_nn]

/-- Helper: composes the zero-capacity prefix, leaf-test prefix, and `contractBranchCode`
execution into a full execution of `stepCode F C`. -/
private theorem exec_stepCode_of_contract_branch (F : FlowOracle) (C : StepCallees)
    {w T1 T2 Tc : ℕ} {x z1 z2 y : Data (stepRegs F C)}
    (hz1Exec : let sb := smallBank F C (by decide : 11 ≤ 23)
      ExecWithin (B := .standard) w
        (Code.seq (.op (.const (rZero F C) 0)) <| Code.seq (.op (.const (rOne F C) 1)) <|
         Code.seq (.op (.copy (sb Ops.FindZeroCapReg.rSt) (rSt F C))) <|
         Code.seq (Ops.findZeroCapCode.rename sb) <|
         Code.seq (.op (.copy (rFound F C) (sb Ops.FindZeroCapReg.rFound))) <|
         .op (.copy (rArg1 F C) (sb Ops.FindZeroCapReg.rIdx))) x z1 T1)
    (hcond1 : ¬ (Cond.lt (rZero F C) (rFound F C)).Holds z1)
    (hz2Exec : let sb := smallBank F C (by decide : 14 ≤ 23)
      ExecWithin (B := .standard) w
        (Code.seq (.op (.copy (sb Ops.FindLeafReg.rSt) (rSt F C))) <|
         Code.seq (Ops.findLeafCode.rename sb) <|
         Code.seq (.op (.copy (rFound F C) (sb Ops.FindLeafReg.rFound))) <|
         Code.seq (.op (.copy (rArg1 F C) (sb Ops.FindLeafReg.rLeaf))) <|
         .op (.copy (rArg2 F C) (sb Ops.FindLeafReg.rTarget))) z1 z2 T2)
    (hcond2 : (Cond.lt (rZero F C) (rFound F C)).Holds z2)
    (hyExec : ExecWithin w (contractBranchCode F C) z2 y Tc) :
    ExecWithin w (stepCode F C) x y (T1 + T2 + Tc + 6) := by
  have hleafBranch : ExecWithin w (leafOrMatchCode F C) z1 y (T2 + Tc + 1) := by
    have hbr2 := ExecWithin.branch_pos (neg := matchAndOperateCode F C) hcond2 hyExec
    unfold leafOrMatchCode; obtain ⟨_, _, he⟩ := hz2Exec
    cases he with | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with
    | seq h3 h4 => cases h4 with | seq h4 h5 =>
      exact (h1.within.seq (h2.within.seq (h3.within.seq (h4.within.seq
        (h5.within.seq hbr2))))).mono (by omega)
  have hbr1 := ExecWithin.branch_neg (pos := removeTermBranchCode F C) hcond1 hleafBranch
  unfold stepCode; obtain ⟨_, _, he⟩ := hz1Exec
  cases he with | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with
  | seq h3 h4 => cases h4 with | seq h4 h5 => cases h5 with | seq h5 h6 =>
    exact (h1.within.seq (h2.within.seq (h3.within.seq (h4.within.seq
      (h5.within.seq (h6.within.seq hbr1)))))).mono (by omega)

/-- `stepCode` specification for Operation (ii) (`S.capacities.findIdx? (· = 0) = none` and
`Algorithm.findLeaf S.adj S.terminals S.nonterminals = some p`), producing `StepAccount` with
`StepAccountAlive` and `topM = []` for any `cStep ≥ 200`. -/
theorem stepCode_case_contract (F : FlowOracle) (C : StepCallees)
    {I : WeightedInstance} {w st ℓ fr L cStep cRound cEss : ℕ}
    {S : Algorithm.GLWState} {x : Data (stepRegs F C)} {p : ℕ}
    (hval : I.IsValid) (hinv : GLWInv I S) (hne : S.alive ≠ [])
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hcaps : ∀ c ∈ S.capacities, c ≤ nontermWeightSum I + 1)
    (hW_bits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hcap : S.capacities.findIdx? (· = 0) = none)
    (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = some p)
    (hcStep : 200 ≤ cStep)
    (hS : HoldsState x.mem st ℓ I.m fr S)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hPowFit : Fits w (2 ^ ℓ))
    (hFrFit : Fits w (fr + 2 + 5 * L ^ 2)) :
    let t := (S.adj.getD p []).headD 0
    ∃ y fr' T,
      ExecWithin w (stepCode F C) x y T ∧
      StepCodePost F C I st ℓ fr fr' (fr + 2 + 5 * L ^ 2) cStep cRound cEss T S
        (S.contract p t) [] [] [] [] y := by
  intro t
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  obtain ⟨ht, hp_lt, hp_alive, hle⟩ := leaf_properties hinv hleaf
  have hidx_c : S.terminals.idxOf t < S.capacities.length :=
    hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht
  set c_t := S.capacities[S.terminals.idxOf t]'hidx_c
  have hct_le : c_t ≤ nontermWeightSum I + 1 := hcaps c_t (List.getElem_mem hidx_c)
  have hdig_le_W : (Nat.digits (2 ^ ℓ) c_t).length ≤ 5 * L ^ 2 :=
    (digits_length_mono (two_le_two_pow hS.one_le_limb_width) hct_le).trans
      ((SplitCost.numDigits_le_numBits hS.one_le_limb_width).trans hW_bits)
  have hfitFr : Fits w fr := hFrFit.of_le (by omega)
  obtain ⟨z1, hz1Exec, hz1P⟩ := exec_stepPrefix F C hwf hS hfitFr hrSt hrFr
  have hz1Cap := hz1P.zero_cap; rw [hcap] at hz1Cap
  have hcond1 : ¬ (Cond.lt (rZero F C) (rFound F C)).Holds z1 := by
    simp only [Cond.Holds, hz1P.regs_rZero_eq, hz1Cap, lt_self_iff_false, not_false_eq_true]
  obtain ⟨z2, hz2Exec, hz2P⟩ := exec_findLeafPrefix F C hwf (hz1P.mem_eq ▸ hS) hfitFr
    hz1P.regs_rSt_eq hz1P.regs_rFr_eq hz1P.regs_rZero_eq hz1P.regs_rOne_eq
  have hz2Leaf := hz2P.leaf; rw [hleaf] at hz2Leaf
  obtain ⟨hz2Found, hz2Arg1, hz2Arg2⟩ := hz2Leaf
  have hcond2 : (Cond.lt (rZero F C) (rFound F C)).Holds z2 := by
    simp only [Cond.Holds, hz2P.regs_rZero_eq, hz2Found]; decide
  have hFrFitCt : Fits w (fr + 2 + (Nat.digits (2 ^ ℓ) c_t).length) := hFrFit.of_le (by omega)
  obtain ⟨y, hyExec, hS', hySt, hyFr⟩ := exec_contractBranch F C hwf hinv.isNormalized.nodup
    (hz2P.mem_eq ▸ hz1P.mem_eq ▸ hS) hp_lt ht hle hPowFit hFrFitCt
    hz2P.regs_rSt_eq hz2P.regs_rFr_eq hz2Arg1 hz2Arg2
  have hfull := (exec_stepCode_of_contract_branch F C hz1Exec hcond1 hz2Exec hcond2 hyExec).mono
    (show _ ≤ 12 * S.terminals.length + 23 * S.alive.length + 32 * S.adj.length +
        18 * Algorithm.numEdges S.adj + 28 * (Nat.digits (2 ^ ℓ) c_t).length + 170 by
      dsimp only [c_t, t]; omega)
  have hfr_hi : fr + (encodeNum ℓ (c_t - S.weights.getD p 0)).length ≤ fr + 2 + 5 * L ^ 2 := by
    rw [length_encodeNum]
    have hsub := digits_length_mono (two_le_two_pow hS.one_le_limb_width) (Nat.sub_le c_t
      (S.weights.getD p 0))
    omega
  have hal_lt : (S.contract p t).alive.length < S.alive.length := by
    dsimp only [Algorithm.GLWState.contract]; rw [List.length_erase_of_mem hp_alive]
    have := List.length_pos_of_mem hp_alive; omega
  refine ⟨y, fr + (encodeNum ℓ (c_t - S.weights.getD p 0)).length, _, hfull,
    ⟨hS', hySt, hyFr, Nat.le_add_right _ _, hfr_hi,
    ⟨by unfold Algorithm.GLWState.stepWith; simp only [hne, ↓reduceIte, hcap, hleaf]; rfl,
     Ops.numEdges_contractInto_le S.adj p t, Nat.le_of_lt hal_lt, le_refl _, by decide,
     fun _ h => absurd h List.not_mem_nil, ⟨.contract, hal_lt, rfl, rfl, rfl, ?_⟩⟩⟩⟩
  simp only [List.map_nil, List.sum_nil, zero_add]
  exact contract_time_le hwf hinv hedges hS.one_le_limb_width hct_le hcStep

end CaseContract

end Papers.arxiv_2608_30945.RAM.Step

end
