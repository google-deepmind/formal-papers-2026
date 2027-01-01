/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Bridge.ReturnArc
public import Papers.arxiv_2608_30945.RAM.Essential.ReachDecode
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Building the reverse-residual CSR graph in `O(n + m + k)`

Given `M_H = n + 1 + m + k` non-return arcs (`HoldsNonRetArcs`) and integer flow values
(`HoldsNonRetFlows`) on `N_H = 2 * n + 2` vertices, `buildRevCSRCode` constructs the reverse
residual graph in CSR format (`revOffBase`, `revTgtBase`) in three linear passes:

1. `revDegCode`: counts the reverse-residual out-degree of each vertex `u < N_H` into `revDegBase`.
2. `revOffCode`: computes prefix sums into `revOffBase[0 .. N_H]` and initializes cursors
   `revCurBase[0 .. N_H - 1]`.
3. `revScatterCode`: scatters all reverse-residual targets into `revTgtBase[0 .. revOff[N_H] - 1]`.

Memory below `revDegBase` is preserved and memory at or above `reachArrBase` remains zero.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM MinCostFlow

/-! ## Reverse-residual CSR predicate and pure counting helpers -/

/-- Memory holds a sound and complete reverse-residual CSR representation on `N_H = 2 * n + 2`
vertices at `revOffBase` and `revTgtBase`. -/
structure HoldsRevCSR (mem : ℕ → ℕ) (fr n m k : ℕ) (edges : List Edge) (flows : List ℤ) : Prop where
  /-- Offset `0` is `0`. -/
  off_zero : mem (revOffBase fr n m k) = 0
  /-- Offsets are nondecreasing across vertices `0, …, N_H - 1`. -/
  off_mono : ∀ u, u < reachNH n →
    mem (revOffBase fr n m k + u) ≤ mem (revOffBase fr n m k + (u + 1))
  /-- Total number of reverse-residual arcs is at most `2 * M_H`. -/
  off_end_le : mem (revOffBase fr n m k + reachNH n) ≤ 2 * reachMH n m k
  /-- Every stored target `w` in vertex `u`'s slice satisfies `w < N_H` and has a residual arc
  `w → u`. -/
  tgt_sound : ∀ u, u < reachNH n → ∀ p,
    mem (revOffBase fr n m k + u) ≤ p → p < mem (revOffBase fr n m k + (u + 1)) →
    mem (revTgtBase fr n m k + p) < reachNH n ∧
      HasResidualArc edges flows (mem (revTgtBase fr n m k + p)) u
  /-- Every residual arc `w → u` appears as a target in vertex `u`'s reverse-residual slice. -/
  tgt_complete : ∀ u w, u < reachNH n → HasResidualArc edges flows w u →
    ∃ p, mem (revOffBase fr n m k + u) ≤ p ∧ p < mem (revOffBase fr n m k + (u + 1)) ∧
      mem (revTgtBase fr n m k + p) = w

/-- Forward residual contribution of arc `j` to reverse-residual out-degree of vertex `u`. -/
@[expose] def revFwdInc (edges : List Edge) (flows : List ℤ) (j u : ℕ) : ℕ :=
  if h : j < edges.length then
    if flows.getD j 0 < edges[j].upper ∧ edges[j].head = u then 1 else 0
  else 0

/-- Backward residual contribution of arc `j` to reverse-residual out-degree of vertex `u`. -/
@[expose] def revBwdInc (edges : List Edge) (flows : List ℤ) (j u : ℕ) : ℕ :=
  if h : j < edges.length then
    if 0 < flows.getD j 0 ∧ edges[j].tail = u then 1 else 0
  else 0

/-- Reverse-residual out-degree of vertex `u` contributed by arcs `0, …, j - 1`. -/
@[expose] def revDegPrefix (edges : List Edge) (flows : List ℤ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, u => revDegPrefix edges flows j u + revFwdInc edges flows j u + revBwdInc edges flows j u

/-- Prefix sum of reverse-residual out-degrees over vertices `0, …, u - 1`. -/
@[expose] def revOffVal (edges : List Edge) (flows : List ℤ) (u : ℕ) : ℕ :=
  ((List.range u).map (revDegPrefix edges flows edges.length)).sum

theorem revOffVal_zero (edges : List Edge) (flows : List ℤ) :
    revOffVal edges flows 0 = 0 := by
  simp only [revOffVal, List.range_zero, List.map_nil, List.sum_nil]

theorem revOffVal_succ (edges : List Edge) (flows : List ℤ) (u : ℕ) :
    revOffVal edges flows (u + 1) =
      revOffVal edges flows u + revDegPrefix edges flows edges.length u := by
  simp only [revOffVal, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]

theorem revOffVal_mono (edges : List Edge) (flows : List ℤ) {a b : ℕ} (h : a ≤ b) :
    revOffVal edges flows a ≤ revOffVal edges flows b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero h
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · rw [revOffVal_succ]
      exact Nat.le_add_right_of_le (ih (Nat.lt_succ_iff.mp hlt))

private theorem sum_range_indicator_le_one (N c : ℕ) (p : Prop) [Decidable p] :
    ((List.range N).map fun u => if p ∧ c = u then 1 else 0).sum ≤ 1 := by
  induction N with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_le]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    by_cases hck : c = k
    · subst hck
      have hzero : ((List.range c).map fun u => if p ∧ c = u then 1 else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        have hlt : u < c := List.mem_range.mp hu
        rw [ite_eq_right (by omega)]
      rw [hzero]; split_ifs <;> omega
    · rw [ite_eq_right (fun h => hck h.right)]; omega

private theorem sum_revDegPrefix_le (N : ℕ) (edges : List Edge) (flows : List ℤ) (j : ℕ) :
    ((List.range N).map (revDegPrefix edges flows j)).sum ≤ 2 * j := by
  induction j with
  | zero =>
    have h0 : ((List.range N).map (revDegPrefix edges flows 0)).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      rfl
    omega
  | succ j ih =>
    have hsplit : ∀ l : List ℕ, ∀ f g : ℕ → ℕ,
        (l.map fun u => f u + g u).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with
      | nil => simp only [List.map_nil, List.sum_nil, Nat.add_zero]
      | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; omega
    have heq : ((List.range N).map (revDegPrefix edges flows (j + 1))).sum =
        ((List.range N).map (revDegPrefix edges flows j)).sum +
        ((List.range N).map (revFwdInc edges flows j)).sum +
        ((List.range N).map (revBwdInc edges flows j)).sum := by
      simp only [revDegPrefix]
      rw [hsplit (List.range N) (fun u => revDegPrefix edges flows j u + revFwdInc edges flows j u)
          (revBwdInc edges flows j),
        hsplit (List.range N) (revDegPrefix edges flows j) (revFwdInc edges flows j)]
    have hfwd : ((List.range N).map (revFwdInc edges flows j)).sum ≤ 1 := by
      by_cases hj : j < edges.length
      · have hfn : (List.range N).map (revFwdInc edges flows j) =
            (List.range N).map fun u =>
              if flows.getD j 0 < edges[j].upper ∧ edges[j].head = u then 1 else 0 := by
          refine List.map_congr_left fun u _ => ?_
          simp only [revFwdInc, hj, ↓reduceDIte]
        rw [hfn]
        exact sum_range_indicator_le_one N edges[j].head (flows.getD j 0 < edges[j].upper)
      · have h0 : ((List.range N).map (revFwdInc edges flows j)).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
          simp only [revFwdInc, hj, ↓reduceDIte]
        omega
    have hbwd : ((List.range N).map (revBwdInc edges flows j)).sum ≤ 1 := by
      by_cases hj : j < edges.length
      · have hfn : (List.range N).map (revBwdInc edges flows j) =
            (List.range N).map fun u =>
              if 0 < flows.getD j 0 ∧ edges[j].tail = u then 1 else 0 := by
          refine List.map_congr_left fun u _ => ?_
          simp only [revBwdInc, hj, ↓reduceDIte]
        rw [hfn]
        exact sum_range_indicator_le_one N edges[j].tail (0 < flows.getD j 0)
      · have h0 : ((List.range N).map (revBwdInc edges flows j)).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
          simp only [revBwdInc, hj, ↓reduceDIte]
        omega
    omega

theorem revDegPrefix_le_two_mul (edges : List Edge) (flows : List ℤ) (j u : ℕ) :
    revDegPrefix edges flows j u ≤ 2 * j := by
  induction j with
  | zero => simp only [revDegPrefix, Nat.zero_le]
  | succ j ih =>
    simp only [revDegPrefix, revFwdInc, revBwdInc]
    split_ifs <;> omega

theorem revOffVal_end_le (N : ℕ) (edges : List Edge) (flows : List ℤ) :
    revOffVal edges flows N ≤ 2 * edges.length :=
  sum_revDegPrefix_le N edges flows edges.length

theorem revDegPrefix_mono (edges : List Edge) (flows : List ℤ) {a b : ℕ} (h : a ≤ b)
    (u : ℕ) : revDegPrefix edges flows a u ≤ revDegPrefix edges flows b u := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero h
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · simp only [revDegPrefix]; have := ih (Nat.lt_succ_iff.mp hlt); omega

theorem mem_zip_of_idx {edges : List Edge} {flows : List ℤ}
    (hlen : edges.length ≤ flows.length) {j : ℕ} (hj : j < edges.length) :
    (edges[j], flows.getD j 0) ∈ edges.zip flows := by
  have hjf : j < flows.length := lt_of_lt_of_le hj hlen
  have hget : flows.getD j 0 = flows[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf, Option.getD_some]
  rw [hget]
  have hz : j < (edges.zip flows).length := by rw [List.length_zip]; omega
  have heq : (edges.zip flows)[j]'hz = (edges[j], flows[j]) := List.getElem_zip
  rw [← heq]
  exact List.getElem_mem hz

/-! ## Pass 1: Count reverse-residual degrees into `revDegBase` -/

/-- Substep 1a: if `flow[j] < cap[j]`, increment `revDeg[head[j]]`. -/
@[expose] def revDegFwdStep : Code Basis.standard 20 :=
  ram[
    ReachReg.rD ← *ReachReg.rP;
    ReachReg.rF ← *ReachReg.rE;
    if ReachReg.rD < ReachReg.rF then [
      ReachReg.rD ← *ReachReg.rS;
      ReachReg.rD ← ReachReg.rA + ReachReg.rD;
      ReachReg.rF ← *ReachReg.rD;
      ReachReg.rF ← ReachReg.rF + ReachReg.rOne;
      *ReachReg.rD ← ReachReg.rF
    ] else [
      ReachReg.rD ← ReachReg.rD
    ]
  ]

/-- Substep 1b: if `0 < flow[j]`, increment `revDeg[tail[j]]`. -/
@[expose] def revDegBwdStep : Code Basis.standard 20 :=
  ram[
    ReachReg.rD ← *ReachReg.rP;
    ReachReg.rF ← #0;
    if ReachReg.rF < ReachReg.rD then [
      ReachReg.rD ← *ReachReg.rQ;
      ReachReg.rD ← ReachReg.rA + ReachReg.rD;
      ReachReg.rF ← *ReachReg.rD;
      ReachReg.rF ← ReachReg.rF + ReachReg.rOne;
      *ReachReg.rD ← ReachReg.rF
    ] else [
      ReachReg.rD ← ReachReg.rD
    ]
  ]

/-- Substep 1c: advance the five arc pointers and loop counter `j`. -/
@[expose] def revDegAdvance : Code Basis.standard 20 :=
  ram[
    ReachReg.rP ← ReachReg.rP + ReachReg.rOne;
    ReachReg.rQ ← ReachReg.rQ + ReachReg.rOne;
    ReachReg.rS ← ReachReg.rS + ReachReg.rOne;
    ReachReg.rE ← ReachReg.rE + ReachReg.rOne;
    ReachReg.rC ← ReachReg.rC + ReachReg.rOne
  ]

/-- Loop body of Pass 1 (`revDegCode`). -/
@[expose] def revDegBody : Code Basis.standard 20 :=
  .seq revDegFwdStep (.seq revDegBwdStep revDegAdvance)

/-- Pass 1 code: count reverse-residual degrees of all `N_H` vertices into `revDegBase`. -/
@[expose] def revDegCode : Code Basis.standard 20 :=
  ram[
    ReachReg.rP ← ReachReg.rFr;
    ReachReg.rQ ← ReachReg.rP + ReachReg.rMH;
    ReachReg.rS ← ReachReg.rQ + ReachReg.rMH;
    ReachReg.rE ← ReachReg.rS + ReachReg.rMH;
    ReachReg.rA ← ReachReg.rE + ReachReg.rMH;
    ReachReg.rC ← #0;
    ⟪.loop (.lt ReachReg.rC ReachReg.rMH) revDegBody⟫
  ]

/-- Loop invariant for Pass 1 (`revDegCode`). -/
private structure RevDegInv (g v ansAddr fr n k m : ℕ) (edges : List Edge) (flows : List ℤ)
    (mem₀ : ℕ → ℕ) (d : Data 20) : Prop where
  base : ReachBaseRegs d g v ansAddr fr n k m
  j_le : d.regs ReachReg.rC ≤ reachMH n m k
  reg_p : d.regs ReachReg.rP = flowBase fr + d.regs ReachReg.rC
  reg_q : d.regs ReachReg.rQ = tailBase fr n m k + d.regs ReachReg.rC
  reg_s : d.regs ReachReg.rS = headBase fr n m k + d.regs ReachReg.rC
  reg_e : d.regs ReachReg.rE = capBase fr n m k + d.regs ReachReg.rC
  reg_a : d.regs ReachReg.rA = revDegBase fr n m k
  deg_eq : ∀ u, u < reachNH n →
    d.mem (revDegBase fr n m k + u) = revDegPrefix edges flows (d.regs ReachReg.rC) u
  frame_lo : ∀ a, a < revDegBase fr n m k → d.mem a = mem₀ a
  zero_hi : ∀ a, revOffBase fr n m k ≤ a → d.mem a = 0

/-- Helper: memory update for incrementing `revDeg[target]`. -/
private theorem revDeg_inc_mem {fr n m k : ℕ} {mem : ℕ → ℕ} {f : ℕ → ℕ} {target : ℕ}
    (hdeg : ∀ u, u < reachNH n → mem (revDegBase fr n m k + u) = f u) :
    ∀ u, u < reachNH n →
      Function.update mem (revDegBase fr n m k + target) (f target + 1) (revDegBase fr n m k + u) =
        f u + if target = u then 1 else 0 := by
  intro u hu
  by_cases htu : target = u
  · subst htu; simp only [Function.update_self, ↓reduceIte]
  · have hne : revDegBase fr n m k + u ≠ revDegBase fr n m k + target := by omega
    simp only [Function.update_of_ne hne, ite_eq_right htu, Nat.add_zero, hdeg u hu]

/-- Combine preserved base and pointer registers with the memory postconditions of a
degree-counting substep. -/
private theorem revDegStep_post {g v ansAddr fr n k m j : ℕ} {d z : Data 20} {P1 P2 P3 : Prop}
    (hbase : ReachBaseRegs d g v ansAddr fr n k m)
    (hrC : d.regs ReachReg.rC = j) (hrP : d.regs ReachReg.rP = flowBase fr + j)
    (hrQ : d.regs ReachReg.rQ = tailBase fr n m k + j)
    (hrS : d.regs ReachReg.rS = headBase fr n m k + j)
    (hrE : d.regs ReachReg.rE = capBase fr n m k + j)
    (hrA : d.regs ReachReg.rA = revDegBase fr n m k)
    (hreg : ∀ r, r ≠ ReachReg.rD → r ≠ ReachReg.rF → z.regs r = d.regs r)
    (h1 : P1) (h2 : P2) (h3 : P3) :
    ReachBaseRegs z g v ansAddr fr n k m ∧
      z.regs ReachReg.rC = j ∧ z.regs ReachReg.rP = flowBase fr + j ∧
      z.regs ReachReg.rQ = tailBase fr n m k + j ∧
      z.regs ReachReg.rS = headBase fr n m k + j ∧
      z.regs ReachReg.rE = capBase fr n m k + j ∧
      z.regs ReachReg.rA = revDegBase fr n m k ∧ P1 ∧ P2 ∧ P3 :=
  ⟨⟨(hreg _ (by decide) (by decide)).trans hbase.reg_g,
    (hreg _ (by decide) (by decide)).trans hbase.reg_v,
    (hreg _ (by decide) (by decide)).trans hbase.reg_ans,
    (hreg _ (by decide) (by decide)).trans hbase.reg_fr,
    (hreg _ (by decide) (by decide)).trans hbase.reg_n,
    (hreg _ (by decide) (by decide)).trans hbase.reg_k,
    (hreg _ (by decide) (by decide)).trans hbase.reg_m,
    (hreg _ (by decide) (by decide)).trans hbase.reg_mh,
    (hreg _ (by decide) (by decide)).trans hbase.reg_nh,
    (hreg _ (by decide) (by decide)).trans hbase.reg_one⟩,
    (hreg _ (by decide) (by decide)).trans hrC,
    (hreg _ (by decide) (by decide)).trans hrP,
    (hreg _ (by decide) (by decide)).trans hrQ,
    (hreg _ (by decide) (by decide)).trans hrS,
    (hreg _ (by decide) (by decide)).trans hrE,
    (hreg _ (by decide) (by decide)).trans hrA, h1, h2, h3⟩

/-- Helper for Substep 1a (`revDegFwdStep`). -/
private theorem revDegFwdStep_exec {w g v ansAddr fr n k m : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (harcs : HoldsNonRetArcs mem₀ fr n m k edges) (hflows : HoldsNonRetFlows mem₀ fr n m k flows)
    (hfit : Fits w (fr + reachScratchSize n m k))
    (hinv : RevDegInv g v ansAddr fr n k m edges flows mem₀ d)
    (hj : d.regs ReachReg.rC < reachMH n m k) :
    let j := d.regs ReachReg.rC
    ∃ z, ExecWithin w revDegFwdStep d z 9 ∧
      ReachBaseRegs z g v ansAddr fr n k m ∧
      z.regs ReachReg.rC = j ∧ z.regs ReachReg.rP = flowBase fr + j ∧
      z.regs ReachReg.rQ = tailBase fr n m k + j ∧
      z.regs ReachReg.rS = headBase fr n m k + j ∧
      z.regs ReachReg.rE = capBase fr n m k + j ∧
      z.regs ReachReg.rA = revDegBase fr n m k ∧
      (∀ u, u < reachNH n → z.mem (revDegBase fr n m k + u) =
        revDegPrefix edges flows j u + revFwdInc edges flows j u) ∧
      (∀ a, a < revDegBase fr n m k → z.mem a = mem₀ a) ∧
      (∀ a, revOffBase fr n m k ≤ a → z.mem a = 0) := by
  set j := d.regs ReachReg.rC with hj_eq
  have hj_e : j < edges.length := by rw [harcs.len_eq]; exact hj
  have hbase := hinv.base
  have hmem_f : d.mem (flowBase fr + j) = mem₀ (flowBase fr + j) :=
    hinv.frame_lo _ (by unfold flowBase revDegBase; omega)
  have hmem_c : d.mem (capBase fr n m k + j) = mem₀ (capBase fr n m k + j) :=
    hinv.frame_lo _ (by unfold capBase revDegBase; omega)
  have hmem_h : d.mem (headBase fr n m k + j) = edges[j].head := by
    rw [hinv.frame_lo _ (by unfold headBase revDegBase; omega)]; exact harcs.head_eq j hj_e
  have hhead_lt : edges[j].head < reachNH n := (harcs.ends_lt j hj_e).right
  have hmem_deg : d.mem (revDegBase fr n m k + edges[j].head) =
      revDegPrefix edges flows j edges[j].head := hinv.deg_eq _ hhead_lt
  have hfc_iff : mem₀ (flowBase fr + j) < mem₀ (capBase fr n m k + j) ↔
      flows.getD j 0 < edges[j].upper := by
    rw [← harcs.cap_eq j hj_e, ← hflows.flow_eq j hj]; exact Int.ofNat_lt.symm
  have hf_addr : Fits w (revDegBase fr n m k + edges[j].head) :=
    hfit.of_le (by unfold revDegBase reachScratchSize reachMH reachNH at *; omega)
  have hf_val : Fits w (revDegPrefix edges flows j edges[j].head + 1) := by
    have hle := revDegPrefix_le_two_mul edges flows j edges[j].head
    exact hfit.of_le (by unfold reachScratchSize reachMH reachNH at *; omega)
  unfold revDegFwdStep; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_one, hinv.reg_p, hinv.reg_e, hinv.reg_s, hinv.reg_a, hj_eq.symm, hmem_f,
    hmem_c, hmem_h, hmem_deg]
  · have hlt : flows.getD j 0 < edges[j].upper := hfc_iff.mp hc
    refine revDegStep_post hbase hj_eq.symm hinv.reg_p hinv.reg_q hinv.reg_s hinv.reg_e hinv.reg_a
      (fun r h1 h2 => by
        simp only [Data.set_regs, Data.write_regs,
          Function.update_of_ne h1, Function.update_of_ne h2]) ?_ ?_ ?_
    · intro u hu; simp only [Data.set_mem, Data.write_mem]
      rw [revDeg_inc_mem hinv.deg_eq u hu]
      simp only [revFwdInc, hj_e, ↓reduceDIte, hlt, true_and, ← hj_eq]
    · intro a ha
      have hne : a ≠ revDegBase fr n m k + edges[j].head := by omega
      simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne]
      exact hinv.frame_lo a ha
    · intro a ha
      have hne : a ≠ revDegBase fr n m k + edges[j].head := by
        unfold revDegBase revOffBase at *; omega
      simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne]; exact hinv.zero_hi a ha
  · have hge : ¬(flows.getD j 0 < edges[j].upper) := fun h => hc (hfc_iff.mpr h)
    refine revDegStep_post hbase hj_eq.symm hinv.reg_p hinv.reg_q hinv.reg_s hinv.reg_e hinv.reg_a
      (fun r h1 h2 => by
        simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2])
      ?_ (fun a ha => by simp only [Data.set_mem]; exact hinv.frame_lo a ha)
      (fun a ha => by simp only [Data.set_mem]; exact hinv.zero_hi a ha)
    intro u hu
    simp only [Data.set_mem, revFwdInc, hj_e, ↓reduceDIte, hge, false_and, ↓reduceIte, Nat.add_zero]
    exact hinv.deg_eq u hu

/-- Helper for Substep 1b (`revDegBwdStep`). -/
private theorem revDegBwdStep_exec {w g v ansAddr fr n k m j : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (harcs : HoldsNonRetArcs mem₀ fr n m k edges) (hflows : HoldsNonRetFlows mem₀ fr n m k flows)
    (hfit : Fits w (fr + reachScratchSize n m k))
    (hbase : ReachBaseRegs d g v ansAddr fr n k m)
    (hj : j < reachMH n m k)
    (hrC : d.regs ReachReg.rC = j) (hrP : d.regs ReachReg.rP = flowBase fr + j)
    (hrQ : d.regs ReachReg.rQ = tailBase fr n m k + j)
    (hrS : d.regs ReachReg.rS = headBase fr n m k + j)
    (hrE : d.regs ReachReg.rE = capBase fr n m k + j)
    (hrA : d.regs ReachReg.rA = revDegBase fr n m k)
    (hdeg : ∀ u, u < reachNH n →
      d.mem (revDegBase fr n m k + u) = revDegPrefix edges flows j u + revFwdInc edges flows j u)
    (hlo : ∀ a, a < revDegBase fr n m k → d.mem a = mem₀ a)
    (hhi : ∀ a, revOffBase fr n m k ≤ a → d.mem a = 0) :
    ∃ z, ExecWithin w revDegBwdStep d z 9 ∧
      ReachBaseRegs z g v ansAddr fr n k m ∧
      z.regs ReachReg.rC = j ∧ z.regs ReachReg.rP = flowBase fr + j ∧
      z.regs ReachReg.rQ = tailBase fr n m k + j ∧
      z.regs ReachReg.rS = headBase fr n m k + j ∧
      z.regs ReachReg.rE = capBase fr n m k + j ∧
      z.regs ReachReg.rA = revDegBase fr n m k ∧
      (∀ u, u < reachNH n → z.mem (revDegBase fr n m k + u) = revDegPrefix edges flows (j + 1) u) ∧
      (∀ a, a < revDegBase fr n m k → z.mem a = mem₀ a) ∧
      (∀ a, revOffBase fr n m k ≤ a → z.mem a = 0) := by
  have hj_e : j < edges.length := by rw [harcs.len_eq]; exact hj
  have hmem_f : d.mem (flowBase fr + j) = mem₀ (flowBase fr + j) :=
    hlo _ (by unfold flowBase revDegBase; omega)
  have hmem_t : d.mem (tailBase fr n m k + j) = edges[j].tail := by
    rw [hlo _ (by unfold tailBase revDegBase; omega)]; exact harcs.tail_eq j hj_e
  have htail_lt : edges[j].tail < reachNH n := (harcs.ends_lt j hj_e).left
  have hmem_deg : d.mem (revDegBase fr n m k + edges[j].tail) =
      revDegPrefix edges flows j edges[j].tail + revFwdInc edges flows j edges[j].tail :=
    hdeg _ htail_lt
  have hfpos_iff : 0 < mem₀ (flowBase fr + j) ↔ 0 < flows.getD j 0 := by
    rw [← hflows.flow_eq j hj]; omega
  have hf_addr : Fits w (revDegBase fr n m k + edges[j].tail) :=
    hfit.of_le (by unfold revDegBase reachScratchSize reachMH reachNH at *; omega)
  have hf_val : Fits w
      (revDegPrefix edges flows j edges[j].tail + revFwdInc edges flows j edges[j].tail + 1) := by
    have hle := revDegPrefix_le_two_mul edges flows j edges[j].tail
    have hfwd : revFwdInc edges flows j edges[j].tail ≤ 1 := by
      unfold revFwdInc; split_ifs <;> omega
    exact hfit.of_le (by unfold reachScratchSize reachMH reachNH at *; omega)
  unfold revDegBwdStep; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_one, hrP, hrQ, hrA, hmem_f, hmem_t, hmem_deg]
  · have hpos : 0 < flows.getD j 0 := hfpos_iff.mp hc
    refine revDegStep_post hbase hrC hrP hrQ hrS hrE hrA
      (fun r h1 h2 => by
        simp only [Data.set_regs, Data.write_regs,
          Function.update_of_ne h1, Function.update_of_ne h2]) ?_ ?_ ?_
    · intro u hu; simp only [Data.set_mem, Data.write_mem]
      rw [revDeg_inc_mem hdeg u hu]
      simp only [revDegPrefix, revBwdInc, hj_e, ↓reduceDIte, hpos, true_and]
    · intro a ha
      have hne : a ≠ revDegBase fr n m k + edges[j].tail := by omega
      simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne]
      exact hlo a ha
    · intro a ha
      have hne : a ≠ revDegBase fr n m k + edges[j].tail := by
        unfold revDegBase revOffBase at *; omega
      simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne]; exact hhi a ha
  · have hnp : ¬(0 < flows.getD j 0) := fun h => hc (hfpos_iff.mpr h)
    refine revDegStep_post hbase hrC hrP hrQ hrS hrE hrA
      (fun r h1 h2 => by
        simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2])
      ?_ (fun a ha => by simp only [Data.set_mem]; exact hlo a ha)
      (fun a ha => by simp only [Data.set_mem]; exact hhi a ha)
    intro u hu
    simp only [Data.set_mem, revDegPrefix, revBwdInc, hj_e, ↓reduceDIte, hnp, false_and,
      ↓reduceIte, Nat.add_zero]
    exact hdeg u hu

/-- One full iteration of `revDegBody`. -/
private theorem revDegBody_step {w g v ansAddr fr n k m : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (harcs : HoldsNonRetArcs mem₀ fr n m k edges) (hflows : HoldsNonRetFlows mem₀ fr n m k flows)
    (hfit : Fits w (fr + reachScratchSize n m k))
    (hinv : RevDegInv g v ansAddr fr n k m edges flows mem₀ d)
    (hcond : (Cond.lt ReachReg.rC ReachReg.rMH).Holds d) :
    ∃ z, ExecWithin w revDegBody d z 23 ∧
      RevDegInv g v ansAddr fr n k m edges flows mem₀ z ∧
      reachMH n m k - z.regs ReachReg.rC < reachMH n m k - d.regs ReachReg.rC := by
  set j := d.regs ReachReg.rC with hj_eq
  have hj : j < reachMH n m k := by simpa only [Cond.holds_lt, hinv.base.reg_mh] using hcond
  obtain ⟨x₁, h1, hb₁, hc₁, hp₁, hq₁, hs₁, he₁, ha₁, hdeg₁, hlo₁, hhi₁⟩ :=
    revDegFwdStep_exec harcs hflows hfit hinv hj
  obtain ⟨x₂, h2, hb₂, hc₂, hp₂, hq₂, hs₂, he₂, ha₂, hdeg₂, hlo₂, hhi₂⟩ :=
    revDegBwdStep_exec harcs hflows hfit hb₁ hj hc₁ hp₁ hq₁ hs₁ he₁ ha₁ hdeg₁ hlo₁ hhi₁
  have hf : ∀ z, z ≤ fr + reachScratchSize n m k → Fits w z := fun z hz => hfit.of_le hz
  have hf_p : Fits w (flowBase fr + j + 1) :=
    hf _ (by unfold flowBase reachScratchSize reachMH reachNH at *; omega)
  have hf_q : Fits w (tailBase fr n m k + j + 1) :=
    hf _ (by unfold tailBase reachScratchSize reachMH reachNH at *; omega)
  have hf_s : Fits w (headBase fr n m k + j + 1) :=
    hf _ (by unfold headBase reachScratchSize reachMH reachNH at *; omega)
  have hf_e : Fits w (capBase fr n m k + j + 1) :=
    hf _ (by unfold capBase reachScratchSize reachMH reachNH at *; omega)
  have hf_j : Fits w (j + 1) := hf _ (by unfold reachScratchSize reachMH reachNH at *; omega)
  have h3 : ∃ z, ExecWithin w revDegAdvance x₂ z 5 ∧
      RevDegInv g v ansAddr fr n k m edges flows mem₀ z ∧
      reachMH n m k - z.regs ReachReg.rC < reachMH n m k - j := by
    unfold revDegAdvance
    wram_exec [hb₂.reg_one, hp₂, hq₂, hs₂, he₂, hc₂]
    exact ⟨{ base := ⟨by wram_simp; exact hb₂.reg_g, by wram_simp; exact hb₂.reg_v,
                by wram_simp; exact hb₂.reg_ans, by wram_simp; exact hb₂.reg_fr,
                by wram_simp; exact hb₂.reg_n, by wram_simp; exact hb₂.reg_k,
                by wram_simp; exact hb₂.reg_m, by wram_simp; exact hb₂.reg_mh,
                by wram_simp; exact hb₂.reg_nh, by wram_simp; exact hb₂.reg_one⟩
             j_le := by wram_simp; omega
             reg_p := by wram_simp; omega
             reg_q := by wram_simp; omega
             reg_s := by wram_simp; omega
             reg_e := by wram_simp; omega
             reg_a := by wram_simp; exact ha₂
             deg_eq := by wram_simp; exact hdeg₂
             frame_lo := by wram_simp; exact hlo₂
             zero_hi := by wram_simp; exact hhi₂ },
      by wram_simp; omega⟩
  obtain ⟨z, hz, hinv_z, hdec⟩ := h3
  exact ⟨z, (h1.seq (h2.seq hz)).mono (by omega), hinv_z, hdec⟩

/-- Postcondition of Pass 1 (`revDegCode`): writes the reverse-residual out-degrees at
`revDegBase`, preserves base registers and memory below `revDegBase`, and leaves memory at or
above `revOffBase` equal to `0`. -/
structure RevDegPost (g v ansAddr fr n k m : ℕ) (edges : List Edge) (flows : List ℤ)
    (x y : Data 20) : Prop where
  /-- Base registers hold the reachability layout parameters. -/
  base_regs : ReachBaseRegs y g v ansAddr fr n k m
  /-- Entry `u` at `revDegBase` equals the total reverse-residual degree of `u`. -/
  deg_eq : ∀ u, u < reachNH n →
    y.mem (revDegBase fr n m k + u) = revDegPrefix edges flows edges.length u
  /-- Every memory cell strictly below `revDegBase` is unchanged. -/
  frame_below : ∀ a, a < revDegBase fr n m k → y.mem a = x.mem a
  /-- Every memory cell at or above `revOffBase` is `0`. -/
  zero_above : ∀ a, revOffBase fr n m k ≤ a → y.mem a = 0

/-- Specification of Pass 1 (`revDegCode`). -/
theorem revDegCode_spec {w g v ansAddr fr n k m : ℕ} {edges : List Edge}
    {flows : List ℤ} {x : Data 20}
    (hbase : ReachBaseRegs x g v ansAddr fr n k m)
    (harcs : HoldsNonRetArcs x.mem fr n m k edges)
    (hflows : HoldsNonRetFlows x.mem fr n m k flows)
    (hzero : ∀ a, revDegBase fr n m k ≤ a → x.mem a = 0)
    (hfit : Fits w (fr + reachScratchSize n m k)) :
    ∃ y, ExecWithin w revDegCode x y (25 * reachMH n m k + 8) ∧
      RevDegPost g v ansAddr fr n k m edges flows x y := by
  have hf : ∀ z, z ≤ fr + reachScratchSize n m k → Fits w z := fun z hz => hfit.of_le hz
  have hf1 : Fits w (fr + reachMH n m k) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf2 : Fits w (fr + reachMH n m k + reachMH n m k) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf3 : Fits w (fr + reachMH n m k + reachMH n m k + reachMH n m k) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf4 : Fits w (fr + reachMH n m k + reachMH n m k + reachMH n m k + reachMH n m k) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  unfold revDegCode
  refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_fr, hbase.reg_mh]
  refine WP.name fun d hd => ?_
  have hinv0 : RevDegInv g v ansAddr fr n k m edges flows x.mem d := by
    rw [hd]
    exact
      { base := ⟨by wram_simp; exact hbase.reg_g, by wram_simp; exact hbase.reg_v,
          by wram_simp; exact hbase.reg_ans, by wram_simp; exact hbase.reg_fr,
          by wram_simp; exact hbase.reg_n, by wram_simp; exact hbase.reg_k,
          by wram_simp; exact hbase.reg_m, by wram_simp; exact hbase.reg_mh,
          by wram_simp; exact hbase.reg_nh, by wram_simp; exact hbase.reg_one⟩
        j_le := by wram_simp; exact Nat.zero_le _
        reg_p := by wram_simp; rfl
        reg_q := by wram_simp; unfold tailBase; omega
        reg_s := by wram_simp; unfold headBase; omega
        reg_e := by wram_simp; unfold capBase; omega
        reg_a := by wram_simp; unfold revDegBase; omega
        deg_eq := fun u _ => by wram_simp; exact hzero _ (by omega)
        frame_lo := fun _ _ => by wram_simp
        zero_hi := fun a ha => by
          wram_simp; exact hzero a (by unfold revDegBase revOffBase at *; omega) }
  obtain ⟨y, hy, hinv_y, hdone⟩ := ExecWithin.loop_invariant
    (RevDegInv g v ansAddr fr n k m edges flows x.mem)
    (fun z => reachMH n m k - z.regs ReachReg.rC)
    (fun z hz hc => revDegBody_step harcs hflows hfit hz hc) hinv0
  have hc_eq : y.regs ReachReg.rC = reachMH n m k := by
    simp only [Cond.holds_lt, hinv_y.base.reg_mh, not_lt] at hdone
    have := hinv_y.j_le; omega
  refine WP.of_execWithin hy ?_
  refine ⟨by rw [hd]; wram_simp; omega, ⟨hinv_y.base, fun u hu => ?_, hinv_y.frame_lo,
    hinv_y.zero_hi⟩⟩
  rw [hinv_y.deg_eq u hu, hc_eq, harcs.len_eq]

/-! ## Pass 2: Prefix sums into `revOffBase` and `revCurBase` -/

/-- Loop body of Pass 2 (`revOffCode`). -/
@[expose] def revOffBody : Code Basis.standard 20 :=
  ram[
    *ReachReg.rB ← ReachReg.rE;
    *ReachReg.rD ← ReachReg.rE;
    ReachReg.rF ← *ReachReg.rA;
    ReachReg.rE ← ReachReg.rE + ReachReg.rF;
    ReachReg.rA ← ReachReg.rA + ReachReg.rOne;
    ReachReg.rB ← ReachReg.rB + ReachReg.rOne;
    ReachReg.rD ← ReachReg.rD + ReachReg.rOne;
    ReachReg.rC ← ReachReg.rC + ReachReg.rOne
  ]

/-- Pass 2 code: prefix sums into `revOffBase[0 .. N_H]` and `revCurBase[0 .. N_H - 1]`. -/
@[expose] def revOffCode : Code Basis.standard 20 :=
  ram[
    ReachReg.rA ← ReachReg.rFr + ReachReg.rMH;
    ReachReg.rA ← ReachReg.rA + ReachReg.rMH;
    ReachReg.rA ← ReachReg.rA + ReachReg.rMH;
    ReachReg.rA ← ReachReg.rA + ReachReg.rMH;
    ReachReg.rB ← ReachReg.rA + ReachReg.rNH;
    ReachReg.rD ← ReachReg.rB + ReachReg.rNH;
    ReachReg.rD ← ReachReg.rD + ReachReg.rOne;
    ReachReg.rE ← #0;
    ReachReg.rC ← #0;
    ⟪.loop (.lt ReachReg.rC ReachReg.rNH) revOffBody⟫;
    *ReachReg.rB ← ReachReg.rE
  ]

/-- Loop invariant for Pass 2 (`revOffCode`). -/
private structure RevOffInv (g v ansAddr fr n k m : ℕ) (edges : List Edge) (flows : List ℤ)
    (mem₀ : ℕ → ℕ) (d : Data 20) : Prop where
  base : ReachBaseRegs d g v ansAddr fr n k m
  u_le : d.regs ReachReg.rC ≤ reachNH n
  reg_a : d.regs ReachReg.rA = revDegBase fr n m k + d.regs ReachReg.rC
  reg_b : d.regs ReachReg.rB = revOffBase fr n m k + d.regs ReachReg.rC
  reg_d : d.regs ReachReg.rD = revCurBase fr n m k + d.regs ReachReg.rC
  reg_e : d.regs ReachReg.rE = revOffVal edges flows (d.regs ReachReg.rC)
  off_eq : ∀ u, u < d.regs ReachReg.rC →
    d.mem (revOffBase fr n m k + u) = revOffVal edges flows u
  cur_eq : ∀ u, u < d.regs ReachReg.rC →
    d.mem (revCurBase fr n m k + u) = revOffVal edges flows u
  frame_lo : ∀ a, a < revOffBase fr n m k → d.mem a = mem₀ a
  zero_hi : ∀ a, revTgtBase fr n m k ≤ a → d.mem a = 0

/-- Memory invariant update after writing `revOff[u]` and `revCur[u]` in `revOffBody`. -/
private theorem revOffBody_mem_post {g v ansAddr fr n k m u : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hinv : RevOffInv g v ansAddr fr n k m edges flows mem₀ d)
    (hu_eq : d.regs ReachReg.rC = u) (hu : u < reachNH n) :
    let m' := Function.update
      (Function.update d.mem (revOffBase fr n m k + u) (revOffVal edges flows u))
      (revCurBase fr n m k + u) (revOffVal edges flows u)
    (∀ i, i < u + 1 → m' (revOffBase fr n m k + i) = revOffVal edges flows i) ∧
      (∀ i, i < u + 1 → m' (revCurBase fr n m k + i) = revOffVal edges flows i) ∧
      (∀ a, a < revOffBase fr n m k → m' a = mem₀ a) ∧
      (∀ a, revTgtBase fr n m k ≤ a → m' a = 0) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have h1 : revOffBase fr n m k + i ≠ revCurBase fr n m k + u := by
        unfold revOffBase revCurBase; omega
      have h2 : revOffBase fr n m k + i ≠ revOffBase fr n m k + u := by omega
      simp only [Function.update_of_ne h1, Function.update_of_ne h2]
      exact hinv.off_eq i (by omega)
    · have h1 : revOffBase fr n m k + i ≠ revCurBase fr n m k + i := by
        unfold revOffBase revCurBase; omega
      simp only [Function.update_of_ne h1, Function.update_self]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have h1 : revCurBase fr n m k + i ≠ revCurBase fr n m k + u := by omega
      have h2 : revCurBase fr n m k + i ≠ revOffBase fr n m k + u := by
        unfold revOffBase revCurBase; omega
      simp only [Function.update_of_ne h1, Function.update_of_ne h2]
      exact hinv.cur_eq i (by omega)
    · simp only [Function.update_self]
  · have h1 : a ≠ revCurBase fr n m k + u := by unfold revOffBase revCurBase at *; omega
    have h2 : a ≠ revOffBase fr n m k + u := by omega
    simp only [Function.update_of_ne h1, Function.update_of_ne h2]; exact hinv.frame_lo a ha
  · have h1 : a ≠ revCurBase fr n m k + u := by unfold revCurBase revTgtBase at *; omega
    have h2 : a ≠ revOffBase fr n m k + u := by unfold revOffBase revTgtBase at *; omega
    simp only [Function.update_of_ne h1, Function.update_of_ne h2]; exact hinv.zero_hi a ha

/-- One step of `revOffBody`. -/
private theorem revOffBody_step {w g v ansAddr fr n k m : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hlen_e : edges.length = reachMH n m k)
    (hdeg : ∀ u, u < reachNH n → mem₀ (revDegBase fr n m k + u) =
      revDegPrefix edges flows edges.length u)
    (hfit : Fits w (fr + reachScratchSize n m k))
    (hinv : RevOffInv g v ansAddr fr n k m edges flows mem₀ d)
    (hcond : (Cond.lt ReachReg.rC ReachReg.rNH).Holds d) :
    ∃ z, ExecWithin w revOffBody d z 8 ∧
      RevOffInv g v ansAddr fr n k m edges flows mem₀ z ∧
      reachNH n - z.regs ReachReg.rC < reachNH n - d.regs ReachReg.rC := by
  set u := d.regs ReachReg.rC with hu_eq
  have hu : u < reachNH n := by simpa only [Cond.holds_lt, hinv.base.reg_nh] using hcond
  have hbase := hinv.base
  have hmem_deg : d.mem (revDegBase fr n m k + u) = revDegPrefix edges flows edges.length u := by
    rw [hinv.frame_lo _ (by unfold revDegBase revOffBase; omega)]; exact hdeg u hu
  have hacc_le : revOffVal edges flows u + revDegPrefix edges flows edges.length u ≤
      2 * reachMH n m k := by
    rw [← revOffVal_succ, ← hlen_e]
    exact (revOffVal_mono edges flows (by omega : u + 1 ≤ reachNH n)).trans
      (revOffVal_end_le (reachNH n) edges flows)
  have hf_acc : Fits w (revOffVal edges flows u + revDegPrefix edges flows edges.length u) :=
    hfit.of_le (by unfold reachScratchSize reachMH reachNH at *; omega)
  have hf_a : Fits w (revDegBase fr n m k + u + 1) :=
    hfit.of_le (by unfold revDegBase reachScratchSize reachMH reachNH at *; omega)
  have hf_b : Fits w (revOffBase fr n m k + u + 1) :=
    hfit.of_le (by unfold revOffBase reachScratchSize reachMH reachNH at *; omega)
  have hf_d : Fits w (revCurBase fr n m k + u + 1) :=
    hfit.of_le (by unfold revCurBase reachScratchSize reachMH reachNH at *; omega)
  have hf_u : Fits w (u + 1) := hfit.of_le (by unfold reachScratchSize reachMH reachNH at *; omega)
  have hne_deg_cur : revDegBase fr n m k + u ≠ revCurBase fr n m k + u := by
    unfold revDegBase revCurBase; omega
  have hne_deg_off : revDegBase fr n m k + u ≠ revOffBase fr n m k + u := by
    unfold revDegBase revOffBase; omega
  obtain ⟨hoff', hcur', hlo', hhi'⟩ := revOffBody_mem_post hinv hu_eq.symm hu
  unfold revOffBody
  wram_exec [hbase.reg_one, hinv.reg_a, hinv.reg_b, hinv.reg_d, hinv.reg_e, hu_eq.symm,
    Function.update_of_ne hne_deg_cur, Function.update_of_ne hne_deg_off, hmem_deg]
  refine ⟨{ base := ⟨by wram_simp; exact hbase.reg_g, by wram_simp; exact hbase.reg_v,
              by wram_simp; exact hbase.reg_ans, by wram_simp; exact hbase.reg_fr,
              by wram_simp; exact hbase.reg_n, by wram_simp; exact hbase.reg_k,
              by wram_simp; exact hbase.reg_m, by wram_simp; exact hbase.reg_mh,
              by wram_simp; exact hbase.reg_nh, by wram_simp; exact hbase.reg_one⟩
            u_le := by wram_simp; omega
            reg_a := by wram_simp; omega
            reg_b := by wram_simp; omega
            reg_d := by wram_simp; omega
            reg_e := by wram_simp; rw [revOffVal_succ]
            off_eq := fun i hi => by wram_simp at hi ⊢; exact hoff' i hi
            cur_eq := fun i hi => by wram_simp at hi ⊢; exact hcur' i hi
            frame_lo := fun a ha => by wram_simp; exact hlo' a ha
            zero_hi := fun a ha => by wram_simp; exact hhi' a ha },
    by wram_simp; omega⟩

/-- Postcondition after writing the sentinel `revOff[N_H]` at the end of `revOffCode`. -/
private theorem revOffCode_sentinel_post {g v ansAddr fr n k m : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {y₁ : Data 20}
    (hinv₁ : RevOffInv g v ansAddr fr n k m edges flows mem₀ y₁)
    (hc_eq : y₁.regs ReachReg.rC = reachNH n) :
    let m' := Function.update y₁.mem (revOffBase fr n m k + reachNH n)
      (revOffVal edges flows (reachNH n))
    (∀ u, u ≤ reachNH n → m' (revOffBase fr n m k + u) = revOffVal edges flows u) ∧
      (∀ u, u < reachNH n → m' (revCurBase fr n m k + u) = revOffVal edges flows u) ∧
      (∀ a, a < revOffBase fr n m k → m' a = mem₀ a) ∧
      (∀ a, revTgtBase fr n m k ≤ a → m' a = 0) := by
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rcases Nat.eq_or_lt_of_le hu with rfl | hlt
    · simp only [Function.update_self]
    · have hne : revOffBase fr n m k + u ≠ revOffBase fr n m k + reachNH n := by omega
      simp only [Function.update_of_ne hne]
      exact hinv₁.off_eq u (by omega)
  · have hne : revCurBase fr n m k + u ≠ revOffBase fr n m k + reachNH n := by
      unfold revOffBase revCurBase; omega
    simp only [Function.update_of_ne hne]; exact hinv₁.cur_eq u (by omega)
  · have hne : a ≠ revOffBase fr n m k + reachNH n := by omega
    simp only [Function.update_of_ne hne]; exact hinv₁.frame_lo a ha
  · have hne : a ≠ revOffBase fr n m k + reachNH n := by unfold revOffBase revTgtBase at *; omega
    simp only [Function.update_of_ne hne]; exact hinv₁.zero_hi a ha

/-- Postcondition of Pass 2 (`revOffCode`): writes prefix sums into `revOffBase` and `revCurBase`,
preserves base registers and memory below `revOffBase`, and leaves memory at or above `revTgtBase`
equal to `0`. -/
structure RevOffPost (g v ansAddr fr n k m : ℕ) (edges : List Edge) (flows : List ℤ)
    (x y : Data 20) : Prop where
  /-- Base registers hold the reachability layout parameters. -/
  base_regs : ReachBaseRegs y g v ansAddr fr n k m
  /-- Entry `u` at `revOffBase` equals `revOffVal edges flows u` for all `u ≤ N_H`. -/
  off_eq : ∀ u, u ≤ reachNH n → y.mem (revOffBase fr n m k + u) = revOffVal edges flows u
  /-- Entry `u` at `revCurBase` equals `revOffVal edges flows u` for all `u < N_H`. -/
  cur_eq : ∀ u, u < reachNH n → y.mem (revCurBase fr n m k + u) = revOffVal edges flows u
  /-- Every memory cell strictly below `revOffBase` is unchanged. -/
  frame_below : ∀ a, a < revOffBase fr n m k → y.mem a = x.mem a
  /-- Every memory cell at or above `revTgtBase` is `0`. -/
  zero_above : ∀ a, revTgtBase fr n m k ≤ a → y.mem a = 0

/-- Specification of Pass 2 (`revOffCode`). -/
theorem revOffCode_spec {w g v ansAddr fr n k m : ℕ} {edges : List Edge}
    {flows : List ℤ} {x : Data 20}
    (hbase : ReachBaseRegs x g v ansAddr fr n k m)
    (hlen_e : edges.length = reachMH n m k)
    (hdeg : ∀ u, u < reachNH n → x.mem (revDegBase fr n m k + u) =
      revDegPrefix edges flows edges.length u)
    (hzero : ∀ a, revOffBase fr n m k ≤ a → x.mem a = 0)
    (hfit : Fits w (fr + reachScratchSize n m k)) :
    ∃ y, ExecWithin w revOffCode x y (10 * reachNH n + 12) ∧
      RevOffPost g v ansAddr fr n k m edges flows x y := by
  have hf : ∀ z, z ≤ fr + reachScratchSize n m k → Fits w z := fun z hz => hfit.of_le hz
  have hf1 : Fits w (fr + reachMH n m k) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf2 : Fits w (fr + reachMH n m k + reachMH n m k) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf3 : Fits w (fr + reachMH n m k + reachMH n m k + reachMH n m k) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf4 : Fits w (fr + reachMH n m k + reachMH n m k + reachMH n m k + reachMH n m k) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf5 : Fits w (fr + reachMH n m k + reachMH n m k + reachMH n m k + reachMH n m k +
      reachNH n) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf6 : Fits w (fr + reachMH n m k + reachMH n m k + reachMH n m k + reachMH n m k +
      reachNH n + reachNH n) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf7 : Fits w (fr + reachMH n m k + reachMH n m k + reachMH n m k + reachMH n m k +
      reachNH n + reachNH n + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  unfold revOffCode; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_fr, hbase.reg_mh, hbase.reg_nh, hbase.reg_one]
  refine WP.name fun d hd => ?_
  have hinv0 : RevOffInv g v ansAddr fr n k m edges flows x.mem d := by
    rw [hd]
    exact
      { base := ⟨by wram_simp; exact hbase.reg_g, by wram_simp; exact hbase.reg_v,
          by wram_simp; exact hbase.reg_ans, by wram_simp; exact hbase.reg_fr,
          by wram_simp; exact hbase.reg_n, by wram_simp; exact hbase.reg_k,
          by wram_simp; exact hbase.reg_m, by wram_simp; exact hbase.reg_mh,
          by wram_simp; exact hbase.reg_nh, by wram_simp; exact hbase.reg_one⟩
        u_le := by wram_simp; exact Nat.zero_le _
        reg_a := by wram_simp; unfold revDegBase; omega
        reg_b := by wram_simp; unfold revOffBase; omega
        reg_d := by wram_simp; unfold revCurBase; omega
        reg_e := by wram_simp; rw [revOffVal_zero]
        off_eq := fun _ hi => by wram_simp at hi
        cur_eq := fun _ hi => by wram_simp at hi
        frame_lo := fun _ _ => by wram_simp
        zero_hi := fun a ha => by
          wram_simp; exact hzero a (by unfold revOffBase revTgtBase at *; omega) }
  obtain ⟨y₁, hy₁, hinv₁, hdone⟩ := ExecWithin.loop_invariant
    (RevOffInv g v ansAddr fr n k m edges flows x.mem)
    (fun z => reachNH n - z.regs ReachReg.rC)
    (fun z hz hc => revOffBody_step hlen_e hdeg hfit hz hc) hinv0
  have hc_eq : y₁.regs ReachReg.rC = reachNH n := by
    simp only [Cond.holds_lt, hinv₁.base.reg_nh, not_lt] at hdone
    have := hinv₁.u_le; omega
  have hb₁ := hinv₁.base
  have hrb₁ : y₁.regs ReachReg.rB = revOffBase fr n m k + reachNH n := by rw [hinv₁.reg_b, hc_eq]
  have hre₁ : y₁.regs ReachReg.rE = revOffVal edges flows (reachNH n) := by rw [hinv₁.reg_e, hc_eq]
  obtain ⟨hoff', hcur', hlo', hhi'⟩ := revOffCode_sentinel_post hinv₁ hc_eq
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hrb₁, hre₁]
  exact ⟨⟨hb₁.reg_g, hb₁.reg_v, hb₁.reg_ans, hb₁.reg_fr, hb₁.reg_n, hb₁.reg_k, hb₁.reg_m,
    hb₁.reg_mh, hb₁.reg_nh, hb₁.reg_one⟩, hoff', hcur', hlo', hhi'⟩


end Papers.arxiv_2608_30945.RAM

end
