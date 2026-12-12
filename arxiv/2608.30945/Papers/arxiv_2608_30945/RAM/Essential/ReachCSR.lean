/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Essential.ReachCSRDeg
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Scattering targets and completing the reverse-residual CSR graph in `O(n + m + k)`

This file implements Pass 3 (`revScatterCode`) and combines Passes 1–3 (`buildRevCSRCode`) to
produce `HoldsRevCSR` in `O(n + m + k)` instructions.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM MinCostFlow

/-! ## Pass 3: Scatter reverse-residual targets into `revTgtBase` -/

/-- Substep 3a: if `flow[j] < cap[j]`, append `tail[j]` to vertex `head[j]`'s reverse slice. -/
@[expose] def revScatterFwdStep : Code Basis.standard 20 :=
  ram[
    ReachReg.rD ← *ReachReg.rP;
    ReachReg.rF ← *ReachReg.rE;
    if ReachReg.rD < ReachReg.rF then [
      ReachReg.rD ← *ReachReg.rS;
      ReachReg.rD ← ReachReg.rA + ReachReg.rD;
      ReachReg.rF ← *ReachReg.rD;
      ReachReg.rOut ← ReachReg.rB + ReachReg.rF;
      ReachReg.rF ← ReachReg.rF + ReachReg.rOne;
      *ReachReg.rD ← ReachReg.rF;
      ReachReg.rD ← *ReachReg.rQ;
      *ReachReg.rOut ← ReachReg.rD
    ] else [
      ReachReg.rD ← ReachReg.rD
    ]
  ]

/-- Substep 3b: if `0 < flow[j]`, append `head[j]` to vertex `tail[j]`'s reverse slice. -/
@[expose] def revScatterBwdStep : Code Basis.standard 20 :=
  ram[
    ReachReg.rD ← *ReachReg.rP;
    ReachReg.rF ← #0;
    if ReachReg.rF < ReachReg.rD then [
      ReachReg.rD ← *ReachReg.rQ;
      ReachReg.rD ← ReachReg.rA + ReachReg.rD;
      ReachReg.rF ← *ReachReg.rD;
      ReachReg.rOut ← ReachReg.rB + ReachReg.rF;
      ReachReg.rF ← ReachReg.rF + ReachReg.rOne;
      *ReachReg.rD ← ReachReg.rF;
      ReachReg.rD ← *ReachReg.rS;
      *ReachReg.rOut ← ReachReg.rD
    ] else [
      ReachReg.rD ← ReachReg.rD
    ]
  ]

/-- Loop body of Pass 3 (`revScatterCode`). -/
@[expose] def revScatterBody : Code Basis.standard 20 :=
  .seq revScatterFwdStep (.seq revScatterBwdStep revDegAdvance)

/-- Pass 3 code: scatter reverse-residual targets into `revTgtBase`. -/
@[expose] def revScatterCode : Code Basis.standard 20 :=
  ram[
    ReachReg.rP ← ReachReg.rFr;
    ReachReg.rQ ← ReachReg.rP + ReachReg.rMH;
    ReachReg.rS ← ReachReg.rQ + ReachReg.rMH;
    ReachReg.rE ← ReachReg.rS + ReachReg.rMH;
    ReachReg.rA ← ReachReg.rE + ReachReg.rMH;
    ReachReg.rA ← ReachReg.rA + ReachReg.rNH;
    ReachReg.rA ← ReachReg.rA + ReachReg.rNH;
    ReachReg.rA ← ReachReg.rA + ReachReg.rOne;
    ReachReg.rB ← ReachReg.rA + ReachReg.rNH;
    ReachReg.rC ← #0;
    ⟪.loop (.lt ReachReg.rC ReachReg.rMH) revScatterBody⟫
  ]

/-- Loop invariant for Pass 3 (`revScatterCode`). -/
private structure RevScatterInv (g v ansAddr fr n k m : ℕ) (edges : List Edge) (flows : List ℤ)
    (mem₀ : ℕ → ℕ) (d : Data 20) : Prop where
  base : ReachBaseRegs d g v ansAddr fr n k m
  j_le : d.regs ReachReg.rC ≤ reachMH n m k
  reg_p : d.regs ReachReg.rP = flowBase fr + d.regs ReachReg.rC
  reg_q : d.regs ReachReg.rQ = tailBase fr n m k + d.regs ReachReg.rC
  reg_s : d.regs ReachReg.rS = headBase fr n m k + d.regs ReachReg.rC
  reg_e : d.regs ReachReg.rE = capBase fr n m k + d.regs ReachReg.rC
  reg_a : d.regs ReachReg.rA = revCurBase fr n m k
  reg_b : d.regs ReachReg.rB = revTgtBase fr n m k
  cur_eq : ∀ u, u < reachNH n →
    d.mem (revCurBase fr n m k + u) =
      revOffVal edges flows u + revDegPrefix edges flows (d.regs ReachReg.rC) u
  sound : ∀ u, u < reachNH n → ∀ p,
    revOffVal edges flows u ≤ p →
    p < revOffVal edges flows u + revDegPrefix edges flows (d.regs ReachReg.rC) u →
    d.mem (revTgtBase fr n m k + p) < reachNH n ∧
      HasResidualArc edges flows (d.mem (revTgtBase fr n m k + p)) u
  complete : ∀ i, i < d.regs ReachReg.rC → ∀ (hie : i < edges.length),
    (flows.getD i 0 < edges[i].upper →
      ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
        p < revOffVal edges flows edges[i].head +
          revDegPrefix edges flows (d.regs ReachReg.rC) edges[i].head ∧
        d.mem (revTgtBase fr n m k + p) = edges[i].tail) ∧
    (0 < flows.getD i 0 →
      ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
        p < revOffVal edges flows edges[i].tail +
          revDegPrefix edges flows (d.regs ReachReg.rC) edges[i].tail ∧
        d.mem (revTgtBase fr n m k + p) = edges[i].head)
  frame_lo : ∀ a, a < revCurBase fr n m k → d.mem a = mem₀ a
  zero_hi : ∀ a, reachArrBase fr n m k ≤ a → d.mem a = 0

/-- Helper: appending target `w` into bucket `u₀` at position `pos = revOffVal u₀ + cur` preserves
all previously scattered entries and adds `(u₀, w)`. -/
private theorem scatter_write_update {fr n m k u₀ w cur : ℕ} {edges : List Edge} {flows : List ℤ}
    {mem : ℕ → ℕ} {curFn : ℕ → ℕ}
    (hu₀ : u₀ < reachNH n) (hw : w < reachNH n) (hres : HasResidualArc edges flows w u₀)
    (hcur_u₀ : curFn u₀ = cur)
    (hcur_lt : cur < revDegPrefix edges flows edges.length u₀)
    (hcur_le : ∀ u, u < reachNH n → curFn u ≤ revDegPrefix edges flows edges.length u)
    (hcur_eq : ∀ u, u < reachNH n →
      mem (revCurBase fr n m k + u) = revOffVal edges flows u + curFn u)
    (hsound : ∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
      p < revOffVal edges flows u + curFn u →
      mem (revTgtBase fr n m k + p) < reachNH n ∧
        HasResidualArc edges flows (mem (revTgtBase fr n m k + p)) u) :
    let pos := revOffVal edges flows u₀ + cur
    let mem' := Function.update
      (Function.update mem (revCurBase fr n m k + u₀) (pos + 1))
      (revTgtBase fr n m k + pos) w
    (∀ u, u < reachNH n →
      mem' (revCurBase fr n m k + u) =
        revOffVal edges flows u + (curFn u + if u₀ = u then 1 else 0)) ∧
    (∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
      p < revOffVal edges flows u + (curFn u + if u₀ = u then 1 else 0) →
      mem' (revTgtBase fr n m k + p) < reachNH n ∧
        HasResidualArc edges flows (mem' (revTgtBase fr n m k + p)) u) ∧
    (∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
      p < revOffVal edges flows u + curFn u →
      mem' (revTgtBase fr n m k + p) = mem (revTgtBase fr n m k + p)) ∧
    mem' (revTgtBase fr n m k + pos) = w := by
  intro pos mem'
  have hpos_lt_next : pos < revOffVal edges flows (u₀ + 1) := by
    rw [revOffVal_succ]; dsimp only [pos]; omega
  have hdisj : ∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
      p < revOffVal edges flows u + curFn u → p ≠ pos := by
    intro u hu p hp1 hp2 heq
    have hp_lt_u1 : p < revOffVal edges flows (u + 1) := by
      rw [revOffVal_succ]; have := hcur_le u hu; omega
    by_cases hu_eq : u = u₀
    · subst hu_eq; dsimp only [pos] at heq; omega
    · rcases Nat.lt_or_gt_of_ne hu_eq with hlt | hgt
      · have := revOffVal_mono edges flows (show u + 1 ≤ u₀ by omega)
        dsimp only [pos] at heq; omega
      · have := revOffVal_mono edges flows (show u₀ + 1 ≤ u by omega)
        omega
  have hpres : ∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
      p < revOffVal edges flows u + curFn u →
      mem' (revTgtBase fr n m k + p) = mem (revTgtBase fr n m k + p) := by
    intro u hu p hp1 hp2
    have hne1 : revTgtBase fr n m k + p ≠ revTgtBase fr n m k + pos := by
      have := hdisj u hu p hp1 hp2; omega
    have hne2 : revTgtBase fr n m k + p ≠ revCurBase fr n m k + u₀ := by
      unfold revCurBase revTgtBase; omega
    simp only [mem', Function.update_of_ne hne1, Function.update_of_ne hne2]
  refine ⟨?_, ?_, hpres, by simp only [mem', Function.update_self]⟩
  · intro u hu
    have hne_tgt : revCurBase fr n m k + u ≠ revTgtBase fr n m k + pos := by
      unfold revCurBase revTgtBase; omega
    simp only [mem', Function.update_of_ne hne_tgt]
    by_cases htu : u₀ = u
    · subst htu; simp only [Function.update_self, ↓reduceIte, pos, hcur_u₀]; omega
    · have hne : revCurBase fr n m k + u ≠ revCurBase fr n m k + u₀ := by omega
      simp only [Function.update_of_ne hne, ite_eq_right htu, Nat.add_zero, hcur_eq u hu]
  · intro u hu p hp1 hp2
    by_cases hpu : p = pos ∧ u = u₀
    · obtain ⟨rfl, rfl⟩ := hpu
      simp only [mem', Function.update_self]; exact ⟨hw, hres⟩
    · have hp_lt : p < revOffVal edges flows u + curFn u := by
        by_cases hu_eq : u₀ = u
        · subst hu_eq; simp only [↓reduceIte] at hp2
          have hne : p ≠ pos := fun h => hpu ⟨h, rfl⟩
          dsimp only [pos] at hne; omega
        · simp only [ite_eq_right hu_eq, Nat.add_zero] at hp2; exact hp2
      rw [hpres u hu p hp1 hp_lt]
      exact hsound u hu p hp1 hp_lt

/-- Position bound `revOffVal u + c < 2 * M_H` when `c` is strictly below the total reverse degree
of vertex `u`. -/
private theorem revScatter_pos_bnd {n m k u c : ℕ} {edges : List Edge} {flows : List ℤ}
    (hlen : edges.length = reachMH n m k) (hu : u < reachNH n)
    (hlt : c < revDegPrefix edges flows edges.length u) :
    revOffVal edges flows u + c < 2 * reachMH n m k := by
  have h1 := revOffVal_end_le (reachNH n) edges flows
  have h2 := revOffVal_mono edges flows (show u + 1 ≤ reachNH n by omega)
  rw [revOffVal_succ] at h2; rw [hlen] at h1; omega

/-- Combine preserved base and pointer registers with the memory postconditions of a scatter
substep (only `rD`, `rF`, `rOut` are modified). -/
private theorem revScatterStep_post {g v ansAddr fr n k m j : ℕ} {d z : Data 20} {P : Prop}
    (hbase : ReachBaseRegs d g v ansAddr fr n k m)
    (hrC : d.regs ReachReg.rC = j) (hrP : d.regs ReachReg.rP = flowBase fr + j)
    (hrQ : d.regs ReachReg.rQ = tailBase fr n m k + j)
    (hrS : d.regs ReachReg.rS = headBase fr n m k + j)
    (hrE : d.regs ReachReg.rE = capBase fr n m k + j)
    (hrA : d.regs ReachReg.rA = revCurBase fr n m k)
    (hrB : d.regs ReachReg.rB = revTgtBase fr n m k)
    (hreg : ∀ r, r ≠ ReachReg.rD → r ≠ ReachReg.rF → r ≠ ReachReg.rOut → z.regs r = d.regs r)
    (hP : P) :
    ReachBaseRegs z g v ansAddr fr n k m ∧
      z.regs ReachReg.rC = j ∧ z.regs ReachReg.rP = flowBase fr + j ∧
      z.regs ReachReg.rQ = tailBase fr n m k + j ∧
      z.regs ReachReg.rS = headBase fr n m k + j ∧
      z.regs ReachReg.rE = capBase fr n m k + j ∧
      z.regs ReachReg.rA = revCurBase fr n m k ∧
      z.regs ReachReg.rB = revTgtBase fr n m k ∧ P :=
  ⟨⟨(hreg _ (by decide) (by decide) (by decide)).trans hbase.reg_g,
    (hreg _ (by decide) (by decide) (by decide)).trans hbase.reg_v,
    (hreg _ (by decide) (by decide) (by decide)).trans hbase.reg_ans,
    (hreg _ (by decide) (by decide) (by decide)).trans hbase.reg_fr,
    (hreg _ (by decide) (by decide) (by decide)).trans hbase.reg_n,
    (hreg _ (by decide) (by decide) (by decide)).trans hbase.reg_k,
    (hreg _ (by decide) (by decide) (by decide)).trans hbase.reg_m,
    (hreg _ (by decide) (by decide) (by decide)).trans hbase.reg_mh,
    (hreg _ (by decide) (by decide) (by decide)).trans hbase.reg_nh,
    (hreg _ (by decide) (by decide) (by decide)).trans hbase.reg_one⟩,
    (hreg _ (by decide) (by decide) (by decide)).trans hrC,
    (hreg _ (by decide) (by decide) (by decide)).trans hrP,
    (hreg _ (by decide) (by decide) (by decide)).trans hrQ,
    (hreg _ (by decide) (by decide) (by decide)).trans hrS,
    (hreg _ (by decide) (by decide) (by decide)).trans hrE,
    (hreg _ (by decide) (by decide) (by decide)).trans hrA,
    (hreg _ (by decide) (by decide) (by decide)).trans hrB, hP⟩

/-- Memory postconditions for the taken branch (`f_j < u_j`) of `revScatterFwdStep`. -/
private theorem revScatterFwd_taken_mem {g v ansAddr fr n k m j : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (harcs : HoldsNonRetArcs mem₀ fr n m k edges) (hflows : HoldsNonRetFlows mem₀ fr n m k flows)
    (hinv : RevScatterInv g v ansAddr fr n k m edges flows mem₀ d)
    (hj_eq : d.regs ReachReg.rC = j) (hj_e : j < edges.length)
    (hlt : flows.getD j 0 < edges[j].upper) :
    let pos := revOffVal edges flows edges[j].head + revDegPrefix edges flows j edges[j].head
    let m' := Function.update
      (Function.update d.mem (revCurBase fr n m k + edges[j].head) (pos + 1))
      (revTgtBase fr n m k + pos) edges[j].tail
    (∀ u, u < reachNH n → m' (revCurBase fr n m k + u) =
        revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u)) ∧
      (∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
        p < revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u) →
        m' (revTgtBase fr n m k + p) < reachNH n ∧
          HasResidualArc edges flows (m' (revTgtBase fr n m k + p)) u) ∧
      (∀ i, i < j → ∀ (hie : i < edges.length),
        (flows.getD i 0 < edges[i].upper →
          ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
            p < revOffVal edges flows edges[i].head +
              (revDegPrefix edges flows j edges[i].head + revFwdInc edges flows j edges[i].head) ∧
            m' (revTgtBase fr n m k + p) = edges[i].tail) ∧
        (0 < flows.getD i 0 →
          ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
            p < revOffVal edges flows edges[i].tail +
              (revDegPrefix edges flows j edges[i].tail + revFwdInc edges flows j edges[i].tail) ∧
            m' (revTgtBase fr n m k + p) = edges[i].head)) ∧
      (∀ _ : j < edges.length, flows.getD j 0 < edges[j].upper →
        ∃ p, revOffVal edges flows edges[j].head ≤ p ∧
          p < revOffVal edges flows edges[j].head +
            (revDegPrefix edges flows j edges[j].head + revFwdInc edges flows j edges[j].head) ∧
          m' (revTgtBase fr n m k + p) = edges[j].tail) ∧
      (∀ a, a < revCurBase fr n m k → m' a = mem₀ a) ∧
      (∀ a, reachArrBase fr n m k ≤ a → m' a = 0) := by
  have hhead_lt : edges[j].head < reachNH n := (harcs.ends_lt j hj_e).right
  have htail_lt : edges[j].tail < reachNH n := (harcs.ends_lt j hj_e).left
  have hstrict : revDegPrefix edges flows j edges[j].head <
      revDegPrefix edges flows edges.length edges[j].head := by
    have hstep : revDegPrefix edges flows j edges[j].head + 1 ≤
        revDegPrefix edges flows (j + 1) edges[j].head := by
      simp only [revDegPrefix, revFwdInc, hj_e, ↓reduceDIte, hlt, and_self, ↓reduceIte]; omega
    exact lt_of_lt_of_le (by omega) (hstep.trans (revDegPrefix_mono edges flows (by omega) _))
  have hres : HasResidualArc edges flows edges[j].tail edges[j].head :=
    ⟨(edges[j], flows.getD j 0), mem_zip_of_idx (harcs.len_eq ▸ hflows.len_ge) hj_e,
      Or.inl ⟨rfl, rfl, hlt⟩⟩
  have hcur_le : ∀ u, u < reachNH n →
      revDegPrefix edges flows j u ≤ revDegPrefix edges flows edges.length u := fun u _ =>
    revDegPrefix_mono edges flows (by omega) u
  obtain ⟨hupd_cur, hupd_sound, hupd_pres, hupd_at⟩ :=
    scatter_write_update hhead_lt htail_lt hres rfl hstrict hcur_le
      (by simpa only [hj_eq] using hinv.cur_eq) (by simpa only [hj_eq] using hinv.sound)
  have hfwd_eq : ∀ u, revFwdInc edges flows j u = if edges[j].head = u then 1 else 0 := fun u => by
    simp only [revFwdInc, hj_e, ↓reduceDIte, hlt, true_and]
  have hpos_bnd := revScatter_pos_bnd harcs.len_eq hhead_lt hstrict
  refine ⟨fun u hu => by simp only [hfwd_eq]; exact hupd_cur u hu,
    fun u hu p hp1 hp2 => by simp only [hfwd_eq] at hp2 ⊢; exact hupd_sound u hu p hp1 hp2,
    ?_, ?_, ?_, ?_⟩
  · intro i hi hie
    obtain ⟨hc1, hc2⟩ := hinv.complete i (by omega) hie
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨p, hp1, hp2, hpe⟩ := hc1 h; rw [hj_eq] at hp2
      exact ⟨p, hp1, by omega, by rw [hupd_pres _ (harcs.ends_lt i hie).right p hp1 hp2, hpe]⟩
    · obtain ⟨p, hp1, hp2, hpe⟩ := hc2 h; rw [hj_eq] at hp2
      exact ⟨p, hp1, by omega, by rw [hupd_pres _ (harcs.ends_lt i hie).left p hp1 hp2, hpe]⟩
  · intro _ _
    exact ⟨revOffVal edges flows edges[j].head + revDegPrefix edges flows j edges[j].head,
      by omega, by simp only [hfwd_eq, ↓reduceIte]; omega, hupd_at⟩
  · intro a ha
    have h1 : a ≠ revTgtBase fr n m k + (revOffVal edges flows edges[j].head +
        revDegPrefix edges flows j edges[j].head) := by unfold revCurBase revTgtBase at *; omega
    have h2 : a ≠ revCurBase fr n m k + edges[j].head := by omega
    simp only [Function.update_of_ne h1, Function.update_of_ne h2]
    exact hinv.frame_lo a ha
  · intro a ha
    have h1 : a ≠ revTgtBase fr n m k + (revOffVal edges flows edges[j].head +
        revDegPrefix edges flows j edges[j].head) := by unfold revTgtBase reachArrBase at *; omega
    have h2 : a ≠ revCurBase fr n m k + edges[j].head := by
      unfold revCurBase reachArrBase at *; omega
    simp only [Function.update_of_ne h1, Function.update_of_ne h2]; exact hinv.zero_hi a ha

/-- Memory postconditions for the not-taken branch (`¬(f_j < u_j)`) of `revScatterFwdStep`. -/
private theorem revScatterFwd_nottaken_mem {g v ansAddr fr n k m j : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hinv : RevScatterInv g v ansAddr fr n k m edges flows mem₀ d)
    (hj_eq : d.regs ReachReg.rC = j) (hj_e : j < edges.length)
    (hge : ¬(flows.getD j 0 < edges[j].upper)) :
    (∀ u, u < reachNH n → d.mem (revCurBase fr n m k + u) =
        revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u)) ∧
      (∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
        p < revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u) →
        d.mem (revTgtBase fr n m k + p) < reachNH n ∧
          HasResidualArc edges flows (d.mem (revTgtBase fr n m k + p)) u) ∧
      (∀ i, i < j → ∀ (hie : i < edges.length),
        (flows.getD i 0 < edges[i].upper →
          ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
            p < revOffVal edges flows edges[i].head +
              (revDegPrefix edges flows j edges[i].head + revFwdInc edges flows j edges[i].head) ∧
            d.mem (revTgtBase fr n m k + p) = edges[i].tail) ∧
        (0 < flows.getD i 0 →
          ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
            p < revOffVal edges flows edges[i].tail +
              (revDegPrefix edges flows j edges[i].tail + revFwdInc edges flows j edges[i].tail) ∧
            d.mem (revTgtBase fr n m k + p) = edges[i].head)) ∧
      (∀ hie : j < edges.length, flows.getD j 0 < edges[j].upper →
        ∃ p, revOffVal edges flows edges[j].head ≤ p ∧
          p < revOffVal edges flows edges[j].head +
            (revDegPrefix edges flows j edges[j].head + revFwdInc edges flows j edges[j].head) ∧
          d.mem (revTgtBase fr n m k + p) = edges[j].tail) ∧
      (∀ a, a < revCurBase fr n m k → d.mem a = mem₀ a) ∧
      (∀ a, reachArrBase fr n m k ≤ a → d.mem a = 0) := by
  have hfwd0 : ∀ u, revFwdInc edges flows j u = 0 := fun u => by
    simp only [revFwdInc, hj_e, ↓reduceDIte, hge, false_and, ↓reduceIte]
  exact ⟨fun u hu => by simp only [hfwd0, Nat.add_zero]; simpa only [hj_eq] using hinv.cur_eq u hu,
    fun u hu p hp1 hp2 => by
      simp only [hfwd0, Nat.add_zero] at hp2 ⊢
      exact hinv.sound u hu p hp1 (by simpa only [hj_eq] using hp2),
    fun i hi hie => by
      simp only [hfwd0, Nat.add_zero]
      simpa only [hj_eq] using hinv.complete i (by omega) hie,
    fun _ hlt => absurd hlt hge, hinv.frame_lo, hinv.zero_hi⟩

/-- Helper for Substep 3a (`revScatterFwdStep`). -/
private theorem revScatterFwdStep_exec {w g v ansAddr fr n k m : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (harcs : HoldsNonRetArcs mem₀ fr n m k edges) (hflows : HoldsNonRetFlows mem₀ fr n m k flows)
    (hfit : Fits w (fr + reachScratchSize n m k))
    (hinv : RevScatterInv g v ansAddr fr n k m edges flows mem₀ d)
    (hj : d.regs ReachReg.rC < reachMH n m k) :
    let j := d.regs ReachReg.rC
    ∃ z, ExecWithin w revScatterFwdStep d z 12 ∧
      ReachBaseRegs z g v ansAddr fr n k m ∧
      z.regs ReachReg.rC = j ∧ z.regs ReachReg.rP = flowBase fr + j ∧
      z.regs ReachReg.rQ = tailBase fr n m k + j ∧
      z.regs ReachReg.rS = headBase fr n m k + j ∧
      z.regs ReachReg.rE = capBase fr n m k + j ∧
      z.regs ReachReg.rA = revCurBase fr n m k ∧
      z.regs ReachReg.rB = revTgtBase fr n m k ∧
      (∀ u, u < reachNH n → z.mem (revCurBase fr n m k + u) =
        revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u)) ∧
      (∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
        p < revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u) →
        z.mem (revTgtBase fr n m k + p) < reachNH n ∧
          HasResidualArc edges flows (z.mem (revTgtBase fr n m k + p)) u) ∧
      (∀ i, i < j → ∀ (hie : i < edges.length),
        (flows.getD i 0 < edges[i].upper →
          ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
            p < revOffVal edges flows edges[i].head +
              (revDegPrefix edges flows j edges[i].head + revFwdInc edges flows j edges[i].head) ∧
            z.mem (revTgtBase fr n m k + p) = edges[i].tail) ∧
        (0 < flows.getD i 0 →
          ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
            p < revOffVal edges flows edges[i].tail +
              (revDegPrefix edges flows j edges[i].tail + revFwdInc edges flows j edges[i].tail) ∧
            z.mem (revTgtBase fr n m k + p) = edges[i].head)) ∧
      (∀ hie : j < edges.length, flows.getD j 0 < edges[j].upper →
        ∃ p, revOffVal edges flows edges[j].head ≤ p ∧
          p < revOffVal edges flows edges[j].head +
            (revDegPrefix edges flows j edges[j].head + revFwdInc edges flows j edges[j].head) ∧
          z.mem (revTgtBase fr n m k + p) = edges[j].tail) ∧
      (∀ a, a < revCurBase fr n m k → z.mem a = mem₀ a) ∧
      (∀ a, reachArrBase fr n m k ≤ a → z.mem a = 0) := by
  set j := d.regs ReachReg.rC with hj_eq
  have hj_e : j < edges.length := by rw [harcs.len_eq]; exact hj
  have hbase := hinv.base
  have hmem_f : d.mem (flowBase fr + j) = mem₀ (flowBase fr + j) :=
    hinv.frame_lo _ (by unfold flowBase revCurBase; omega)
  have hmem_c : d.mem (capBase fr n m k + j) = mem₀ (capBase fr n m k + j) :=
    hinv.frame_lo _ (by unfold capBase revCurBase; omega)
  have hmem_h : d.mem (headBase fr n m k + j) = edges[j].head := by
    rw [hinv.frame_lo _ (by unfold headBase revCurBase; omega)]; exact harcs.head_eq j hj_e
  have hmem_t : d.mem (tailBase fr n m k + j) = edges[j].tail := by
    rw [hinv.frame_lo _ (by unfold tailBase revCurBase; omega)]; exact harcs.tail_eq j hj_e
  have hhead_lt : edges[j].head < reachNH n := (harcs.ends_lt j hj_e).right
  have hmem_cur : d.mem (revCurBase fr n m k + edges[j].head) =
      revOffVal edges flows edges[j].head + revDegPrefix edges flows j edges[j].head :=
    hinv.cur_eq _ hhead_lt
  have hfc_iff : mem₀ (flowBase fr + j) < mem₀ (capBase fr n m k + j) ↔
      flows.getD j 0 < edges[j].upper := by
    rw [← harcs.cap_eq j hj_e, ← hflows.flow_eq j hj]; exact Int.ofNat_lt.symm
  have hne_t_cur : tailBase fr n m k + j ≠ revCurBase fr n m k + edges[j].head := by
    unfold tailBase revCurBase; omega
  have hf_cur_addr : Fits w (revCurBase fr n m k + edges[j].head) :=
    hfit.of_le (by unfold revCurBase reachScratchSize reachMH reachNH at *; omega)
  have hpos_of_lt : flows.getD j 0 < edges[j].upper →
      revOffVal edges flows edges[j].head + revDegPrefix edges flows j edges[j].head <
        2 * reachMH n m k := fun hlt => by
    have hstep : revDegPrefix edges flows j edges[j].head + 1 ≤
        revDegPrefix edges flows (j + 1) edges[j].head := by
      simp only [revDegPrefix, revFwdInc, hj_e, ↓reduceDIte, hlt, and_self, ↓reduceIte]; omega
    exact revScatter_pos_bnd harcs.len_eq hhead_lt
      (lt_of_lt_of_le (by omega) (hstep.trans (revDegPrefix_mono edges flows (by omega) _)))
  unfold revScatterFwdStep; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_one, hinv.reg_p, hinv.reg_e, hinv.reg_s, hinv.reg_q, hinv.reg_a, hinv.reg_b,
    hj_eq.symm, hmem_f, hmem_c, hmem_h, hmem_cur, Function.update_of_ne hne_t_cur, hmem_t]
  · exact revScatterStep_post hbase hj_eq.symm hinv.reg_p hinv.reg_q hinv.reg_s hinv.reg_e
      hinv.reg_a hinv.reg_b
      (fun r h1 h2 h3 => by
        simp only [Data.set_regs, Data.write_regs, Function.update_of_ne h1,
          Function.update_of_ne h2, Function.update_of_ne h3])
      (by simpa only [Data.set_mem, Data.write_mem] using
        revScatterFwd_taken_mem harcs hflows hinv hj_eq.symm hj_e (hfc_iff.mp hc))
  · exact revScatterStep_post hbase hj_eq.symm hinv.reg_p hinv.reg_q hinv.reg_s hinv.reg_e
      hinv.reg_a hinv.reg_b
      (fun r h1 h2 _ => by
        simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2])
      (by simpa only [Data.set_mem] using
        revScatterFwd_nottaken_mem hinv hj_eq.symm hj_e (fun h => hc (hfc_iff.mpr h)))
  · have := hpos_of_lt (hfc_iff.mp hc)
    exact hfit.of_le (by unfold revTgtBase reachScratchSize reachMH reachNH at *; omega)
  · have := hpos_of_lt (hfc_iff.mp hc)
    exact hfit.of_le (by unfold reachScratchSize reachMH reachNH at *; omega)

/-- Completeness preservation for the taken branch (`0 < f_j`) of `revScatterBwdStep`. -/
private theorem revScatterBwd_taken_complete {fr n k m j : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ m' : ℕ → ℕ} {d : Data 20}
    (harcs : HoldsNonRetArcs mem₀ fr n m k edges)
    (hj_e : j < edges.length)
    (hbwd_eq : ∀ u, revBwdInc edges flows j u = if edges[j].tail = u then 1 else 0)
    (hupd_pres : ∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
      p < revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u) →
      m' (revTgtBase fr n m k + p) = d.mem (revTgtBase fr n m k + p))
    (hupd_at : m' (revTgtBase fr n m k + (revOffVal edges flows edges[j].tail +
      (revDegPrefix edges flows j edges[j].tail + revFwdInc edges flows j edges[j].tail))) =
      edges[j].head)
    (hcomp_prev : ∀ i, i < j → ∀ (hie : i < edges.length),
      (flows.getD i 0 < edges[i].upper →
        ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
          p < revOffVal edges flows edges[i].head +
            (revDegPrefix edges flows j edges[i].head + revFwdInc edges flows j edges[i].head) ∧
          d.mem (revTgtBase fr n m k + p) = edges[i].tail) ∧
      (0 < flows.getD i 0 →
        ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
          p < revOffVal edges flows edges[i].tail +
            (revDegPrefix edges flows j edges[i].tail + revFwdInc edges flows j edges[i].tail) ∧
          d.mem (revTgtBase fr n m k + p) = edges[i].head))
    (hcomp_j_fwd : ∀ hie : j < edges.length, flows.getD j 0 < edges[j].upper →
      ∃ p, revOffVal edges flows edges[j].head ≤ p ∧
        p < revOffVal edges flows edges[j].head +
          (revDegPrefix edges flows j edges[j].head + revFwdInc edges flows j edges[j].head) ∧
        d.mem (revTgtBase fr n m k + p) = edges[j].tail) :
    ∀ i, i < j + 1 → ∀ (hie : i < edges.length),
      (flows.getD i 0 < edges[i].upper →
        ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
          p < revOffVal edges flows edges[i].head +
            revDegPrefix edges flows (j + 1) edges[i].head ∧
          m' (revTgtBase fr n m k + p) = edges[i].tail) ∧
      (0 < flows.getD i 0 →
        ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
          p < revOffVal edges flows edges[i].tail +
            revDegPrefix edges flows (j + 1) edges[i].tail ∧
          m' (revTgtBase fr n m k + p) = edges[i].head) := by
  intro i hi hie
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · obtain ⟨hc1, hc2⟩ := hcomp_prev i hlt hie
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨p, hp1, hp2, hpe⟩ := hc1 h
      exact ⟨p, hp1, by simp only [revDegPrefix]; omega,
        by rw [hupd_pres _ (harcs.ends_lt i hie).right p hp1 hp2, hpe]⟩
    · obtain ⟨p, hp1, hp2, hpe⟩ := hc2 h
      exact ⟨p, hp1, by simp only [revDegPrefix]; omega,
        by rw [hupd_pres _ (harcs.ends_lt i hie).left p hp1 hp2, hpe]⟩
  · refine ⟨fun h => ?_, fun _ => ?_⟩
    · obtain ⟨p, hp1, hp2, hpe⟩ := hcomp_j_fwd hie h
      exact ⟨p, hp1, by simp only [revDegPrefix]; omega,
        by rw [hupd_pres _ (harcs.ends_lt i hj_e).right p hp1 hp2, hpe]⟩
    · exact ⟨revOffVal edges flows edges[i].tail +
          (revDegPrefix edges flows i edges[i].tail + revFwdInc edges flows i edges[i].tail),
        by omega, by simp only [revDegPrefix, hbwd_eq, ↓reduceIte]; omega, hupd_at⟩

/-- Memory postconditions for the taken branch (`0 < f_j`) of `revScatterBwdStep`. -/
private theorem revScatterBwd_taken_mem {fr n k m j : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (harcs : HoldsNonRetArcs mem₀ fr n m k edges) (hflows : HoldsNonRetFlows mem₀ fr n m k flows)
    (hj_e : j < edges.length) (hpos : 0 < flows.getD j 0)
    (hcur : ∀ u, u < reachNH n → d.mem (revCurBase fr n m k + u) =
      revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u))
    (hsound : ∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
      p < revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u) →
      d.mem (revTgtBase fr n m k + p) < reachNH n ∧
        HasResidualArc edges flows (d.mem (revTgtBase fr n m k + p)) u)
    (hcomp_prev : ∀ i, i < j → ∀ (hie : i < edges.length),
      (flows.getD i 0 < edges[i].upper →
        ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
          p < revOffVal edges flows edges[i].head +
            (revDegPrefix edges flows j edges[i].head + revFwdInc edges flows j edges[i].head) ∧
          d.mem (revTgtBase fr n m k + p) = edges[i].tail) ∧
      (0 < flows.getD i 0 →
        ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
          p < revOffVal edges flows edges[i].tail +
            (revDegPrefix edges flows j edges[i].tail + revFwdInc edges flows j edges[i].tail) ∧
          d.mem (revTgtBase fr n m k + p) = edges[i].head))
    (hcomp_j_fwd : ∀ hie : j < edges.length, flows.getD j 0 < edges[j].upper →
      ∃ p, revOffVal edges flows edges[j].head ≤ p ∧
        p < revOffVal edges flows edges[j].head +
          (revDegPrefix edges flows j edges[j].head + revFwdInc edges flows j edges[j].head) ∧
        d.mem (revTgtBase fr n m k + p) = edges[j].tail)
    (hlo : ∀ a, a < revCurBase fr n m k → d.mem a = mem₀ a)
    (hhi : ∀ a, reachArrBase fr n m k ≤ a → d.mem a = 0) :
    let pos := revOffVal edges flows edges[j].tail +
      (revDegPrefix edges flows j edges[j].tail + revFwdInc edges flows j edges[j].tail)
    let m' := Function.update
      (Function.update d.mem (revCurBase fr n m k + edges[j].tail) (pos + 1))
      (revTgtBase fr n m k + pos) edges[j].head
    (∀ u, u < reachNH n → m' (revCurBase fr n m k + u) =
        revOffVal edges flows u + revDegPrefix edges flows (j + 1) u) ∧
      (∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
        p < revOffVal edges flows u + revDegPrefix edges flows (j + 1) u →
        m' (revTgtBase fr n m k + p) < reachNH n ∧
          HasResidualArc edges flows (m' (revTgtBase fr n m k + p)) u) ∧
      (∀ i, i < j + 1 → ∀ (hie : i < edges.length),
        (flows.getD i 0 < edges[i].upper →
          ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
            p < revOffVal edges flows edges[i].head +
              revDegPrefix edges flows (j + 1) edges[i].head ∧
            m' (revTgtBase fr n m k + p) = edges[i].tail) ∧
        (0 < flows.getD i 0 →
          ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
            p < revOffVal edges flows edges[i].tail +
              revDegPrefix edges flows (j + 1) edges[i].tail ∧
            m' (revTgtBase fr n m k + p) = edges[i].head)) ∧
      (∀ a, a < revCurBase fr n m k → m' a = mem₀ a) ∧
      (∀ a, reachArrBase fr n m k ≤ a → m' a = 0) := by
  have htail_lt : edges[j].tail < reachNH n := (harcs.ends_lt j hj_e).left
  have hhead_lt : edges[j].head < reachNH n := (harcs.ends_lt j hj_e).right
  have hcur_le : ∀ u, u < reachNH n →
      revDegPrefix edges flows j u + revFwdInc edges flows j u ≤
        revDegPrefix edges flows edges.length u := fun u _ =>
    (by simp only [revDegPrefix]; omega : _ ≤ revDegPrefix edges flows (j + 1) u).trans
      (revDegPrefix_mono edges flows (by omega) u)
  have hstrict : revDegPrefix edges flows j edges[j].tail +
      revFwdInc edges flows j edges[j].tail <
      revDegPrefix edges flows edges.length edges[j].tail := by
    have hstep : revDegPrefix edges flows j edges[j].tail +
        revFwdInc edges flows j edges[j].tail + 1 ≤
        revDegPrefix edges flows (j + 1) edges[j].tail := by
      simp only [revDegPrefix, revBwdInc, hj_e, ↓reduceDIte, hpos, and_self, ↓reduceIte]; omega
    exact lt_of_lt_of_le (by omega) (hstep.trans (revDegPrefix_mono edges flows (by omega) _))
  have hres : HasResidualArc edges flows edges[j].head edges[j].tail :=
    ⟨(edges[j], flows.getD j 0), mem_zip_of_idx (harcs.len_eq ▸ hflows.len_ge) hj_e,
      Or.inr ⟨rfl, rfl, hpos⟩⟩
  obtain ⟨hupd_cur, hupd_sound, hupd_pres, hupd_at⟩ :=
    scatter_write_update (curFn := fun u => revDegPrefix edges flows j u +
      revFwdInc edges flows j u) htail_lt hhead_lt hres rfl hstrict hcur_le hcur hsound
  have hbwd_eq : ∀ u, revBwdInc edges flows j u = if edges[j].tail = u then 1 else 0 := fun u => by
    simp only [revBwdInc, hj_e, ↓reduceDIte, hpos, true_and]
  have hpos_bnd := revScatter_pos_bnd harcs.len_eq htail_lt hstrict
  refine ⟨fun u hu => by simp only [revDegPrefix, hbwd_eq]; exact hupd_cur u hu,
    fun u hu p hp1 hp2 => by
      simp only [revDegPrefix, hbwd_eq] at hp2 ⊢; exact hupd_sound u hu p hp1 hp2,
    revScatterBwd_taken_complete harcs hj_e hbwd_eq hupd_pres hupd_at hcomp_prev hcomp_j_fwd,
    ?_, ?_⟩
  · intro a ha
    have h1 : a ≠ revTgtBase fr n m k + (revOffVal edges flows edges[j].tail +
        (revDegPrefix edges flows j edges[j].tail + revFwdInc edges flows j edges[j].tail)) := by
      unfold revCurBase revTgtBase at *; omega
    have h2 : a ≠ revCurBase fr n m k + edges[j].tail := by omega
    simp only [Function.update_of_ne h1, Function.update_of_ne h2]; exact hlo a ha
  · intro a ha
    have h1 : a ≠ revTgtBase fr n m k + (revOffVal edges flows edges[j].tail +
        (revDegPrefix edges flows j edges[j].tail + revFwdInc edges flows j edges[j].tail)) := by
      unfold revTgtBase reachArrBase at *; omega
    have h2 : a ≠ revCurBase fr n m k + edges[j].tail := by
      unfold revCurBase reachArrBase at *; omega
    simp only [Function.update_of_ne h1, Function.update_of_ne h2]; exact hhi a ha

/-- Memory postconditions for the not-taken branch (`¬(0 < f_j)`) of `revScatterBwdStep`. -/
private theorem revScatterBwd_nottaken_mem {fr n k m j : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hj_e : j < edges.length) (hnp : ¬(0 < flows.getD j 0))
    (hcur : ∀ u, u < reachNH n → d.mem (revCurBase fr n m k + u) =
      revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u))
    (hsound : ∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
      p < revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u) →
      d.mem (revTgtBase fr n m k + p) < reachNH n ∧
        HasResidualArc edges flows (d.mem (revTgtBase fr n m k + p)) u)
    (hcomp_prev : ∀ i, i < j → ∀ (hie : i < edges.length),
      (flows.getD i 0 < edges[i].upper →
        ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
          p < revOffVal edges flows edges[i].head +
            (revDegPrefix edges flows j edges[i].head + revFwdInc edges flows j edges[i].head) ∧
          d.mem (revTgtBase fr n m k + p) = edges[i].tail) ∧
      (0 < flows.getD i 0 →
        ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
          p < revOffVal edges flows edges[i].tail +
            (revDegPrefix edges flows j edges[i].tail + revFwdInc edges flows j edges[i].tail) ∧
          d.mem (revTgtBase fr n m k + p) = edges[i].head))
    (hcomp_j_fwd : ∀ hie : j < edges.length, flows.getD j 0 < edges[j].upper →
      ∃ p, revOffVal edges flows edges[j].head ≤ p ∧
        p < revOffVal edges flows edges[j].head +
          (revDegPrefix edges flows j edges[j].head + revFwdInc edges flows j edges[j].head) ∧
        d.mem (revTgtBase fr n m k + p) = edges[j].tail)
    (hlo : ∀ a, a < revCurBase fr n m k → d.mem a = mem₀ a)
    (hhi : ∀ a, reachArrBase fr n m k ≤ a → d.mem a = 0) :
    (∀ u, u < reachNH n → d.mem (revCurBase fr n m k + u) =
        revOffVal edges flows u + revDegPrefix edges flows (j + 1) u) ∧
      (∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
        p < revOffVal edges flows u + revDegPrefix edges flows (j + 1) u →
        d.mem (revTgtBase fr n m k + p) < reachNH n ∧
          HasResidualArc edges flows (d.mem (revTgtBase fr n m k + p)) u) ∧
      (∀ i, i < j + 1 → ∀ (hie : i < edges.length),
        (flows.getD i 0 < edges[i].upper →
          ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
            p < revOffVal edges flows edges[i].head +
              revDegPrefix edges flows (j + 1) edges[i].head ∧
            d.mem (revTgtBase fr n m k + p) = edges[i].tail) ∧
        (0 < flows.getD i 0 →
          ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
            p < revOffVal edges flows edges[i].tail +
              revDegPrefix edges flows (j + 1) edges[i].tail ∧
            d.mem (revTgtBase fr n m k + p) = edges[i].head)) ∧
      (∀ a, a < revCurBase fr n m k → d.mem a = mem₀ a) ∧
      (∀ a, reachArrBase fr n m k ≤ a → d.mem a = 0) := by
  have hbwd0 : ∀ u, revBwdInc edges flows j u = 0 := fun u => by
    simp only [revBwdInc, hj_e, ↓reduceDIte, hnp, false_and, ↓reduceIte]
  refine ⟨fun u hu => by simp only [revDegPrefix, hbwd0, Nat.add_zero]; exact hcur u hu,
    fun u hu p hp1 hp2 => by
      simp only [revDegPrefix, hbwd0, Nat.add_zero] at hp2 ⊢; exact hsound u hu p hp1 hp2,
    fun i hi hie => ?_, hlo, hhi⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · simp only [revDegPrefix, hbwd0, Nat.add_zero]; exact hcomp_prev i hlt hie
  · refine ⟨fun h => ?_, fun h => absurd h hnp⟩
    simp only [revDegPrefix, hbwd0, Nat.add_zero]; exact hcomp_j_fwd hie h

/-- Helper for Substep 3b (`revScatterBwdStep`). -/
private theorem revScatterBwdStep_exec {w g v ansAddr fr n k m j : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (harcs : HoldsNonRetArcs mem₀ fr n m k edges) (hflows : HoldsNonRetFlows mem₀ fr n m k flows)
    (hfit : Fits w (fr + reachScratchSize n m k))
    (hbase : ReachBaseRegs d g v ansAddr fr n k m)
    (hj : j < reachMH n m k)
    (hrC : d.regs ReachReg.rC = j) (hrP : d.regs ReachReg.rP = flowBase fr + j)
    (hrQ : d.regs ReachReg.rQ = tailBase fr n m k + j)
    (hrS : d.regs ReachReg.rS = headBase fr n m k + j)
    (hrE : d.regs ReachReg.rE = capBase fr n m k + j)
    (hrA : d.regs ReachReg.rA = revCurBase fr n m k)
    (hrB : d.regs ReachReg.rB = revTgtBase fr n m k)
    (hcur : ∀ u, u < reachNH n → d.mem (revCurBase fr n m k + u) =
      revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u))
    (hsound : ∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
      p < revOffVal edges flows u + (revDegPrefix edges flows j u + revFwdInc edges flows j u) →
      d.mem (revTgtBase fr n m k + p) < reachNH n ∧
        HasResidualArc edges flows (d.mem (revTgtBase fr n m k + p)) u)
    (hcomp_prev : ∀ i, i < j → ∀ (hie : i < edges.length),
      (flows.getD i 0 < edges[i].upper →
        ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
          p < revOffVal edges flows edges[i].head +
            (revDegPrefix edges flows j edges[i].head + revFwdInc edges flows j edges[i].head) ∧
          d.mem (revTgtBase fr n m k + p) = edges[i].tail) ∧
      (0 < flows.getD i 0 →
        ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
          p < revOffVal edges flows edges[i].tail +
            (revDegPrefix edges flows j edges[i].tail + revFwdInc edges flows j edges[i].tail) ∧
          d.mem (revTgtBase fr n m k + p) = edges[i].head))
    (hcomp_j_fwd : ∀ hie : j < edges.length, flows.getD j 0 < edges[j].upper →
      ∃ p, revOffVal edges flows edges[j].head ≤ p ∧
        p < revOffVal edges flows edges[j].head +
          (revDegPrefix edges flows j edges[j].head + revFwdInc edges flows j edges[j].head) ∧
        d.mem (revTgtBase fr n m k + p) = edges[j].tail)
    (hlo : ∀ a, a < revCurBase fr n m k → d.mem a = mem₀ a)
    (hhi : ∀ a, reachArrBase fr n m k ≤ a → d.mem a = 0) :
    ∃ z, ExecWithin w revScatterBwdStep d z 12 ∧
      ReachBaseRegs z g v ansAddr fr n k m ∧
      z.regs ReachReg.rC = j ∧ z.regs ReachReg.rP = flowBase fr + j ∧
      z.regs ReachReg.rQ = tailBase fr n m k + j ∧
      z.regs ReachReg.rS = headBase fr n m k + j ∧
      z.regs ReachReg.rE = capBase fr n m k + j ∧
      z.regs ReachReg.rA = revCurBase fr n m k ∧
      z.regs ReachReg.rB = revTgtBase fr n m k ∧
      (∀ u, u < reachNH n → z.mem (revCurBase fr n m k + u) =
        revOffVal edges flows u + revDegPrefix edges flows (j + 1) u) ∧
      (∀ u, u < reachNH n → ∀ p, revOffVal edges flows u ≤ p →
        p < revOffVal edges flows u + revDegPrefix edges flows (j + 1) u →
        z.mem (revTgtBase fr n m k + p) < reachNH n ∧
          HasResidualArc edges flows (z.mem (revTgtBase fr n m k + p)) u) ∧
      (∀ i, i < j + 1 → ∀ (hie : i < edges.length),
        (flows.getD i 0 < edges[i].upper →
          ∃ p, revOffVal edges flows edges[i].head ≤ p ∧
            p < revOffVal edges flows edges[i].head +
              revDegPrefix edges flows (j + 1) edges[i].head ∧
            z.mem (revTgtBase fr n m k + p) = edges[i].tail) ∧
        (0 < flows.getD i 0 →
          ∃ p, revOffVal edges flows edges[i].tail ≤ p ∧
            p < revOffVal edges flows edges[i].tail +
              revDegPrefix edges flows (j + 1) edges[i].tail ∧
            z.mem (revTgtBase fr n m k + p) = edges[i].head)) ∧
      (∀ a, a < revCurBase fr n m k → z.mem a = mem₀ a) ∧
      (∀ a, reachArrBase fr n m k ≤ a → z.mem a = 0) := by
  have hj_e : j < edges.length := by rw [harcs.len_eq]; exact hj
  have hmem_f : d.mem (flowBase fr + j) = mem₀ (flowBase fr + j) :=
    hlo _ (by unfold flowBase revCurBase; omega)
  have hmem_t : d.mem (tailBase fr n m k + j) = edges[j].tail := by
    rw [hlo _ (by unfold tailBase revCurBase; omega)]; exact harcs.tail_eq j hj_e
  have hmem_h : d.mem (headBase fr n m k + j) = edges[j].head := by
    rw [hlo _ (by unfold headBase revCurBase; omega)]; exact harcs.head_eq j hj_e
  have htail_lt : edges[j].tail < reachNH n := (harcs.ends_lt j hj_e).left
  have hmem_cur : d.mem (revCurBase fr n m k + edges[j].tail) =
      revOffVal edges flows edges[j].tail +
        (revDegPrefix edges flows j edges[j].tail + revFwdInc edges flows j edges[j].tail) :=
    hcur _ htail_lt
  have hfpos_iff : 0 < mem₀ (flowBase fr + j) ↔ 0 < flows.getD j 0 := by
    rw [← hflows.flow_eq j hj]; omega
  have hne_h_cur : headBase fr n m k + j ≠ revCurBase fr n m k + edges[j].tail := by
    unfold headBase revCurBase; omega
  have hf_cur_addr : Fits w (revCurBase fr n m k + edges[j].tail) :=
    hfit.of_le (by unfold revCurBase reachScratchSize reachMH reachNH at *; omega)
  have hpos_of_pos : 0 < flows.getD j 0 →
      revOffVal edges flows edges[j].tail +
        (revDegPrefix edges flows j edges[j].tail + revFwdInc edges flows j edges[j].tail) <
        2 * reachMH n m k := fun hpos => by
    have hstep : revDegPrefix edges flows j edges[j].tail +
        revFwdInc edges flows j edges[j].tail + 1 ≤
        revDegPrefix edges flows (j + 1) edges[j].tail := by
      simp only [revDegPrefix, revBwdInc, hj_e, ↓reduceDIte, hpos, and_self, ↓reduceIte]; omega
    exact revScatter_pos_bnd harcs.len_eq htail_lt
      (lt_of_lt_of_le (by omega) (hstep.trans (revDegPrefix_mono edges flows (by omega) _)))
  unfold revScatterBwdStep; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_one, hrP, hrQ, hrS, hrA, hrB, hmem_f, hmem_t, hmem_cur,
    Function.update_of_ne hne_h_cur, hmem_h]
  · exact revScatterStep_post hbase hrC hrP hrQ hrS hrE hrA hrB
      (fun r h1 h2 h3 => by
        simp only [Data.set_regs, Data.write_regs, Function.update_of_ne h1,
          Function.update_of_ne h2, Function.update_of_ne h3])
      (by
        simpa only [Data.set_mem, Data.write_mem] using
          revScatterBwd_taken_mem harcs hflows hj_e (hfpos_iff.mp hc)
            hcur hsound hcomp_prev hcomp_j_fwd hlo hhi)
  · exact revScatterStep_post hbase hrC hrP hrQ hrS hrE hrA hrB
      (fun r h1 h2 _ => by
        simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2])
      (by
        simpa only [Data.set_mem] using
          revScatterBwd_nottaken_mem hj_e (fun h => hc (hfpos_iff.mpr h))
            hcur hsound hcomp_prev hcomp_j_fwd hlo hhi)
  · have := hpos_of_pos (hfpos_iff.mp hc)
    exact hfit.of_le (by unfold revTgtBase reachScratchSize reachMH reachNH at *; omega)
  · have := hpos_of_pos (hfpos_iff.mp hc)
    exact hfit.of_le (by unfold reachScratchSize reachMH reachNH at *; omega)

/-- One full iteration of `revScatterBody`. -/
private theorem revScatterBody_step {w g v ansAddr fr n k m : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (harcs : HoldsNonRetArcs mem₀ fr n m k edges) (hflows : HoldsNonRetFlows mem₀ fr n m k flows)
    (hfit : Fits w (fr + reachScratchSize n m k))
    (hinv : RevScatterInv g v ansAddr fr n k m edges flows mem₀ d)
    (hcond : (Cond.lt ReachReg.rC ReachReg.rMH).Holds d) :
    ∃ z, ExecWithin w revScatterBody d z 29 ∧
      RevScatterInv g v ansAddr fr n k m edges flows mem₀ z ∧
      reachMH n m k - z.regs ReachReg.rC < reachMH n m k - d.regs ReachReg.rC := by
  set j := d.regs ReachReg.rC with hj_eq
  have hj : j < reachMH n m k := by simpa only [Cond.holds_lt, hinv.base.reg_mh] using hcond
  obtain ⟨x₁, h1, hb₁, hc₁, hp₁, hq₁, hs₁, he₁, ha₁, hrb₁, hcur₁, hsnd₁, hcp₁, hcj₁, hlo₁, hhi₁⟩ :=
    revScatterFwdStep_exec harcs hflows hfit hinv hj
  obtain ⟨x₂, h2, hb₂, hc₂, hp₂, hq₂, hs₂, he₂, ha₂, hrb₂, hcur₂, hsnd₂, hcp₂, hlo₂, hhi₂⟩ :=
    revScatterBwdStep_exec harcs hflows hfit hb₁ hj hc₁ hp₁ hq₁ hs₁ he₁ ha₁ hrb₁ hcur₁ hsnd₁
      hcp₁ hcj₁ hlo₁ hhi₁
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
      RevScatterInv g v ansAddr fr n k m edges flows mem₀ z ∧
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
             reg_b := by wram_simp; exact hrb₂
             cur_eq := by wram_simp; exact hcur₂
             sound := by wram_simp; exact hsnd₂
             complete := by wram_simp; exact hcp₂
             frame_lo := by wram_simp; exact hlo₂
             zero_hi := by wram_simp; exact hhi₂ },
      by wram_simp; omega⟩
  obtain ⟨z, hz, hinv_z, hdec⟩ := h3
  exact ⟨z, (h1.seq (h2.seq hz)).mono (by omega), hinv_z, hdec⟩

/-- Assemble `HoldsRevCSR` at the end of `revScatterCode` when `rC = M_H`. -/
private theorem revScatterInv_holdsRevCSR {g v ansAddr fr n k m : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {y : Data 20}
    (harcs : HoldsNonRetArcs mem₀ fr n m k edges)
    (hoff : ∀ u, u ≤ reachNH n → mem₀ (revOffBase fr n m k + u) = revOffVal edges flows u)
    (hinv_y : RevScatterInv g v ansAddr fr n k m edges flows mem₀ y)
    (hc_eq : y.regs ReachReg.rC = reachMH n m k) :
    HoldsRevCSR y.mem fr n m k edges flows := by
  have hy_off : ∀ u, u ≤ reachNH n → y.mem (revOffBase fr n m k + u) = revOffVal edges flows u := by
    intro u hu
    rw [hinv_y.frame_lo _ (by unfold revOffBase revCurBase; omega)]; exact hoff u hu
  refine
    { off_zero := by simpa only [Nat.add_zero, revOffVal_zero] using hy_off 0 (Nat.zero_le _)
      off_mono := fun u hu => by
        rw [hy_off u (by omega), hy_off (u + 1) (by omega)]
        exact revOffVal_mono edges flows (by omega)
      off_end_le := by
        rw [hy_off (reachNH n) le_rfl, ← harcs.len_eq]
        exact revOffVal_end_le (reachNH n) edges flows
      tgt_sound := fun u hu p hp1 hp2 => by
        rw [hy_off u (by omega)] at hp1
        rw [hy_off (u + 1) (by omega), revOffVal_succ, harcs.len_eq, ← hc_eq] at hp2
        exact hinv_y.sound u hu p hp1 hp2
      tgt_complete := fun u w hu hres => by
        obtain ⟨ef, hef, hstep⟩ := hres
        obtain ⟨i, hi_zip, hget⟩ := List.mem_iff_getElem.mp hef
        have hi_e : i < edges.length := by rw [List.length_zip] at hi_zip; omega
        have hi_f : i < flows.length := by rw [List.length_zip] at hi_zip; omega
        have hef_eq : ef = (edges[i], flows[i]) := by rw [← hget]; exact List.getElem_zip
        have hfd : flows.getD i 0 = flows[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_f, Option.getD_some]
        rw [hef_eq] at hstep
        obtain ⟨hc1, hc2⟩ := hinv_y.complete i (by rw [hc_eq, ← harcs.len_eq]; exact hi_e) hi_e
        rw [hy_off u (by omega), hy_off (u + 1) (by omega), revOffVal_succ, harcs.len_eq, ← hc_eq]
        rcases hstep with ⟨ht, hh, hlt⟩ | ⟨hh, ht, hpos⟩
        · dsimp only at ht hh hlt
          obtain ⟨p, hp1, hp2, hpe⟩ := hc1 (by rw [hfd]; exact hlt)
          rw [hh] at hp1 hp2; rw [ht] at hpe; exact ⟨p, hp1, hp2, hpe⟩
        · dsimp only at ht hh hpos
          obtain ⟨p, hp1, hp2, hpe⟩ := hc2 (by rw [hfd]; exact hpos)
          rw [ht] at hp1 hp2; rw [hh] at hpe; exact ⟨p, hp1, hp2, hpe⟩ }

/-- Specification of Pass 3 (`revScatterCode`). -/
private theorem revScatterCode_spec {w g v ansAddr fr n k m : ℕ} {edges : List Edge}
    {flows : List ℤ} {x : Data 20}
    (hbase : ReachBaseRegs x g v ansAddr fr n k m)
    (harcs : HoldsNonRetArcs x.mem fr n m k edges)
    (hflows : HoldsNonRetFlows x.mem fr n m k flows)
    (hoff : ∀ u, u ≤ reachNH n → x.mem (revOffBase fr n m k + u) = revOffVal edges flows u)
    (hcur : ∀ u, u < reachNH n → x.mem (revCurBase fr n m k + u) = revOffVal edges flows u)
    (hzero : ∀ a, revTgtBase fr n m k ≤ a → x.mem a = 0)
    (hfit : Fits w (fr + reachScratchSize n m k)) :
    ∃ y, ExecWithin w revScatterCode x y (31 * reachMH n m k + 12) ∧
      ReachBaseRegs y g v ansAddr fr n k m ∧
      HoldsRevCSR y.mem fr n m k edges flows ∧
      (∀ a, a < revCurBase fr n m k → y.mem a = x.mem a) ∧
      (∀ a, reachArrBase fr n m k ≤ a → y.mem a = 0) := by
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
  have hf8 : Fits w (fr + reachMH n m k + reachMH n m k + reachMH n m k + reachMH n m k +
      reachNH n + reachNH n + 1 + reachNH n) :=
    hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  unfold revScatterCode; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_fr, hbase.reg_mh, hbase.reg_nh, hbase.reg_one]
  refine WP.name fun d hd => ?_
  have hinv0 : RevScatterInv g v ansAddr fr n k m edges flows x.mem d := by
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
        reg_a := by wram_simp; unfold revCurBase; omega
        reg_b := by wram_simp; unfold revTgtBase; omega
        cur_eq := fun u hu => by wram_simp; exact hcur u hu
        sound := fun _ _ _ h1 h2 => by wram_simp at h2; simp only [revDegPrefix] at h2; omega
        complete := fun _ hi => by wram_simp at hi
        frame_lo := fun _ _ => by wram_simp
        zero_hi := fun a ha => by
          wram_simp; exact hzero a (by unfold revTgtBase reachArrBase at *; omega) }
  obtain ⟨y, hy, hinv_y, hdone⟩ := ExecWithin.loop_invariant
    (RevScatterInv g v ansAddr fr n k m edges flows x.mem)
    (fun z => reachMH n m k - z.regs ReachReg.rC)
    (fun z hz hc => revScatterBody_step harcs hflows hfit hz hc) hinv0
  have hc_eq : y.regs ReachReg.rC = reachMH n m k := by
    simp only [Cond.holds_lt, hinv_y.base.reg_mh, not_lt] at hdone
    have := hinv_y.j_le; omega
  exact WP.of_execWithin hy ⟨by rw [hd]; wram_simp; omega, hinv_y.base,
    revScatterInv_holdsRevCSR harcs hoff hinv_y hc_eq, hinv_y.frame_lo, hinv_y.zero_hi⟩

/-! ## Combined reverse-residual CSR builder -/

/-- Combined Passes 1–3: build the reverse-residual CSR from `HoldsNonRetArcs` and
`HoldsNonRetFlows`. -/
@[expose] def buildRevCSRCode : Code Basis.standard 20 :=
  .seq revDegCode (.seq revOffCode revScatterCode)

/-- `buildRevCSRCode` uses no `rand` instruction. -/
theorem isRandFree_buildRevCSRCode : buildRevCSRCode.IsRandFree := by
  unfold buildRevCSRCode revDegCode revDegBody revDegFwdStep revDegBwdStep revDegAdvance
    revOffCode revOffBody revScatterCode revScatterBody revScatterFwdStep revScatterBwdStep
  decide

/-- Postcondition of `buildRevCSRCode`: preserves base registers and memory below `revDegBase`,
builds `HoldsRevCSR`, and leaves memory at or above `reachArrBase` equal to `0`. -/
structure BuildRevCSRPost (g v ansAddr fr n k m : ℕ) (edges : List Edge) (flows : List ℤ)
    (x y : Data 20) : Prop where
  /-- Base registers hold the reachability layout parameters. -/
  base_regs : ReachBaseRegs y g v ansAddr fr n k m
  /-- Memory holds the sound and complete reverse-residual CSR representation. -/
  holds_csr : HoldsRevCSR y.mem fr n m k edges flows
  /-- Every memory cell strictly below `revDegBase` is unchanged. -/
  frame_below : ∀ a, a < revDegBase fr n m k → y.mem a = x.mem a
  /-- Every memory cell at or above `reachArrBase` is `0`. -/
  zero_above : ∀ a, reachArrBase fr n m k ≤ a → y.mem a = 0

/-- Specification of `buildRevCSRCode`: constructs `HoldsRevCSR` in `O(N_H + M_H)` instructions,
preserving memory below `revDegBase` and leaving memory at or above `reachArrBase` zero. -/
theorem buildRevCSRCode_spec {w g v ansAddr fr n k m : ℕ} {edges : List Edge} {flows : List ℤ}
    {x : Data 20} (hbase : ReachBaseRegs x g v ansAddr fr n k m)
    (harcs : HoldsNonRetArcs x.mem fr n m k edges)
    (hflows : HoldsNonRetFlows x.mem fr n m k flows)
    (hzero : ∀ a, revDegBase fr n m k ≤ a → x.mem a = 0)
    (hfit : Fits w (fr + reachScratchSize n m k)) :
    ∃ y, ExecWithin w buildRevCSRCode x y (56 * reachMH n m k + 10 * reachNH n + 32) ∧
      BuildRevCSRPost g v ansAddr fr n k m edges flows x y := by
  obtain ⟨x₁, h1, ⟨hb₁, hdeg₁, hlo₁, hhi₁⟩⟩ := revDegCode_spec hbase harcs hflows hzero hfit
  obtain ⟨x₂, h2, ⟨hb₂, hoff₂, hcur₂, hlo₂, hhi₂⟩⟩ :=
    revOffCode_spec hb₁ harcs.len_eq hdeg₁ hhi₁ hfit
  have hlo₁₂ : ∀ a, a < revDegBase fr n m k → x₂.mem a = x.mem a := fun a ha => by
    rw [hlo₂ a (by unfold revDegBase revOffBase at *; omega), hlo₁ a ha]
  have harcs₂ : HoldsNonRetArcs x₂.mem fr n m k edges :=
    ⟨harcs.len_eq,
      fun j hj => by
        rw [hlo₁₂ _ (by unfold tailBase revDegBase; rw [← harcs.len_eq]; omega)]
        exact harcs.tail_eq j hj,
      fun j hj => by
        rw [hlo₁₂ _ (by unfold headBase revDegBase; rw [← harcs.len_eq]; omega)]
        exact harcs.head_eq j hj,
      fun j hj => by
        rw [hlo₁₂ _ (by unfold capBase revDegBase; rw [← harcs.len_eq]; omega)]
        exact harcs.cap_eq j hj,
      harcs.ends_lt⟩
  have hflows₂ : HoldsNonRetFlows x₂.mem fr n m k flows :=
    ⟨hflows.len_ge, fun j hj => by
      rw [hlo₁₂ _ (by unfold flowBase revDegBase; omega)]
      exact hflows.flow_eq j hj⟩
  obtain ⟨y, h3, hb₃, hcsr, hlo₃, hhi₃⟩ :=
    revScatterCode_spec hb₂ harcs₂ hflows₂ hoff₂ hcur₂ hhi₂ hfit
  refine ⟨y, (h1.seq (h2.seq h3)).mono (by omega), ⟨hb₃, hcsr, ?_, hhi₃⟩⟩
  intro a ha
  rw [hlo₃ a (by unfold revDegBase revCurBase at *; omega), hlo₁₂ a ha]

end Papers.arxiv_2608_30945.RAM

end
