/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Essential.ReachCSR
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Linear-time BFS on the reverse-residual CSR graph

Given `HoldsRevCSR mem fr n m k edges flows` on `N_H = 2 * n + 2` vertices and zero-initialized
memory from `reachArrBase` upward, `bfsRevCSRCode` runs a FIFO breadth-first search starting from
the sink `2 * n + 1`.

Upon termination, for every `z < 2 * n + 2`, `mem (reachArrBase fr n m k + z) = 1` if and only if
`Relation.ReflTransGen (HasResidualArc edges flows) z (2 * n + 1)` (equivalently `z` is marked by
`reachOfFlow`), using `O(N_H + M_H)` instructions via an amortized degree-potential argument.
Memory below `reachArrBase` is preserved and memory at or above `outListBase` remains zero.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM MinCostFlow

/-! ## Pure BFS finset and reachability helpers -/

/-- Telescoping sum of differences `f (u + 1) - f u` over `u < N` for a monotone function `f`. -/
private theorem sum_range_sub_of_mono (f : ℕ → ℕ) (N : ℕ)
    (hmono : ∀ u, u < N → f u ≤ f (u + 1)) :
    (Finset.range N).sum (fun u => f (u + 1) - f u) = f N - f 0 := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun u hu => hmono u (by omega))]
    have hfk : f k ≤ f (k + 1) := hmono k (by omega)
    have hf0 : f 0 ≤ f k := by
      clear ih hfk
      induction k with
      | zero => exact le_rfl
      | succ j ihj => exact (ihj (fun u hu => hmono u (by omega))).trans (hmono j (by omega))
    omega

/-- If `q : ℕ → ℕ` is injective on `[0, qTail)` with values `< N`, and `w < N` does not appear
in `q[0 .. qTail - 1]`, then `qTail < N`. -/
private theorem qTail_lt_of_unmarked {N qTail w : ℕ} {q : ℕ → ℕ}
    (hw : w < N)
    (hq_lt : ∀ i, i < qTail → q i < N)
    (hq_inj : ∀ i j, i < qTail → j < qTail → q i = q j → i = j)
    (hnot : ∀ i, i < qTail → q i ≠ w) :
    qTail < N := by
  let S := (Finset.range qTail).image q
  have hcard_S : S.card = qTail := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hab =>
        hq_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab),
      Finset.card_range]
  have hw_not : w ∉ S := by
    intro hmem
    obtain ⟨i, hi, hiw⟩ := Finset.mem_image.mp hmem
    exact hnot i (Finset.mem_range.mp hi) hiw
  have hsub : insert w S ⊆ Finset.range N := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hS
    · exact Finset.mem_range.mpr hw
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_range.mpr (hq_lt i (Finset.mem_range.mp hi))
  have hle : (insert w S).card ≤ (Finset.range N).card := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hw_not, hcard_S, Finset.card_range] at hle
  omega

/-- Set of vertices already popped from the BFS queue (`queue[0 .. qHead - 1]`). -/
private def poppedSet (fr n m k : ℕ) (d : Data 20) : Finset ℕ :=
  (Finset.range (d.regs ReachReg.rC)).image fun i => d.mem (queueBase fr n m k + i)

/-- Remaining reverse-residual degree over unpopped vertices `< N_H`. -/
private def remRevDeg (mem₀ : ℕ → ℕ) (fr n m k : ℕ) (d : Data 20) : ℕ :=
  (Finset.range (reachNH n) \ poppedSet fr n m k d).sum fun u =>
    mem₀ (revOffBase fr n m k + (u + 1)) - mem₀ (revOffBase fr n m k + u)

private theorem remRevDeg_step {mem₀ : ℕ → ℕ} {fr n m k u : ℕ} {d z : Data 20}
    (hu : u < reachNH n)
    (hhead : z.regs ReachReg.rC = d.regs ReachReg.rC + 1)
    (hq_prev : ∀ i, i < d.regs ReachReg.rC →
      z.mem (queueBase fr n m k + i) = d.mem (queueBase fr n m k + i))
    (hq_u : z.mem (queueBase fr n m k + d.regs ReachReg.rC) = u)
    (hu_fresh : ∀ i, i < d.regs ReachReg.rC → d.mem (queueBase fr n m k + i) ≠ u) :
    remRevDeg mem₀ fr n m k d =
      (mem₀ (revOffBase fr n m k + (u + 1)) - mem₀ (revOffBase fr n m k + u)) +
        remRevDeg mem₀ fr n m k z := by
  have hpop_eq : poppedSet fr n m k z = insert u (poppedSet fr n m k d) := by
    unfold poppedSet
    rw [hhead, Finset.range_add_one, Finset.image_insert, hq_u]
    congr 1
    exact Finset.image_congr fun i hi => hq_prev i (Finset.mem_range.mp hi)
  have hu_not_d : u ∉ poppedSet fr n m k d := by
    intro hmem
    obtain ⟨i, hi, hiu⟩ := Finset.mem_image.mp hmem
    exact hu_fresh i (Finset.mem_range.mp hi) hiu
  have hsdiff : Finset.range (reachNH n) \ poppedSet fr n m k d =
      insert u (Finset.range (reachNH n) \ poppedSet fr n m k z) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, hpop_eq]
    constructor
    · rintro ⟨hx, hnot⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr ⟨hx, fun h => by
          rcases h with rfl | hd
          · exact hxu rfl
          · exact hnot hd⟩
    · rintro (rfl | ⟨hx, hnot⟩)
      · exact ⟨Finset.mem_range.mpr hu, hu_not_d⟩
      · exact ⟨hx, fun h => hnot (Or.inr h)⟩
  have hu_not_z : u ∉ Finset.range (reachNH n) \ poppedSet fr n m k z := by
    simp only [Finset.mem_sdiff, hpop_eq, Finset.mem_insert, true_or, not_true_eq_false, and_false,
      not_false_eq_true]
  unfold remRevDeg
  rw [hsdiff, Finset.sum_insert hu_not_z]

/-! ## BFS code -/

/-- Inner loop body of BFS: inspect reverse-residual neighbor `w = revTgt[p]`; if unvisited,
mark `reach[w] = 1` and push `w` onto `queue[qTail]`. -/
@[expose] def bfsInnerBody : Code Basis.standard 20 :=
  ram[
    ReachReg.rS ← ReachReg.rB + ReachReg.rE;
    ReachReg.rS ← *ReachReg.rS;
    ReachReg.rOut ← ReachReg.rP + ReachReg.rS;
    ReachReg.rOut ← *ReachReg.rOut;
    if ReachReg.rOut = ReachReg.rOne then [
      ReachReg.rOut ← ReachReg.rOut
    ] else [
      ReachReg.rOut ← ReachReg.rP + ReachReg.rS;
      *ReachReg.rOut ← ReachReg.rOne;
      ReachReg.rOut ← ReachReg.rQ + ReachReg.rD;
      *ReachReg.rOut ← ReachReg.rS;
      ReachReg.rD ← ReachReg.rD + ReachReg.rOne
    ];
    ReachReg.rE ← ReachReg.rE + ReachReg.rOne
  ]

/-- Outer loop body of BFS: pop `u = queue[qHead]` and relax all reverse-residual neighbors
`revTgt[revOff[u] .. revOff[u + 1] - 1]`. -/
@[expose] def bfsOuterBody : Code Basis.standard 20 :=
  ram[
    ReachReg.rS ← ReachReg.rQ + ReachReg.rC;
    ReachReg.rS ← *ReachReg.rS;
    ReachReg.rC ← ReachReg.rC + ReachReg.rOne;
    ReachReg.rS ← ReachReg.rA + ReachReg.rS;
    ReachReg.rE ← *ReachReg.rS;
    ReachReg.rS ← ReachReg.rS + ReachReg.rOne;
    ReachReg.rF ← *ReachReg.rS;
    ⟪.loop (.lt ReachReg.rE ReachReg.rF) bfsInnerBody⟫
  ]

/-- Full BFS code from `target = 2 * n + 1` on the reverse-residual CSR graph. -/
@[expose] def bfsRevCSRCode : Code Basis.standard 20 :=
  ram[
    ReachReg.rA ← ReachReg.rFr + ReachReg.rMH;
    ReachReg.rA ← ReachReg.rA + ReachReg.rMH;
    ReachReg.rA ← ReachReg.rA + ReachReg.rMH;
    ReachReg.rA ← ReachReg.rA + ReachReg.rMH;
    ReachReg.rA ← ReachReg.rA + ReachReg.rNH;
    ReachReg.rB ← ReachReg.rA + ReachReg.rNH;
    ReachReg.rB ← ReachReg.rB + ReachReg.rOne;
    ReachReg.rB ← ReachReg.rB + ReachReg.rNH;
    ReachReg.rP ← ReachReg.rB + ReachReg.rMH;
    ReachReg.rP ← ReachReg.rP + ReachReg.rMH;
    ReachReg.rQ ← ReachReg.rP + ReachReg.rNH;
    ReachReg.rS ← ReachReg.rN + ReachReg.rN;
    ReachReg.rS ← ReachReg.rS + ReachReg.rOne;
    ReachReg.rOut ← ReachReg.rP + ReachReg.rS;
    *ReachReg.rOut ← ReachReg.rOne;
    *ReachReg.rQ ← ReachReg.rS;
    ReachReg.rC ← #0;
    ReachReg.rD ← #1;
    ⟪.loop (.lt ReachReg.rC ReachReg.rD) bfsOuterBody⟫
  ]

/-- `bfsRevCSRCode` uses no `rand` instruction. -/
theorem isRandFree_bfsRevCSRCode : bfsRevCSRCode.IsRandFree := by
  unfold bfsRevCSRCode bfsOuterBody bfsInnerBody; decide

/-! ## BFS invariants and verification -/

/-- Outer loop invariant for `bfsRevCSRCode`. -/
private structure BFSInv (g v ansAddr fr n k m : ℕ) (edges : List Edge) (flows : List ℤ)
    (mem₀ : ℕ → ℕ) (d : Data 20) : Prop where
  base : ReachBaseRegs d g v ansAddr fr n k m
  reg_a : d.regs ReachReg.rA = revOffBase fr n m k
  reg_b : d.regs ReachReg.rB = revTgtBase fr n m k
  reg_p : d.regs ReachReg.rP = reachArrBase fr n m k
  reg_q : d.regs ReachReg.rQ = queueBase fr n m k
  head_le : d.regs ReachReg.rC ≤ d.regs ReachReg.rD
  tail_le : d.regs ReachReg.rD ≤ reachNH n
  reach_01 : ∀ u, u < reachNH n →
    d.mem (reachArrBase fr n m k + u) = 0 ∨ d.mem (reachArrBase fr n m k + u) = 1
  q_lt : ∀ i, i < d.regs ReachReg.rD → d.mem (queueBase fr n m k + i) < reachNH n
  q_inj : ∀ i j, i < d.regs ReachReg.rD → j < d.regs ReachReg.rD →
    d.mem (queueBase fr n m k + i) = d.mem (queueBase fr n m k + j) → i = j
  reach_iff_q : ∀ u, u < reachNH n →
    (d.mem (reachArrBase fr n m k + u) = 1 ↔
      ∃ i, i < d.regs ReachReg.rD ∧ d.mem (queueBase fr n m k + i) = u)
  sound : ∀ u, u < reachNH n → d.mem (reachArrBase fr n m k + u) = 1 →
    Relation.ReflTransGen (HasResidualArc edges flows) u (2 * n + 1)
  closed : ∀ i, i < d.regs ReachReg.rC → ∀ w,
    HasResidualArc edges flows w (d.mem (queueBase fr n m k + i)) →
    w < reachNH n ∧ d.mem (reachArrBase fr n m k + w) = 1
  target_marked : d.mem (reachArrBase fr n m k + (2 * n + 1)) = 1
  frame_lo : ∀ a, a < reachArrBase fr n m k → d.mem a = mem₀ a
  zero_hi : ∀ a, outListBase fr n m k ≤ a → d.mem a = 0

/-- Inner loop invariant while relaxing vertex `u` over `[p₀, pEnd)`. -/
private structure BFSInnerInv (g v ansAddr fr n k m : ℕ) (edges : List Edge) (flows : List ℤ)
    (mem₀ : ℕ → ℕ) (u qHead₀ p₀ pEnd : ℕ) (qInit : ℕ → ℕ) (d : Data 20) : Prop where
  base : ReachBaseRegs d g v ansAddr fr n k m
  reg_a : d.regs ReachReg.rA = revOffBase fr n m k
  reg_b : d.regs ReachReg.rB = revTgtBase fr n m k
  reg_p : d.regs ReachReg.rP = reachArrBase fr n m k
  reg_q : d.regs ReachReg.rQ = queueBase fr n m k
  reg_c : d.regs ReachReg.rC = qHead₀ + 1
  reg_f : d.regs ReachReg.rF = pEnd
  head_le : qHead₀ + 1 ≤ d.regs ReachReg.rD
  tail_le : d.regs ReachReg.rD ≤ reachNH n
  p_ge : p₀ ≤ d.regs ReachReg.rE
  p_le : d.regs ReachReg.rE ≤ pEnd
  reach_01 : ∀ x, x < reachNH n →
    d.mem (reachArrBase fr n m k + x) = 0 ∨ d.mem (reachArrBase fr n m k + x) = 1
  q_lt : ∀ i, i < d.regs ReachReg.rD → d.mem (queueBase fr n m k + i) < reachNH n
  q_inj : ∀ i j, i < d.regs ReachReg.rD → j < d.regs ReachReg.rD →
    d.mem (queueBase fr n m k + i) = d.mem (queueBase fr n m k + j) → i = j
  q_prefix : ∀ i, i ≤ qHead₀ → d.mem (queueBase fr n m k + i) = qInit i
  reach_iff_q : ∀ x, x < reachNH n →
    (d.mem (reachArrBase fr n m k + x) = 1 ↔
      ∃ i, i < d.regs ReachReg.rD ∧ d.mem (queueBase fr n m k + i) = x)
  sound : ∀ x, x < reachNH n → d.mem (reachArrBase fr n m k + x) = 1 →
    Relation.ReflTransGen (HasResidualArc edges flows) x (2 * n + 1)
  closed_prev : ∀ i, i < qHead₀ → ∀ w,
    HasResidualArc edges flows w (d.mem (queueBase fr n m k + i)) →
    w < reachNH n ∧ d.mem (reachArrBase fr n m k + w) = 1
  relaxed : ∀ p, p₀ ≤ p → p < d.regs ReachReg.rE →
    d.mem (reachArrBase fr n m k + mem₀ (revTgtBase fr n m k + p)) = 1
  target_marked : d.mem (reachArrBase fr n m k + (2 * n + 1)) = 1
  frame_lo : ∀ a, a < reachArrBase fr n m k → d.mem a = mem₀ a
  zero_hi : ∀ a, outListBase fr n m k ≤ a → d.mem a = 0

/-- Helper: transport `ReachBaseRegs` when every base register is unchanged. -/
private theorem bfs_base_frame {g v ansAddr fr n k m : ℕ} {d z : Data 20}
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

/-- Memory read lemmas for `reachArr` and `queue` after marking `nbr` and enqueuing at `qTail`. -/
private theorem bfsInner_enqueue_mem_reads {fr n k m qTail nbr : ℕ} {d z : Data 20}
    (hnbr_lt : nbr < reachNH n)
    (hmem : z.mem = Function.update (Function.update d.mem (reachArrBase fr n m k + nbr) 1)
      (queueBase fr n m k + qTail) nbr) :
    (∀ x, x < reachNH n →
      z.mem (reachArrBase fr n m k + x) =
        if x = nbr then 1 else d.mem (reachArrBase fr n m k + x)) ∧
    (∀ i, i < qTail + 1 →
      z.mem (queueBase fr n m k + i) =
        if i = qTail then nbr else d.mem (queueBase fr n m k + i)) := by
  refine ⟨fun x hx => ?_, fun i hi => ?_⟩
  · rw [hmem]
    have hne_q : reachArrBase fr n m k + x ≠ queueBase fr n m k + qTail := by
      unfold reachArrBase queueBase; omega
    rw [Function.update_of_ne hne_q]
    by_cases hxn : x = nbr
    · subst hxn; simp only [Function.update_self, ↓reduceIte]
    · have hne : reachArrBase fr n m k + x ≠ reachArrBase fr n m k + nbr := by omega
      simp only [Function.update_of_ne hne, ite_eq_right hxn]
  · rw [hmem]
    by_cases hiq : i = qTail
    · subst hiq; simp only [Function.update_self, ↓reduceIte]
    · have hne1 : queueBase fr n m k + i ≠ queueBase fr n m k + qTail := by omega
      have hne2 : queueBase fr n m k + i ≠ reachArrBase fr n m k + nbr := by
        unfold reachArrBase queueBase; omega
      simp only [Function.update_of_ne hne1, Function.update_of_ne hne2, ite_eq_right hiq]

/-- Preservation of `reach_iff_q` after marking `nbr` and enqueuing it at `qTail`. -/
private theorem bfsInner_enqueue_reach_iff_q {g v ansAddr fr n k m u qHead₀ p₀ pEnd qTail nbr : ℕ}
    {edges : List Edge} {flows : List ℤ} {mem₀ : ℕ → ℕ} {qInit : ℕ → ℕ} {d z : Data 20}
    (hinv : BFSInnerInv g v ansAddr fr n k m edges flows mem₀ u qHead₀ p₀ pEnd qInit d)
    (hqt_eq : d.regs ReachReg.rD = qTail) (hrD : z.regs ReachReg.rD = qTail + 1)
    (hmem_reach : ∀ x, x < reachNH n →
      z.mem (reachArrBase fr n m k + x) =
        if x = nbr then 1 else d.mem (reachArrBase fr n m k + x))
    (hmem_q : ∀ i, i < qTail + 1 →
      z.mem (queueBase fr n m k + i) =
        if i = qTail then nbr else d.mem (queueBase fr n m k + i)) :
    ∀ x, x < reachNH n →
      (z.mem (reachArrBase fr n m k + x) = 1 ↔
        ∃ i, i < z.regs ReachReg.rD ∧ z.mem (queueBase fr n m k + i) = x) := by
  intro x hx
  rw [hrD, hmem_reach x hx]
  constructor
  · intro h1
    by_cases hxn : x = nbr
    · subst hxn; exact ⟨qTail, by omega, by simp only [hmem_q qTail (by omega), ↓reduceIte]⟩
    · rw [ite_eq_right hxn] at h1
      obtain ⟨i, hi, hiq⟩ := (hinv.reach_iff_q x hx).mp h1
      exact ⟨i, by omega, by rw [hmem_q i (by omega), ite_eq_right (by omega), hiq]⟩
  · rintro ⟨i, hi, hiq⟩; rw [hmem_q i hi] at hiq
    by_cases hiqt : i = qTail
    · rw [ite_eq_left hiqt] at hiq; subst hiq; simp only [↓reduceIte]
    · rw [ite_eq_right hiqt] at hiq
      by_cases hxn : x = nbr
      · rw [ite_eq_left hxn]
      · rw [ite_eq_right hxn]; exact (hinv.reach_iff_q x hx).mpr ⟨i, by omega, hiq⟩

/-- Preservation of `relaxed` after marking `nbr` and enqueuing it at `qTail`. -/
private theorem bfsInner_enqueue_relaxed {g v ansAddr fr n k m u qHead₀ p₀ pEnd p nbr : ℕ}
    {edges : List Edge} {flows : List ℤ} {mem₀ : ℕ → ℕ} {qInit : ℕ → ℕ} {d z : Data 20}
    (hcsr : HoldsRevCSR mem₀ fr n m k edges flows)
    (hu : u < reachNH n) (hp₀_eq : p₀ = mem₀ (revOffBase fr n m k + u))
    (hpEnd_eq : pEnd = mem₀ (revOffBase fr n m k + (u + 1)))
    (hinv : BFSInnerInv g v ansAddr fr n k m edges flows mem₀ u qHead₀ p₀ pEnd qInit d)
    (hp_eq : d.regs ReachReg.rE = p) (hp_lt : p < pEnd)
    (hnbr_eq : nbr = mem₀ (revTgtBase fr n m k + p)) (hrE : z.regs ReachReg.rE = p + 1)
    (hmem_reach : ∀ x, x < reachNH n →
      z.mem (reachArrBase fr n m k + x) =
        if x = nbr then 1 else d.mem (reachArrBase fr n m k + x)) :
    ∀ q, p₀ ≤ q → q < z.regs ReachReg.rE →
      z.mem (reachArrBase fr n m k + mem₀ (revTgtBase fr n m k + q)) = 1 := by
  intro q hq1 hq2
  rw [hrE] at hq2
  have hq_nbr_lt : mem₀ (revTgtBase fr n m k + q) < reachNH n :=
    (hcsr.tgt_sound u hu q (by rw [← hp₀_eq]; exact hq1) (by rw [← hpEnd_eq]; omega)).left
  rw [hmem_reach _ hq_nbr_lt]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hlt | rfl
  · split_ifs <;> [rfl; exact hinv.relaxed q hq1 (by omega)]
  · rw [← hnbr_eq]; simp only [↓reduceIte]

/-- Re-establish `BFSInnerInv` on the unmarked-neighbor branch after writing `reachArr[nbr] := 1`
and `queue[qTail] := nbr` and advancing `rD` and `rE`. -/
private theorem bfsInner_enqueue_inv {g v ansAddr fr n k m u qHead₀ p₀ pEnd p qTail nbr : ℕ}
    {edges : List Edge} {flows : List ℤ} {mem₀ : ℕ → ℕ} {qInit : ℕ → ℕ} {d z : Data 20}
    (hcsr : HoldsRevCSR mem₀ fr n m k edges flows)
    (hu : u < reachNH n) (hp₀_eq : p₀ = mem₀ (revOffBase fr n m k + u))
    (hpEnd_eq : pEnd = mem₀ (revOffBase fr n m k + (u + 1)))
    (hu_reach : Relation.ReflTransGen (HasResidualArc edges flows) u (2 * n + 1))
    (hinv : BFSInnerInv g v ansAddr fr n k m edges flows mem₀ u qHead₀ p₀ pEnd qInit d)
    (hp_eq : d.regs ReachReg.rE = p) (hqt_eq : d.regs ReachReg.rD = qTail) (hp_lt : p < pEnd)
    (hnbr_eq : nbr = mem₀ (revTgtBase fr n m k + p))
    (hnbr_lt : nbr < reachNH n) (hnbr_res : HasResidualArc edges flows nbr u)
    (hunmarked : d.mem (reachArrBase fr n m k + nbr) ≠ 1)
    (hqt_lt : qTail < reachNH n)
    (hbase_z : ReachBaseRegs z g v ansAddr fr n k m)
    (hregs : z.regs ReachReg.rA = revOffBase fr n m k ∧
      z.regs ReachReg.rB = revTgtBase fr n m k ∧
      z.regs ReachReg.rP = reachArrBase fr n m k ∧
      z.regs ReachReg.rQ = queueBase fr n m k ∧
      z.regs ReachReg.rC = qHead₀ + 1 ∧ z.regs ReachReg.rF = pEnd ∧
      z.regs ReachReg.rD = qTail + 1 ∧ z.regs ReachReg.rE = p + 1)
    (hmem : z.mem = Function.update (Function.update d.mem (reachArrBase fr n m k + nbr) 1)
      (queueBase fr n m k + qTail) nbr) :
    BFSInnerInv g v ansAddr fr n k m edges flows mem₀ u qHead₀ p₀ pEnd qInit z := by
  obtain ⟨hrA, hrB, hrP, hrQ, hrC, hrF, hrD, hrE⟩ := hregs
  have hnot_in_q : ∀ i, i < qTail → d.mem (queueBase fr n m k + i) ≠ nbr := fun i hi heq =>
    hunmarked ((hinv.reach_iff_q nbr hnbr_lt).mpr ⟨i, by rw [hqt_eq]; exact hi, heq⟩)
  obtain ⟨hmem_reach, hmem_q⟩ := bfsInner_enqueue_mem_reads hnbr_lt hmem
  refine
    { base := hbase_z, reg_a := hrA, reg_b := hrB, reg_p := hrP, reg_q := hrQ, reg_c := hrC,
      reg_f := hrF, head_le := by have := hinv.head_le; omega, tail_le := by omega,
      p_ge := by have := hinv.p_ge; omega, p_le := by omega,
      reach_01 := fun x hx => by
        rw [hmem_reach x hx]; split_ifs <;> [exact Or.inr rfl; exact hinv.reach_01 x hx]
      q_lt := fun i hi => by
        rw [hrD] at hi; rw [hmem_q i hi]; split_ifs
        · exact hnbr_lt
        · exact hinv.q_lt i (by omega)
      q_inj := fun i j hi hj heq => by
        rw [hrD] at hi hj; rw [hmem_q i hi, hmem_q j hj] at heq
        split_ifs at heq with hiq hjq hjq
        · exact hiq.trans hjq.symm
        · exact absurd heq.symm (hnot_in_q j (by omega))
        · exact absurd heq (hnot_in_q i (by omega))
        · exact hinv.q_inj i j (by omega) (by omega) heq
      q_prefix := fun i hi => by
        have hilt : i < qTail := by have := hinv.head_le; omega
        rw [hmem_q i (by omega), ite_eq_right (by omega)]; exact hinv.q_prefix i hi
      reach_iff_q := bfsInner_enqueue_reach_iff_q hinv hqt_eq hrD hmem_reach hmem_q
      sound := fun x hx h1 => by
        rw [hmem_reach x hx] at h1
        by_cases hxn : x = nbr
        · subst hxn; exact Relation.ReflTransGen.head hnbr_res hu_reach
        · rw [ite_eq_right hxn] at h1; exact hinv.sound x hx h1
      closed_prev := fun i hi x hres => by
        have hilt : i < qTail := by have := hinv.head_le; omega
        rw [hmem_q i (by omega), ite_eq_right (by omega)] at hres
        obtain ⟨hx_lt, hx1⟩ := hinv.closed_prev i hi x hres
        exact ⟨hx_lt, by rw [hmem_reach x hx_lt]; split_ifs <;> [rfl; exact hx1]⟩
      relaxed :=
        bfsInner_enqueue_relaxed hcsr hu hp₀_eq hpEnd_eq hinv hp_eq hp_lt hnbr_eq hrE hmem_reach
      target_marked := by
        rw [hmem_reach _ (by unfold reachNH; omega)]; split_ifs <;> [rfl; exact hinv.target_marked]
      frame_lo := fun a ha => by
        have h1 : a ≠ queueBase fr n m k + qTail := by unfold reachArrBase queueBase at *; omega
        have h2 : a ≠ reachArrBase fr n m k + nbr := by omega
        rw [hmem, Function.update_of_ne h1, Function.update_of_ne h2]; exact hinv.frame_lo a ha
      zero_hi := fun a ha => by
        have h1 : a ≠ queueBase fr n m k + qTail := by unfold queueBase outListBase at *; omega
        have h2 : a ≠ reachArrBase fr n m k + nbr := by unfold reachArrBase outListBase at *; omega
        rw [hmem, Function.update_of_ne h1, Function.update_of_ne h2]; exact hinv.zero_hi a ha }

/-- Upper bound `pEnd ≤ 2 * M_H` for any reverse-CSR offset endpoint `u + 1 ≤ N_H`. -/
private theorem revOff_le_two_mul_mh {mem₀ : ℕ → ℕ} {fr n m k u : ℕ} {edges : List Edge}
    {flows : List ℤ} (hcsr : HoldsRevCSR mem₀ fr n m k edges flows) (hu : u ≤ reachNH n) :
    mem₀ (revOffBase fr n m k + u) ≤ 2 * reachMH n m k := by
  have hmono : ∀ a b, a ≤ b → b ≤ reachNH n →
      mem₀ (revOffBase fr n m k + a) ≤ mem₀ (revOffBase fr n m k + b) := by
    intro a b hab hb
    induction b with
    | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; exact le_rfl
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans (hcsr.off_mono b (by omega))
  exact (hmono u (reachNH n) hu le_rfl).trans hcsr.off_end_le

/-- Re-establish `BFSInnerInv` on the already-marked neighbor branch after advancing `rE`. -/
private theorem bfsInner_skip_inv {g v ansAddr fr n k m u qHead₀ p₀ pEnd p : ℕ}
    {edges : List Edge} {flows : List ℤ} {mem₀ : ℕ → ℕ} {qInit : ℕ → ℕ} {d z : Data 20}
    (hinv : BFSInnerInv g v ansAddr fr n k m edges flows mem₀ u qHead₀ p₀ pEnd qInit d)
    (hp_eq : d.regs ReachReg.rE = p) (hp_lt : p < pEnd)
    (hmarked : d.mem (reachArrBase fr n m k + mem₀ (revTgtBase fr n m k + p)) = 1)
    (hbase_z : ReachBaseRegs z g v ansAddr fr n k m)
    (hregs : z.regs ReachReg.rA = revOffBase fr n m k ∧
      z.regs ReachReg.rB = revTgtBase fr n m k ∧
      z.regs ReachReg.rP = reachArrBase fr n m k ∧
      z.regs ReachReg.rQ = queueBase fr n m k ∧
      z.regs ReachReg.rC = qHead₀ + 1 ∧ z.regs ReachReg.rF = pEnd ∧
      z.regs ReachReg.rD = d.regs ReachReg.rD ∧ z.regs ReachReg.rE = p + 1)
    (hmem : z.mem = d.mem) :
    BFSInnerInv g v ansAddr fr n k m edges flows mem₀ u qHead₀ p₀ pEnd qInit z := by
  obtain ⟨hrA, hrB, hrP, hrQ, hrC, hrF, hrD, hrE⟩ := hregs
  exact
    { base := hbase_z, reg_a := hrA, reg_b := hrB, reg_p := hrP, reg_q := hrQ, reg_c := hrC,
      reg_f := hrF, head_le := hrD ▸ hinv.head_le, tail_le := hrD ▸ hinv.tail_le,
      p_ge := by have := hinv.p_ge; omega, p_le := by omega,
      reach_01 := hmem ▸ hinv.reach_01, q_lt := hmem ▸ hrD ▸ hinv.q_lt,
      q_inj := hmem ▸ hrD ▸ hinv.q_inj, q_prefix := hmem ▸ hinv.q_prefix,
      reach_iff_q := hmem ▸ hrD ▸ hinv.reach_iff_q, sound := hmem ▸ hinv.sound,
      closed_prev := hmem ▸ hinv.closed_prev,
      relaxed := fun q hq1 hq2 => by
        rw [hrE] at hq2; rw [hmem]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hlt | rfl
        · exact hinv.relaxed q hq1 (hp_eq ▸ hlt)
        · exact hmarked
      target_marked := hmem ▸ hinv.target_marked, frame_lo := hmem ▸ hinv.frame_lo,
      zero_hi := hmem ▸ hinv.zero_hi }

/-- One step of `bfsInnerBody`. -/
private theorem bfsInnerBody_step {w g v ansAddr fr n k m u qHead₀ p₀ pEnd : ℕ}
    {edges : List Edge} {flows : List ℤ} {mem₀ : ℕ → ℕ} {qInit : ℕ → ℕ} {d : Data 20}
    (hcsr : HoldsRevCSR mem₀ fr n m k edges flows)
    (hu : u < reachNH n)
    (hp₀_eq : p₀ = mem₀ (revOffBase fr n m k + u))
    (hpEnd_eq : pEnd = mem₀ (revOffBase fr n m k + (u + 1)))
    (hu_reach : Relation.ReflTransGen (HasResidualArc edges flows) u (2 * n + 1))
    (hfit : Fits w (fr + reachScratchSize n m k))
    (hinv : BFSInnerInv g v ansAddr fr n k m edges flows mem₀ u qHead₀ p₀ pEnd qInit d)
    (hcond : (Cond.lt ReachReg.rE ReachReg.rF).Holds d) :
    ∃ z, ExecWithin w bfsInnerBody d z 13 ∧
      BFSInnerInv g v ansAddr fr n k m edges flows mem₀ u qHead₀ p₀ pEnd qInit z ∧
      pEnd - z.regs ReachReg.rE < pEnd - d.regs ReachReg.rE := by
  set p := d.regs ReachReg.rE with hp_eq
  set qTail := d.regs ReachReg.rD with hqt_eq
  have hp_lt : p < pEnd := by simpa only [Cond.holds_lt, hinv.reg_f] using hcond
  have hp_end_le : pEnd ≤ 2 * reachMH n m k := hpEnd_eq ▸ revOff_le_two_mul_mh hcsr (by omega)
  have hbase := hinv.base
  set nbr := mem₀ (revTgtBase fr n m k + p)
  have hmem_nbr : d.mem (revTgtBase fr n m k + p) = nbr :=
    hinv.frame_lo _ (by unfold revTgtBase reachArrBase; omega)
  obtain ⟨hnbr_lt, hnbr_res⟩ :=
    hcsr.tgt_sound u hu p (by rw [← hp₀_eq]; exact hinv.p_ge) (by rw [← hpEnd_eq]; exact hp_lt)
  have hqt_of_unmarked : d.mem (reachArrBase fr n m k + nbr) ≠ 1 → qTail < reachNH n := fun hne =>
    qTail_lt_of_unmarked hnbr_lt hinv.q_lt hinv.q_inj
      (fun i hi heq => hne ((hinv.reach_iff_q nbr hnbr_lt).mpr ⟨i, hi, heq⟩))
  have hf_bp : Fits w (revTgtBase fr n m k + p) :=
    hfit.of_le (by unfold revTgtBase reachScratchSize reachMH reachNH at *; omega)
  have hf_pn : Fits w (reachArrBase fr n m k + nbr) :=
    hfit.of_le (by unfold reachArrBase reachScratchSize reachMH reachNH at *; omega)
  have hf_p1 : Fits w (p + 1) := hfit.of_le (by unfold reachScratchSize reachMH reachNH at *; omega)
  unfold bfsInnerBody; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_one, hinv.reg_b, hinv.reg_p, hinv.reg_q, hp_eq.symm, hqt_eq.symm, hmem_nbr]
  · refine ⟨bfsInner_skip_inv hinv hp_eq.symm hp_lt hc
        (bfs_base_frame hbase
          (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp))
        ⟨by wram_simp; exact hinv.reg_a, by wram_simp; exact hinv.reg_b,
          by wram_simp; exact hinv.reg_p, by wram_simp; exact hinv.reg_q,
          by wram_simp; exact hinv.reg_c, by wram_simp; exact hinv.reg_f,
          by wram_simp, by wram_simp⟩ (by simp only [Data.set_mem]),
      by wram_simp; omega⟩
  · refine ⟨bfsInner_enqueue_inv hcsr hu hp₀_eq hpEnd_eq hu_reach hinv hp_eq.symm hqt_eq.symm
        hp_lt rfl hnbr_lt hnbr_res hc (hqt_of_unmarked hc)
        (bfs_base_frame hbase
          (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp))
        ⟨by wram_simp; exact hinv.reg_a, by wram_simp; exact hinv.reg_b,
          by wram_simp; exact hinv.reg_p, by wram_simp; exact hinv.reg_q,
          by wram_simp; exact hinv.reg_c, by wram_simp; exact hinv.reg_f,
          by wram_simp, by wram_simp⟩
        (by simp only [Data.set_mem, Data.write_mem]; rfl),
      by wram_simp; omega⟩
  · have := hqt_of_unmarked hc
    exact hfit.of_le (by unfold queueBase reachScratchSize reachMH reachNH at *; omega)
  · have := hqt_of_unmarked hc
    exact hfit.of_le (by unfold reachScratchSize reachMH reachNH at *; omega)

/-- Recover `BFSInv` from `BFSInnerInv` once the inner neighbor scan finishes (`rE = pEnd`). -/
private theorem bfsOuter_exit_inv {g v ansAddr fr n k m u qHead p₀ pEnd : ℕ}
    {edges : List Edge} {flows : List ℤ} {mem₀ : ℕ → ℕ} {qInit : ℕ → ℕ} {z : Data 20}
    (hcsr : HoldsRevCSR mem₀ fr n m k edges flows)
    (hu_lt : u < reachNH n) (hq_u : qInit qHead = u)
    (hp₀_eq : p₀ = mem₀ (revOffBase fr n m k + u))
    (hpEnd_eq : pEnd = mem₀ (revOffBase fr n m k + (u + 1)))
    (hinv_z : BFSInnerInv g v ansAddr fr n k m edges flows mem₀ u qHead p₀ pEnd qInit z)
    (he_eq : z.regs ReachReg.rE = pEnd) :
    BFSInv g v ansAddr fr n k m edges flows mem₀ z :=
  { base := hinv_z.base, reg_a := hinv_z.reg_a, reg_b := hinv_z.reg_b,
    reg_p := hinv_z.reg_p, reg_q := hinv_z.reg_q,
    head_le := by rw [hinv_z.reg_c]; exact hinv_z.head_le,
    tail_le := hinv_z.tail_le, reach_01 := hinv_z.reach_01,
    q_lt := hinv_z.q_lt, q_inj := hinv_z.q_inj,
    reach_iff_q := hinv_z.reach_iff_q, sound := hinv_z.sound,
    closed := fun i hi x hres => by
      rw [hinv_z.reg_c] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
      · exact hinv_z.closed_prev i hilt x hres
      · rw [hinv_z.q_prefix i le_rfl, hq_u] at hres
        obtain ⟨p, hp1, hp2, hpe⟩ := hcsr.tgt_complete u x hu_lt hres
        have hx_lt : x < reachNH n := by
          rw [← hpe]; exact (hcsr.tgt_sound u hu_lt p hp1 hp2).left
        have hx1 : z.mem (reachArrBase fr n m k + x) = 1 := by
          rw [← hpe]
          exact hinv_z.relaxed p (by rw [hp₀_eq]; exact hp1) (by rw [he_eq, hpEnd_eq]; exact hp2)
        exact ⟨hx_lt, hx1⟩
    target_marked := hinv_z.target_marked, frame_lo := hinv_z.frame_lo, zero_hi := hinv_z.zero_hi }

/-- Initial `BFSInnerInv` after dequeuing `u` and loading `[p₀, pEnd)` in `bfsOuterBody`. -/
private theorem bfsInnerInv_init {g v ansAddr fr n k m u qHead p₀ pEnd : ℕ}
    {edges : List Edge} {flows : List ℤ} {mem₀ : ℕ → ℕ} {d d₁ : Data 20}
    (hinv : BFSInv g v ansAddr fr n k m edges flows mem₀ d)
    (hqh_eq : d.regs ReachReg.rC = qHead) (hlt : qHead < d.regs ReachReg.rD) (hp_le : p₀ ≤ pEnd)
    (hd₁ : d₁ = (((((((d.set ReachReg.rS (queueBase fr n m k + qHead)).set
      ReachReg.rS u).set ReachReg.rC (qHead + 1)).set
      ReachReg.rS (revOffBase fr n m k + u)).set ReachReg.rE p₀).set
      ReachReg.rS (revOffBase fr n m k + u + 1)).set ReachReg.rF pEnd)) :
    BFSInnerInv g v ansAddr fr n k m edges flows mem₀ u qHead p₀ pEnd
      (fun i => d.mem (queueBase fr n m k + i)) d₁ := by
  rw [hd₁]
  exact
    { base := bfs_base_frame hinv.base
        (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp)
      reg_a := by wram_simp; exact hinv.reg_a, reg_b := by wram_simp; exact hinv.reg_b,
      reg_p := by wram_simp; exact hinv.reg_p, reg_q := by wram_simp; exact hinv.reg_q,
      reg_c := by wram_simp, reg_f := by wram_simp, head_le := by wram_simp; omega,
      tail_le := by wram_simp; exact hinv.tail_le, p_ge := by wram_simp; exact le_rfl,
      p_le := by wram_simp; exact hp_le, reach_01 := by wram_simp; exact hinv.reach_01,
      q_lt := by wram_simp; exact hinv.q_lt, q_inj := by wram_simp; exact hinv.q_inj,
      q_prefix := fun _ _ => by wram_simp,
      reach_iff_q := by wram_simp; exact hinv.reach_iff_q,
      sound := by wram_simp; exact hinv.sound,
      closed_prev := by wram_simp; exact hqh_eq ▸ hinv.closed,
      relaxed := fun _ h1 h2 => by wram_simp at h2; omega,
      target_marked := by wram_simp; exact hinv.target_marked,
      frame_lo := by wram_simp; exact hinv.frame_lo,
      zero_hi := by wram_simp; exact hinv.zero_hi }

/-- One outer iteration of `bfsOuterBody` with amortized degree potential. -/
private theorem bfsOuterBody_step {w g v ansAddr fr n k m : ℕ} {edges : List Edge}
    {flows : List ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hcsr : HoldsRevCSR mem₀ fr n m k edges flows)
    (hfit : Fits w (fr + reachScratchSize n m k))
    (hinv : BFSInv g v ansAddr fr n k m edges flows mem₀ d)
    (hcond : (Cond.lt ReachReg.rC ReachReg.rD).Holds d) :
    ∃ z t, ExecWithin w bfsOuterBody d z t ∧
      BFSInv g v ansAddr fr n k m edges flows mem₀ z ∧
      t + 2 + (11 * (reachNH n - z.regs ReachReg.rC) + 15 * remRevDeg mem₀ fr n m k z) ≤
        11 * (reachNH n - d.regs ReachReg.rC) + 15 * remRevDeg mem₀ fr n m k d := by
  set qHead := d.regs ReachReg.rC with hqh_eq
  set qTail := d.regs ReachReg.rD with hqt_eq
  have hlt : qHead < qTail := by simpa only [Cond.holds_lt] using hcond
  have hqh_nh : qHead < reachNH n := lt_of_lt_of_le hlt hinv.tail_le
  set u := d.mem (queueBase fr n m k + qHead) with hu_eq
  have hu_lt : u < reachNH n := hinv.q_lt qHead hlt
  have hu_reach : Relation.ReflTransGen (HasResidualArc edges flows) u (2 * n + 1) :=
    hinv.sound u hu_lt ((hinv.reach_iff_q u hu_lt).mpr ⟨qHead, hlt, rfl⟩)
  set p₀ := mem₀ (revOffBase fr n m k + u); set pEnd := mem₀ (revOffBase fr n m k + (u + 1))
  have hp_le : p₀ ≤ pEnd := hcsr.off_mono u hu_lt
  have hbase := hinv.base
  have hmem_p₀ : d.mem (revOffBase fr n m k + u) = p₀ :=
    hinv.frame_lo _ (by unfold revOffBase reachArrBase; omega)
  have hmem_pEnd : d.mem (revOffBase fr n m k + u + 1) = pEnd := by
    rw [show revOffBase fr n m k + u + 1 = revOffBase fr n m k + (u + 1) by omega]
    exact hinv.frame_lo _ (by unfold revOffBase reachArrBase; omega)
  have hf_q : Fits w (queueBase fr n m k + qHead) :=
    hfit.of_le (by unfold queueBase reachScratchSize reachMH reachNH at *; omega)
  have hf_h1 : Fits w (qHead + 1) :=
    hfit.of_le (by unfold reachScratchSize reachMH reachNH at *; omega)
  have hf_off : Fits w (revOffBase fr n m k + u) :=
    hfit.of_le (by unfold revOffBase reachScratchSize reachMH reachNH at *; omega)
  have hf_off1 : Fits w (revOffBase fr n m k + u + 1) :=
    hfit.of_le (by unfold revOffBase reachScratchSize reachMH reachNH at *; omega)
  have hstep : ∃ z, ExecWithin w bfsOuterBody d z (15 * (pEnd - p₀) + 9) ∧
      BFSInv g v ansAddr fr n k m edges flows mem₀ z ∧ z.regs ReachReg.rC = qHead + 1 ∧
      (∀ i, i ≤ qHead → z.mem (queueBase fr n m k + i) = d.mem (queueBase fr n m k + i)) := by
    unfold bfsOuterBody; refine WP.exists_execWithin ?_
    wram_exec [hbase.reg_one, hinv.reg_a, hinv.reg_q, hqh_eq.symm, hu_eq.symm, hmem_p₀, hmem_pEnd]
    refine WP.name fun d₁ hd₁ => ?_
    let qInit : ℕ → ℕ := fun i => d.mem (queueBase fr n m k + i)
    have hin0 := bfsInnerInv_init hinv hqh_eq.symm hlt hp_le hd₁
    obtain ⟨z, hz, hinv_z, hdone⟩ := ExecWithin.loop_invariant
      (BFSInnerInv g v ansAddr fr n k m edges flows mem₀ u qHead p₀ pEnd qInit)
      (fun s => pEnd - s.regs ReachReg.rE)
      (fun s hs hc => bfsInnerBody_step hcsr hu_lt rfl rfl hu_reach hfit hs hc) hin0
    have he_eq : z.regs ReachReg.rE = pEnd := by
      simp only [Cond.holds_lt, hinv_z.reg_f, not_lt] at hdone; have := hinv_z.p_le; omega
    exact WP.of_execWithin hz ⟨by rw [hd₁]; wram_simp; omega,
      bfsOuter_exit_inv (qInit := qInit) hcsr hu_lt rfl rfl rfl hinv_z he_eq,
      hinv_z.reg_c, hinv_z.q_prefix⟩
  obtain ⟨z, hz, hinv_z, hzc, hzq⟩ := hstep
  have hrem := remRevDeg_step (mem₀ := mem₀) (fr := fr) (n := n) (m := m) (k := k)
    hu_lt (by rw [hzc]) (fun i hi => hzq i (by omega)) (hzq qHead le_rfl)
    (fun i hi heq => by have := hinv.q_inj i qHead (by omega) hlt heq; omega)
  exact ⟨z, 15 * (pEnd - p₀) + 9, hz, hinv_z, by rw [hzc, hrem]; omega⟩

/-- Initial `BFSInv` after marking `2 * n + 1` and pushing it to `queue[0]`. -/
private theorem bfsRevCSR_init_inv {g v ansAddr fr n k m : ℕ} {edges : List Edge} {flows : List ℤ}
    {mem₀ : ℕ → ℕ} {d : Data 20}
    (hbase_d : ReachBaseRegs d g v ansAddr fr n k m)
    (hzero : ∀ a, reachArrBase fr n m k ≤ a → mem₀ a = 0)
    (hregs : d.regs ReachReg.rA = revOffBase fr n m k ∧
      d.regs ReachReg.rB = revTgtBase fr n m k ∧
      d.regs ReachReg.rP = reachArrBase fr n m k ∧
      d.regs ReachReg.rQ = queueBase fr n m k ∧
      d.regs ReachReg.rC = 0 ∧ d.regs ReachReg.rD = 1)
    (hmem : d.mem = Function.update (Function.update mem₀ (reachArrBase fr n m k + (2 * n + 1)) 1)
      (queueBase fr n m k) (2 * n + 1)) :
    BFSInv g v ansAddr fr n k m edges flows mem₀ d := by
  obtain ⟨hrA, hrB, hrP, hrQ, hrc, hrd⟩ := hregs
  have hmem_r : ∀ u, u < reachNH n →
      d.mem (reachArrBase fr n m k + u) = if u = 2 * n + 1 then 1 else 0 := by
    intro u hu; rw [hmem]
    have hne_q : reachArrBase fr n m k + u ≠ queueBase fr n m k := by
      unfold reachArrBase queueBase; omega
    rw [Function.update_of_ne hne_q]
    by_cases hu_t : u = 2 * n + 1
    · subst hu_t; simp only [Function.update_self, ↓reduceIte]
    · have hne : reachArrBase fr n m k + u ≠ reachArrBase fr n m k + (2 * n + 1) := by omega
      simp only [Function.update_of_ne hne, hu_t, ↓reduceIte]
      exact hzero _ (Nat.le_add_right _ _)
  have hmem_q0 : d.mem (queueBase fr n m k + 0) = 2 * n + 1 := by
    simp only [hmem, Nat.add_zero, Function.update_self]
  exact
    { base := hbase_d, reg_a := hrA, reg_b := hrB, reg_p := hrP, reg_q := hrQ,
      head_le := by omega, tail_le := by rw [hrd]; unfold reachNH; omega,
      reach_01 := fun u hu => by
        rw [hmem_r u hu]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      q_lt := fun i hi => by
        rw [hrd] at hi; obtain rfl : i = 0 := by omega
        rw [hmem_q0]; unfold reachNH; omega
      q_inj := fun i j hi hj _ => by rw [hrd] at hi hj; omega
      reach_iff_q := fun u hu => by
        rw [hmem_r u hu, hrd]
        constructor
        · intro h1; have hut : u = 2 * n + 1 := by split_ifs at h1; assumption
          subst hut; exact ⟨0, by decide, hmem_q0⟩
        · rintro ⟨i, hi, hiq⟩; obtain rfl : i = 0 := by omega
          rw [hmem_q0] at hiq; subst hiq; simp only [↓reduceIte]
      sound := fun u hu h1 => by
        rw [hmem_r u hu] at h1; have hut : u = 2 * n + 1 := by split_ifs at h1; assumption
        subst hut; exact Relation.ReflTransGen.refl
      closed := fun _ hi => by rw [hrc] at hi; omega
      target_marked := by rw [hmem_r (2 * n + 1) (by unfold reachNH; omega)]; simp only [↓reduceIte]
      frame_lo := fun a ha => by
        have h1 : a ≠ queueBase fr n m k := by unfold reachArrBase queueBase at *; omega
        have h2 : a ≠ reachArrBase fr n m k + (2 * n + 1) := by omega
        rw [hmem, Function.update_of_ne h1, Function.update_of_ne h2]
      zero_hi := fun a ha => by
        have h1 : a ≠ queueBase fr n m k := by
          unfold queueBase outListBase at *; unfold reachNH at *; omega
        have h2 : a ≠ reachArrBase fr n m k + (2 * n + 1) := by
          unfold reachArrBase outListBase at *; unfold reachNH at *; omega
        rw [hmem, Function.update_of_ne h1, Function.update_of_ne h2]
        exact hzero a (by unfold reachArrBase outListBase at *; omega) }

/-- Completeness of BFS at termination (`rC = rD`): every vertex reaching `2 * n + 1` is marked. -/
private theorem bfsRevCSR_complete {g v ansAddr fr n k m : ℕ} {edges : List Edge} {flows : List ℤ}
    {mem₀ : ℕ → ℕ} {y : Data 20}
    (hinv_y : BFSInv g v ansAddr fr n k m edges flows mem₀ y)
    (hdone_eq : y.regs ReachReg.rC = y.regs ReachReg.rD)
    {z : ℕ} (hrt : Relation.ReflTransGen (HasResidualArc edges flows) z (2 * n + 1)) :
    z < reachNH n ∧ y.mem (reachArrBase fr n m k + z) = 1 := by
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨by unfold reachNH; omega, hinv_y.target_marked⟩
  | @head a b hab _ ih =>
    obtain ⟨i, hi, hiq⟩ := (hinv_y.reach_iff_q b ih.left).mp ih.right
    rw [← hdone_eq] at hi
    exact hinv_y.closed i hi a (by rw [hiq]; exact hab)

/-- Postcondition of `bfsRevCSRCode`: records the `0`/`1` backward residual reachability table at
`reachArrBase`, preserves base registers and memory below `reachArrBase`, and leaves memory at or
above `outListBase` equal to `0`. -/
structure BfsRevCSRPost (g v ansAddr fr n k m : ℕ) (edges : List Edge) (flows : List ℤ)
    (x y : Data 20) : Prop where
  /-- Base registers hold the reachability layout parameters. -/
  base_regs : ReachBaseRegs y g v ansAddr fr n k m
  /-- Every reachability entry in `[0, N_H)` is `0` or `1`. -/
  reach_bool : ∀ z, z < reachNH n →
    y.mem (reachArrBase fr n m k + z) = 0 ∨ y.mem (reachArrBase fr n m k + z) = 1
  /-- Entry `z` is `1` iff `z` reaches `2 * n + 1` via residual arcs. -/
  reach_iff : ∀ z, z < reachNH n →
    (y.mem (reachArrBase fr n m k + z) = 1 ↔
      Relation.ReflTransGen (HasResidualArc edges flows) z (2 * n + 1))
  /-- Every memory cell strictly below `reachArrBase` is unchanged. -/
  frame_below : ∀ a, a < reachArrBase fr n m k → y.mem a = x.mem a
  /-- Every memory cell at or above `outListBase` is `0`. -/
  zero_above : ∀ a, outListBase fr n m k ≤ a → y.mem a = 0

/-- Word-width fits bounds for all intermediate addresses computed in the preamble of
`bfsRevCSRCode`. -/
private theorem bfsRevCSR_preamble_fits {w fr n k m : ℕ}
    (hfit : Fits w (fr + reachScratchSize n m k)) :
    let mh := reachMH n m k; let nh := reachNH n
    Fits w (fr + mh) ∧ Fits w (fr + mh + mh) ∧ Fits w (fr + mh + mh + mh) ∧
    Fits w (fr + mh + mh + mh + mh) ∧ Fits w (fr + mh + mh + mh + mh + nh) ∧
    Fits w (fr + mh + mh + mh + mh + nh + nh) ∧ Fits w (fr + mh + mh + mh + mh + nh + nh + 1) ∧
    Fits w (fr + mh + mh + mh + mh + nh + nh + 1 + nh) ∧
    Fits w (fr + mh + mh + mh + mh + nh + nh + 1 + nh + mh) ∧
    Fits w (fr + mh + mh + mh + mh + nh + nh + 1 + nh + mh + mh) ∧
    Fits w (fr + mh + mh + mh + mh + nh + nh + 1 + nh + mh + mh + nh) ∧
    Fits w (n + n) ∧ Fits w (n + n + 1) ∧
    Fits w (fr + mh + mh + mh + mh + nh + nh + 1 + nh + mh + mh + (n + n + 1)) ∧ Fits w 1 :=
  ⟨hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega),
   hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega)⟩

/-- Bound `remRevDeg ≤ 2 * M_H` when `rC = 0` at the start of the BFS loop. -/
private theorem bfsRevCSR_rem0_le {fr n k m : ℕ} {edges : List Edge} {flows : List ℤ}
    {mem₀ : ℕ → ℕ} {d : Data 20} (hcsr : HoldsRevCSR mem₀ fr n m k edges flows)
    (hd_c : d.regs ReachReg.rC = 0) :
    remRevDeg mem₀ fr n m k d ≤ 2 * reachMH n m k := by
  have hpop0 : poppedSet fr n m k d = ∅ := by
    unfold poppedSet; rw [hd_c]; simp only [Finset.range_zero, Finset.image_empty]
  unfold remRevDeg
  rw [hpop0, Finset.sdiff_empty,
    sum_range_sub_of_mono (fun u => mem₀ (revOffBase fr n m k + u)) (reachNH n) hcsr.off_mono,
    Nat.add_zero, hcsr.off_zero, Nat.sub_zero]
  exact hcsr.off_end_le

/-- Specification of `bfsRevCSRCode`: computes exact backward residual reachability to `2 * n + 1`
in `30 * M_H + 11 * N_H + 22` instructions. -/
theorem bfsRevCSRCode_spec {w g v ansAddr fr n k m : ℕ} {edges : List Edge} {flows : List ℤ}
    {x : Data 20} (hbase : ReachBaseRegs x g v ansAddr fr n k m)
    (hcsr : HoldsRevCSR x.mem fr n m k edges flows)
    (hzero : ∀ a, reachArrBase fr n m k ≤ a → x.mem a = 0)
    (hfit : Fits w (fr + reachScratchSize n m k)) :
    ∃ y, ExecWithin w bfsRevCSRCode x y (30 * reachMH n m k + 11 * reachNH n + 22) ∧
      BfsRevCSRPost g v ansAddr fr n k m edges flows x y := by
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf_2n, hf_2n1, hf_tgt, hf_one⟩ :=
    bfsRevCSR_preamble_fits hfit
  unfold bfsRevCSRCode; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_fr, hbase.reg_mh, hbase.reg_nh, hbase.reg_n, hbase.reg_one]
  refine WP.name fun d hd => ?_
  have hrb_eq : fr + reachMH n m k + reachMH n m k + reachMH n m k + reachMH n m k +
      reachNH n + reachNH n + 1 + reachNH n + reachMH n m k + reachMH n m k =
      reachArrBase fr n m k := by unfold reachArrBase; omega
  have hqb_eq : fr + reachMH n m k + reachMH n m k + reachMH n m k + reachMH n m k +
      reachNH n + reachNH n + 1 + reachNH n + reachMH n m k + reachMH n m k + reachNH n =
      queueBase fr n m k := by unfold queueBase; omega
  have hrb_nh : reachArrBase fr n m k + reachNH n = queueBase fr n m k := by
    unfold reachArrBase queueBase; omega
  have h2n1_eq : n + n + 1 = 2 * n + 1 := by omega
  have hinv0 : BFSInv g v ansAddr fr n k m edges flows x.mem d := bfsRevCSR_init_inv
    (bfs_base_frame hbase
      (by rw [hd]; rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp))
    hzero
    ⟨by rw [hd]; wram_simp; unfold revOffBase; omega,
      by rw [hd]; wram_simp; unfold revTgtBase; omega,
      by rw [hd]; wram_simp; exact hrb_eq, by rw [hd]; wram_simp; exact hqb_eq,
      by rw [hd]; wram_simp, by rw [hd]; wram_simp⟩
    (by rw [hd]; simp only [Data.set_mem, Data.write_mem, hrb_eq, hrb_nh, h2n1_eq])
  obtain ⟨y, hy, hinv_y, hdone⟩ := ExecWithin.loop_potential
    (BFSInv g v ansAddr fr n k m edges flows x.mem)
    (fun s => 11 * (reachNH n - s.regs ReachReg.rC) + 15 * remRevDeg x.mem fr n m k s)
    (fun s hs hc => bfsOuterBody_step hcsr hfit hs hc) hinv0
  have hdone_eq : y.regs ReachReg.rC = y.regs ReachReg.rD := by
    simp only [Cond.holds_lt, not_lt] at hdone; have := hinv_y.head_le; omega
  have hd_c : d.regs ReachReg.rC = 0 := by rw [hd]; wram_simp
  have hrem0 := bfsRevCSR_rem0_le hcsr hd_c
  exact WP.of_execWithin hy ⟨by rw [hd_c]; omega,
    ⟨hinv_y.base, hinv_y.reach_01, fun z hz => ⟨hinv_y.sound z hz, fun hrt =>
      (bfsRevCSR_complete hinv_y hdone_eq hrt).right⟩, hinv_y.frame_lo, hinv_y.zero_hi⟩⟩

end Papers.arxiv_2608_30945.RAM

end
