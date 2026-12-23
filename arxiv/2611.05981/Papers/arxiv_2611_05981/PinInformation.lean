module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PinEntropy
public import Papers.arxiv_2611_05981.PinTuple

/-!
# Average information left after revealing random coordinates
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

variable {n : ℕ}

/-- Expectation after revealing `u` uniform coordinates of a random assignment. -/
@[expose] def afterPin (hn : 0 < n) (p : CoreLaw.Dist (Assignment n)) (u : ℕ)
    (f : CoreLaw.Dist (Assignment n) → ℝ) :=
  E (sites hn u) fun J ↦ E p fun x ↦ f (pin p (project J) x)

/-- Mean entropy of a tuple of `u` sampled coordinates. -/
@[expose] def blockH (hn : 0 < n) (p : CoreLaw.Dist (Assignment n)) (u : ℕ) :=
  E (sites hn u) fun J ↦ H p (project J)

/-- Expected posterior entropy of an independent tuple given the pins. -/
theorem chain_average (hn : 0 < n) (p : CoreLaw.Dist (Assignment n)) (u l : ℕ) :
    afterPin hn p u (fun q ↦ blockH hn q l) = blockH hn p (u + l) - blockH hn p u := by
  unfold afterPin blockH sites
  rw [E_iid_append (j := u) (l := l), ← E_sub]
  refine E_congr fun J _ ↦ ?_
  rw [E_comm p, ← E_const (iid (uniformIdx hn) l) (H p (project J)), ← E_sub]
  refine E_congr fun I _ ↦ ?_
  rw [H_chain, H_congr p (project_append J I)]

/-- Mean uncertainty of one more coordinate after `u` pins. -/
@[expose] def bitH (hn : 0 < n) (p : CoreLaw.Dist (Assignment n)) (u : ℕ) :=
  afterPin hn p u (fun q ↦ E (uniformIdx hn) fun i ↦ H q (bit i))

theorem bitH_bounds (hn : 0 < n) (p : CoreLaw.Dist (Assignment n)) (u : ℕ) :
    0 ≤ bitH hn p u ∧ bitH hn p u ≤ log 2 :=
  ⟨E_nonneg fun _ _ ↦ E_nonneg fun _ _ ↦ E_nonneg fun _ _ ↦ H_nonneg _ _,
    E_le fun _ _ ↦ E_le fun _ _ ↦ E_le fun _ _ ↦ H_bit _ _⟩

theorem bitH_eq (hn : 0 < n) (p : CoreLaw.Dist (Assignment n)) (u : ℕ) :
    bitH hn p u = blockH hn p (u + 1) - blockH hn p u := by
  rw [← chain_average]
  refine E_congr fun J _ ↦ E_congr fun x _ ↦ ?_
  let q := pin p (project J) x
  change E (uniformIdx hn) (fun i ↦ H q (bit i)) = blockH hn q 1
  rw [← E_draw_at (fun _ : Fin 1 ↦ uniformIdx hn) 0 (fun i ↦ H q (bit i))]
  refine E_congr fun I _ ↦ H_congr q fun y z ↦ ?_
  exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h,
    fun h ↦ congrFun h 0⟩

/-- Mean relative entropy of the joint law with respect to its product of marginals. -/
@[expose] def cost (hn : 0 < n) (l : ℕ) (p : CoreLaw.Dist (Assignment n)) :=
  E (sites hn l) fun I ↦ kl (jointLaw p (bit ∘ I)) (independent p (bit ∘ I))

theorem cost_eq (hn : 0 < n) (l : ℕ) (p : CoreLaw.Dist (Assignment n)) :
    cost hn l p = l * E (uniformIdx hn) (fun i ↦ H p (bit i)) - blockH hn p l := by
  unfold cost
  simp only [kl_joint, Function.comp_apply, E_sub]
  congr 1
  rw [E_sum (sites hn l) univ (fun a I ↦ H p (bit (I a)))]
  have h (i : Fin l) : E (sites hn l) (fun I ↦ H p (bit (I i))) =
      E (uniformIdx hn) (fun a ↦ H p (bit a)) :=
    E_draw_at (fun _ ↦ uniformIdx hn) i (fun a ↦ H p (bit a))
  simp [h]

theorem cost_pinned (hn : 0 < n) (p : CoreLaw.Dist (Assignment n)) (u l : ℕ) :
    afterPin hn p u (cost hn l) =
      ∑ s ∈ range l, (bitH hn p u - bitH hn p (u + s)) := by
  rw [sum_sub_distrib]
  have ht : ∑ s ∈ range l, bitH hn p (u + s) =
      blockH hn p (u + l) - blockH hn p u := by
    simp only [bitH_eq, add_assoc]
    simpa using sum_range_sub (fun s ↦ blockH hn p (u + s)) l
  rw [ht, ← chain_average]
  simp only [sum_const, card_range, nsmul_eq_mul, afterPin, cost_eq, E_sub, E_mul, bitH]

end

end

end Papers.arxiv_2611_05981.Pinning
