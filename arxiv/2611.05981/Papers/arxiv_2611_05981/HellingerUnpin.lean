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

public import Papers.arxiv_2611_05981.Hellinger
public import Papers.arxiv_2611_05981.PinHybrid

/-!
# Removing the pins and comparing tuples with reference marginals
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {n M l : ℕ} {q : Fin n → ℝ}

/-- Reference law for a tuple of coordinates. -/
@[expose] def productBits (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (I : Fin l → Fin n) :=
  CoreLaw.draw fun a ↦ bern (q (I a)) (hq _)

/-- Mean absolute difference of a one-site marginal and the reference. -/
@[expose] def bias (hn : 0 < n) (q : Fin n → ℝ) (p : CoreLaw.Dist (Assignment n)) :=
  E (uniformIdx hn) fun i ↦ |marg p i - q i|

/-- Mean squared Hellinger discrepancy at one site. -/
@[expose] def discrepancy (hn : 0 < n) (q : Fin n → ℝ) (p : CoreLaw.Dist (Assignment n)) :=
  E (uniformIdx hn) fun i ↦ hd (marg p i) (q i)

/-- Total variation distance to independent reference bits, averaged over sampled tuples. -/
@[expose] def tupleError (hn : 0 < n) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (l : ℕ) (p : CoreLaw.Dist (Assignment n)) :=
  E (sites hn l) fun I ↦ tv (jointLaw p (bit ∘ I)) (productBits hq I)

theorem bias_sq (hn : 0 < n) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (p : CoreLaw.Dist (Assignment n)) : bias hn q p ^ 2 ≤ discrepancy hn q p := by
  apply (E_sq _ _).trans
  refine E_mono fun i _ ↦ ?_
  rw [sq_abs]
  exact sq_le_hd (marg_mem p i) (hq i)

theorem tuple_bias (hn : 0 < n) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (l : ℕ) (p : CoreLaw.Dist (Assignment n)) :
    tupleError hn hq l p ≤ deviation hn l p + l * bias hn q p := by
  let f := fun (a : Fin l) (I : Fin l → Fin n) ↦ |marg p (I a) - q (I a)|
  have h : (l : ℝ) * bias hn q p = E (sites hn l) (fun I ↦ ∑ a, f a I) := by
    have he (a : Fin l) : E (sites hn l) (f a) = bias hn q p :=
      E_draw_at (fun _ ↦ uniformIdx hn) a (fun i ↦ |marg p i - q i|)
    rw [E_sum _ _ f]
    simp [he]
  rw [h, deviation, ← E_add]
  refine E_mono fun I _ ↦ (tv_triangle _ _ _).trans (add_le_add_right ?_ _)
  exact (tv_draw _ _).trans_eq (sum_congr rfl fun _ _ ↦ tv_bern)

theorem unpin_tuple (hn : 0 < n) (hM : 0 < M) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (l : ℕ) (p : CoreLaw.Dist (Assignment n)) :
    tupleError hn hq l p ≤ pinned hn hM p (tupleError hn hq l) := by
  unfold pinned afterPin
  rw [← E_const (uniformIdx hM) (tupleError hn hq l p)]
  refine E_mono fun u _ ↦ ?_
  rw [← E_const (sites hn u.val) (tupleError hn hq l p)]
  refine E_mono fun J _ ↦ ?_
  unfold tupleError
  rw [E_comm p]
  exact E_mono fun I _ ↦ tv_average _ _ _ _ (unpin_image p (project J) (project I))

theorem pinned_bias (hn : 0 < n) (hM : 0 < M) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (p : CoreLaw.Dist (Assignment n)) :
    pinned hn hM p (bias hn q) ≤ √(pinned hn hM p (discrepancy hn q)) := by
  refine le_sqrt_of_sq_le ((E_sq _ _).trans (E_mono fun _ _ ↦ ?_))
  refine (E_sq _ _).trans (E_mono fun _ _ ↦ ?_)
  exact (E_sq _ _).trans (E_mono fun _ _ ↦ bias_sq hn hq _)

/-- Finite form of the tuple estimate in the proof of Lemma 6.2. -/
theorem tuple_bound (hn : 0 < n) (hM : 0 < M) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (l : ℕ) (p : CoreLaw.Dist (Assignment n)) :
    tupleError hn hq l p ≤ √(l * ((l : ℝ) - 1) * log 2 / (4 * M)) +
      l * √(pinned hn hM p (discrepancy hn q)) := by
  refine (unpin_tuple hn hM hq l p).trans (le_trans ?_ (add_le_add (factorization hn hM p l)
    (mul_le_mul_of_nonneg_left (pinned_bias hn hM hq p) (Nat.cast_nonneg l))))
  simp only [pinned, afterPin, ← E_mul, ← E_add]
  exact E_mono fun _ _ ↦ E_mono fun _ _ ↦ E_mono fun _ _ ↦ tuple_bias hn hq l _

end

end

end Papers.arxiv_2611_05981.Ordinary
