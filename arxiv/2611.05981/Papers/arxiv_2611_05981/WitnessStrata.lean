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

public import Papers.arxiv_2611_05981.WitnessTails

/-!
# Covering every low-energy witness by its two size parameters
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}
  {t D p δ a b β ν : ℝ} {h l s : ℕ}

open Filter ForcingDrift
open scoped Topology

open SoftField (Cloud)

/-- Low-energy witness in a random Poisson-length list of clauses. -/
@[expose] def bad (x : Assignment n) (h : ℕ) (ε κ N : ℝ) (d : Cloud (RandomClause n k)) :=
  ¬NoWitness (drawFormula d.2) x h ε κ N

/-- All possible witness sizes at a specified unforced set. -/
@[expose] def grid (U : Finset (Fin n)) (N ε : ℝ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter fun i ↦
    |(i.1 : ℝ) / N - 6 / 7| ≤ ε ∧ i.2 ≤ U.card

theorem grid_size (U : Finset (Fin n)) (N ε : ℝ) :
    (grid U N ε).card ≤ (n + 1) ^ 2 := by
  unfold grid
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product, card_range, sq]

/-- Some proposed pair occurs in this size class. -/
@[expose] def occurs (x : Assignment n) (h : ℕ) (ε κ N : ℝ)
    (U : Finset (Fin n)) (i : ℕ × ℕ) (d : Cloud (RandomClause n k)) :=
  ∃ a ∈ choices U i.1 i.2, realized x ε κ N h U a.1 a.2 d

theorem occurs_le (k m : ℕ) (x : Assignment n) (h : ℕ) (ε κ N : ℝ)
    (U : Finset (Fin n)) (i : ℕ × ℕ) :
    chance (intensity (k := k) m x) (occurs x h ε κ N U i) ≤
      numerator k m x ε κ N h U i.1 i.2 := by
  rw [numerator_sum]
  exact chance_union (fun _ ↦ intensity_nonneg ..) _ _ fun _ he ↦ he

theorem bad_implies_occurs (hn : 0 < N) (hu : unforced (drawFormula d) x = U)
    (hb : bad x h ε κ N ⟨j, d⟩) :
    ∃ i ∈ grid U N ε, occurs x h ε κ N U i ⟨j, d⟩ := by
  unfold bad NoWitness at hb
  push Not at hb
  obtain ⟨y, hy, hw⟩ := hb
  let S := changes (drawFormula d) x y
  let B := delta x y ∩ U
  let R := active (drawFormula d) x S B
  have hB : B ⊆ U := inter_subset_right
  have hr : R ⊆ U := fun _ he ↦ hB (mem_active.mp he).1
  have he : flipSet x (S ∪ B) = y := by
    have ha : S ∪ B = delta x y := by
      rw [show S = delta x y \ U by unfold S changes; rw [hu]]
      exact sdiff_union_inter _ _
    rw [ha]
    funext v
    simp only [flipSet, mem_delta]
    cases x v <;> cases y v <;> decide
  have hs : Disjoint S U := disjoint_left.mpr fun i hi ↦ by rw [← hu]; exact hw.1 i hi
  have hq : |(S.card : ℝ) / N - 6 / 7| ≤ ε := by
    change AuxiliaryCore.Witness (drawFormula d) x ε κ N S at hw
    rw [abs_le]
    constructor
    · linarith only [(le_div_iff₀ hn).mpr hw.2.1]
    · linarith only [(div_le_iff₀ hn).mpr hw.2.2.1]
  have hle (V : Finset (Fin n)) : V.card < n + 1 :=
    Nat.lt_succ_of_le ((card_le_univ V).trans_eq (Fintype.card_fin _))
  refine ⟨(S.card, R.card), mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (hle S), mem_range.mpr (hle R)⟩, hq, card_le_card hr⟩,
    (S, R), choices_mem.mpr ⟨hs, rfl, hr, rfl⟩, hu, hw, B, hB, ?_, rfl⟩
  rwa [he]

/-- Restriction of the bad event to the prescribed set of unforced variables. -/
@[expose] def badAt (x : Assignment n) (h : ℕ) (ε κ N : ℝ)
    (U : Finset (Fin n)) (d : Cloud (RandomClause n k)) :=
  unforced (drawFormula d.2) x = U ∧ bad x h ε κ N d

theorem typical_bound (hc : Calibration ε κ T) (hd : Ready k n ε T)
    (x : Assignment n) (hu : |(U.card : ℝ) / expectedUnforced k n - 1| ≤ ε) :
    chance (intensity (k := k) (prefixCount k n) x)
        (badAt x (energyCap k n) ε κ (expectedUnforced k n) U) ≤
      setMass (exp (-prefixRate k n)) U *
        ((n + 1 : ℝ) ^ 2 * exp (-(1 / 50000) * expectedUnforced k n)) := by
  have hi (c : RandomClause n k) := intensity_nonneg (prefixCount k n) x c
  refine (chance_union hi (grid U (expectedUnforced k n) ε)
    (occurs x (energyCap k n) ε κ (expectedUnforced k n) U)
    (fun d hb ↦ bad_implies_occurs hd.window.pos hb.1 hb.2)).trans ?_
  refine (sum_le_sum fun i he ↦ (occurs_le ..).trans
    (pair_decay hc hd x hu (mem_filter.mp he).2.1 (mem_filter.mp he).2.2)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    (setMass_pos (prefix_pos hd.window.large hd.window.fits) _).le
  exact_mod_cast grid_size U (expectedUnforced k n) ε

theorem combined_bound (hc : Calibration ε κ T) (hd : Ready k n ε T)
    (x : Assignment n) (U : Finset (Fin n)) :
    chance (intensity (k := k) (prefixCount k n) x)
        (badAt x (energyCap k n) ε κ (expectedUnforced k n) U) ≤
      setMass (exp (-prefixRate k n)) U *
        ((n + 1 : ℝ) ^ 2 * exp (-(1 / 50000) * expectedUnforced k n)) +
        (tailWeight (exp (-prefixRate k n)) (expectedUnforced k n) ε (ε / 4) U +
          tailWeight (exp (-prefixRate k n)) (expectedUnforced k n) ε (-(ε / 4)) U) := by
  have hp := prefix_pos hd.window.large hd.window.fits
  have hh := exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)
  by_cases hu : |(U.card : ℝ) / expectedUnforced k n - 1| ≤ ε
  · exact le_add_of_le_of_nonneg (typical_bound hc hd x hu)
      (add_nonneg (tail_nonneg (exp_pos _).le hh _ _ _ _) (tail_nonneg (exp_pos _).le hh _ _ _ _))
  · refine le_add_of_nonneg_of_le (mul_nonneg (setMass_pos hp U).le (by positivity)) ?_
    have hk : 0 < k := by have := hd.window.large.hk; omega
    refine le_trans ?_ (atypical_le (exp_pos _).le hh hd.window.pos hc.tol.le hu)
    rw [prefixRate, ← unforced_law hk hd.window.fits _ x]
    exact chance_mono (fun _ ↦ intensity_nonneg ..) fun _ he ↦ he.1

end

end

end Papers.arxiv_2611_05981.Witness
