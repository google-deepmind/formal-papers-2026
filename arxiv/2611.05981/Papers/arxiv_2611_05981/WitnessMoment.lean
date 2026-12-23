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

public import Papers.arxiv_2611_05981.WitnessFixed

/-!
# Counting the pairs in the conditional first moment
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}
  {t D p δ a b β ν : ℝ} {h l s : ℕ}

open PoissonSupport

/-- Choices of q forced variables and r unforced variables. -/
@[expose] def choices (U : Finset (Fin n)) (q r : ℕ) :=
  (powersetCard q Uᶜ) ×ˢ (powersetCard r U)

theorem choices_card (U : Finset (Fin n)) (q r : ℕ) :
    (choices U q r).card = (n - U.card).choose q * U.card.choose r := by
  rw [choices, card_product, card_powersetCard, card_powersetCard, card_compl, Fintype.card_fin]

theorem choices_mem :
    (S, R) ∈ choices U q r ↔ Disjoint S U ∧ S.card = q ∧ R ⊆ U ∧ R.card = r := by
  rw [choices, mem_product, mem_powersetCard, mem_powersetCard, and_assoc]
  simp only [Finset.disjoint_left, Finset.subset_iff, mem_compl]

open scoped Classical in
/-- The random count X with U specified. Its value is zero off the event that
the unforced set equals U. -/
@[expose] def pairCount (x : Assignment n) (ε κ N : ℝ) (h : ℕ)
    (U : Finset (Fin n)) (q r : ℕ) (d : Cloud (RandomClause n k)) : ℕ :=
  ((choices U q r).filter fun a ↦ realized x ε κ N h U a.1 a.2 d).card

/-- Total planted weight of X at the specified unforced set. -/
@[expose] def numerator (k m : ℕ) (x : Assignment n) (ε κ N : ℝ) (h : ℕ)
    (U : Finset (Fin n)) (q r : ℕ) : ℝ :=
  ∑' d : Cloud (RandomClause n k), weight (intensity m x) d * pairCount x ε κ N h U q r d

/-- Conditional expectation of X given the unforced set U. -/
@[expose] def meanPairs (k m : ℕ) (x : Assignment n) (ε κ N : ℝ) (h : ℕ)
    (U : Finset (Fin n)) (q r : ℕ) : ℝ :=
  numerator k m x ε κ N h U q r /
    chance (intensity (k := k) m x) (fun e ↦ unforced (drawFormula e.2) x = U)

theorem numerator_sum (k m : ℕ) (x : Assignment n) (ε κ N : ℝ) (h : ℕ)
    (U : Finset (Fin n)) (q r : ℕ) :
    numerator k m x ε κ N h U q r =
      ∑ a ∈ choices U q r, chance (intensity (k := k) m x) (realized x ε κ N h U a.1 a.2) := by
  classical
  have hs := hasSum_sum fun a (_ : a ∈ choices U q r) ↦ chance_sum
    (fun c : RandomClause n k ↦ intensity_nonneg m x c) (realized x ε κ N h U a.1 a.2)
  exact (hs.congr_fun (g := fun d ↦
    weight (intensity m x) d * (pairCount x ε κ N h U q r d : ℝ)) fun d ↦ by
      rw [← mul_sum]
      simp only [hit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, pairCount]).tsum_eq

/-- The right-hand side of the first moment estimate, with explicit errors. -/
@[expose] def momentCap (n s q r h : ℕ) (t ρ N u T D κ : ℝ) :=
  ((n - s).choose q : ℝ) * (s.choose r : ℝ) * perPair q (q + r) h t ρ N u T D κ

theorem numerator_le (hb : Bounds n k (U.card + q) (rate n k m) N T D)
    (hs : Shape q (q + r) (rho n k m (U.card + q)) N u)
    (x : Assignment n) (ε κ : ℝ) (h : ℕ) :
    numerator k m x ε κ N h U q r ≤ setMass (exp (-rate n k m)) U *
      momentCap n U.card q r h (rate n k m) (rho n k m (U.card + q)) N u T D κ := by
  rw [numerator_sum]
  have he (i : Finset (Fin n) × Finset (Fin n)) (hi : i ∈ choices U q r) :
      chance (intensity (k := k) m x) (realized x ε κ N h U i.1 i.2) ≤
        setMass (exp (-rate n k m)) U *
          perPair q (q + r) h (rate n k m) (rho n k m (U.card + q)) N u T D κ := by
    obtain ⟨hd, hq, hr, hr'⟩ := choices_mem.mp hi
    exact realized_le hb hs hd hr hq hr' x ε κ h
  refine (sum_le_sum he).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, choices_card, Nat.cast_mul, momentCap]
  ring

/-- Finite version of Lemma 8.13 with a free reciprocal log tilt D.
This holds for every x, including when there are no feasible pairs. -/
theorem conditional_moment (hb : Bounds n k (U.card + q) (rate n k m) N T D)
    (hs : Shape q (q + r) (rho n k m (U.card + q)) N u)
    (x : Assignment n) (ε κ : ℝ) (h : ℕ) :
    meanPairs k m x ε κ N h U q r ≤
      momentCap n U.card q r h (rate n k m) (rho n k m (U.card + q)) N u T D κ := by
  rw [meanPairs, unforced_law (by have := hb.width; omega : 0 < k) hb.fits,
    div_le_iff₀ (setMass_pos hb.positive U), mul_comm _ (setMass _ _)]
  exact numerator_le hb hs x ε κ h

end

end

end Papers.arxiv_2611_05981.Witness
