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

public import Papers.arxiv_2611_05981.WitnessInvoice
public import Papers.arxiv_2611_05981.WitnessChance

/-!
# An exponential moment bound for a specified witness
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
  {D : ℝ} {h : ℕ}

theorem product_bound (hu : unforced (drawFormula d) x = U)
    (S R : Finset (Fin n)) (T : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    τ ^ (billed (drawFormula d) x S R).card *
        exp (2 * T * exceptionalIncidences (drawFormula d) x S) ≤
      ∏ a, factor x (U ∪ S) S (S ∪ R) T τ (d a) := by
  classical
  have h₁ := prod_le_prod₀ (s := univ)
    (fun _ _ ↦ mul_nonneg (ite_nonneg ht zero_le_one)
      (ite_nonneg (exp_pos _).le zero_le_one))
    (fun i _ ↦ contribution_le_factor hu S R T ht ht' i)
  rw [prod_mul_distrib, ← prod_filter, ← prod_filter, prod_const,
    ← Real.exp_sum, ← mul_sum] at h₁
  simpa only [exceptionalIncidences, filter_mem_eq_inter, univ_inter, Nat.cast_sum,
    drawFormula, hu] using h₁

/-- Event for a proposed pair of sets, including the specified unforced set. -/
@[expose] def realized (x : Assignment n) (ε κ N : ℝ) (h : ℕ) (U S R : Finset (Fin n))
    (d : Cloud (RandomClause n k)) :=
  let F := drawFormula d.2
  unforced F x = U ∧ AuxiliaryCore.Witness F x ε κ N S ∧
    ∃ B ⊆ U, energy F (flipSet x (S ∪ B)) ≤ h ∧ active F x S B = R

theorem realized_raw (hr : realized x ε κ N h U S R ⟨j, d⟩) :
    (billed (drawFormula d) x S R).card ≤ h ∧
      ((zeroRows (drawFormula d) x S R).card : ℝ) + (zeroCols (drawFormula d) x S R).card ≤
        2 * (exceptionalIncidences (drawFormula d) x S : ℝ) + κ * N + h := by
  obtain ⟨hu, hw, B, hb, hy, rfl⟩ := hr
  have hh := witness_constraints hw (hb.trans (subset_of_eq hu.symm)) hy
  rw [billed, card_union_of_disjoint pools_disjoint]
  exact hh

theorem constraints_weight {a b z : ℕ} (ht : 0 ≤ T) (hd : 0 ≤ D)
    (ha : a ≤ h) (hb : (b : ℝ) ≤ 2 * z + κ * N + h) :
    1 ≤ exp (T * (κ * N + h) + D * h) *
      (exp (-D) ^ a * exp (2 * T * z)) * exp (-T) ^ b := by
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, one_le_exp_iff]
  have he : (a : ℝ) ≤ h := by exact_mod_cast ha
  linarith only [mul_le_mul_of_nonneg_left he hd, mul_le_mul_of_nonneg_left hb ht]

theorem realized_weight (ht : 0 ≤ T) (hd : 0 ≤ D)
    (e : Cloud (RandomClause n k)) (hr : realized x ε κ N h U S R e) :
    1 ≤ exp (T * (κ * N + h) + D * h) *
        (∏ i, factor x (U ∪ S) S (S ∪ R) T (exp (-D)) (e.2 i)) *
        pair (penalty 0) (charge (exp (-T))) (shift (record x (U ∪ S) S (S ∪ R)) e) := by
  obtain ⟨j, d⟩ := e
  obtain ⟨ha, hb⟩ := realized_raw hr
  have hu : unforced (drawFormula d) x = U := hr.1
  rw [pair, outside_full ((subset_of_eq hu).trans subset_union_left), one_mul, read_charge hu]
  rw [← Nat.cast_add] at hb
  refine (constraints_weight ht hd ha hb).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    (pow_nonneg (exp_pos _).le _)
  exact product_bound hu S R T (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hd))

theorem realized_chance (hk : 2 ≤ k) (hkn : k ≤ n) (m : ℕ) (x : Assignment n)
    (hr : R ⊆ U) (S : Finset (Fin n)) (ht : 0 ≤ T) (hd : 0 ≤ D) (ε κ N : ℝ) (h : ℕ) :
    chance (intensity (k := k) m x) (realized x ε κ N h U S R) ≤
      exp (-(m : ℝ)) * exp (T * (κ * N + h) + D * h) *
        (exp (idleMass k m x (U ∪ S) S (S ∪ R) T (exp (-D))) *
          ((exp (rate n k m) - 1) ^ (n - (U ∪ S).card) *
            matrix (↥S) (↥(S ∪ R)) (entryRate k m (U ∪ S)) (exp (-T)))) := by
  have hx := (exp_pos (-T)).le
  have hy := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hz := (exp_pos (-D)).le
  refine (chance_tilt (fun c ↦ intensity_nonneg m x c)
    (factor_nonneg x (U ∪ S) S (S ∪ R) T hz) (record x (U ∪ S) S (S ∪ R))
    (pair_probe (penalty_probe le_rfl zero_le_one) (charge_probe hx hy))
    (exp_pos _).le (realized_weight ht hd)).trans ?_
  rw [total (by omega : 0 < k) hkn]
  exact mul_le_mul_of_nonneg_left (three_parts hk hkn m x subset_union_right
    (union_subset subset_union_right (hr.trans subset_union_left)) T hz hx hy) (by positivity)

end

end

end Papers.arxiv_2611_05981.Witness
