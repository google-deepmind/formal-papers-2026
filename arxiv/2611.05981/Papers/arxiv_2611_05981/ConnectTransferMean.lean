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

public import Papers.arxiv_2611_05981.TypicalConnectivity
public import Papers.arxiv_2611_05981.PoissonComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Separating the two kinds of failure in §7

The first contribution depends only on the original draw after averaging auxiliary
randomness. The second is a function of the endpoints and the augmented multiset.
Only the second contribution needs a change of law.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Augmentation

variable {n k m : ℕ}

private theorem sum_pi_pair {X : Type*} (S : Finset X) (f : X → X → ℝ) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S), f (x 0) (x 1)) =
      ∑ a ∈ S, ∑ b ∈ S, f a b := by
  classical
  rw [← sum_product' _ _ f]
  refine sum_bij (fun x _ ↦ (x 0, x 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    simpa only [Fintype.mem_piFinset, Fin.forall_fin_two, mem_product] using hx
  · intro x _ y _ h
    exact (finTwoArrowEquiv X).injective h
  · rintro ⟨a, b⟩ h
    refine ⟨![a, b], ?_, rfl⟩
    simpa [Fin.forall_fin_two] using h

variable {p : FormulaDraw n k m → Assignment n → Assignment n → ℝ}
  {u : FormulaDraw n k m → ℝ}
  {f : (Fin 2 → Assignment n) → Multiset (RandomClause n k) → ℝ}

private theorem pairFailure_le_split (hkn : k ≤ n) (d : FormulaDraw n k m)
    (hs : (drawSolutions d).Nonempty)
    (h : ∀ x : Fin 2 → Assignment n, x 0 ∈ drawSolutions d → x 1 ∈ drawSolutions d →
      1 - p d (x 0) (x 1) ≤ u d + auxiliaryRate hkn (f x) d (x 0) (x 1)) :
    pairFailure (drawFormula d) (p d) ≤ u d +
      (∑ x ∈ Fintype.piFinset (fun _ : Fin 2 ↦ drawSolutions d),
        auxiliaryRate hkn (f x) d (x 0) (x 1)) / (drawSolutions d).card ^ 2 := by
  let S := drawSolutions d
  have hsum := sum_le_sum (s := Fintype.piFinset (fun _ : Fin 2 ↦ S))
    (fun x hx ↦ h x (Fintype.mem_piFinset.mp hx 0) (Fintype.mem_piFinset.mp hx 1))
  rw [sum_sub_distrib, sum_add_distrib, sum_pi_pair S (fun _ _ ↦ 1), sum_pi_pair S (p d),
    sum_pi_pair S (fun _ _ ↦ u d)] at hsum
  simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
  have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  change (if S.Nonempty then 1 - (∑ x ∈ S, ∑ y ∈ S, p d x y) / (S.card : ℝ) ^ 2 else 1) ≤
    u d + (∑ x ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S), auxiliaryRate hkn (f x) d (x 0) (x 1)) /
      (S.card : ℝ) ^ 2
  rw [ite_eq_left hs]
  field_simp
  linarith only [hsum]

open scoped Classical in
/-- Restricting to the solution-count event leaves the endpoint-independent estimate
unchanged and produces exactly the uniform pair mass for the other term. -/
theorem cutoff_mean_le_split (hk : 0 < k) (hkn : k ≤ n) (hu : ∀ d, 0 ≤ u d)
    (h : ∀ d, ∀ x : Fin 2 → Assignment n, x 0 ∈ drawSolutions d → x 1 ∈ drawSolutions d →
      1 - p d (x 0) (x 1) ≤ u d + auxiliaryRate hkn (f x) d (x 0) (x 1)) :
    (∑ d : FormulaDraw n k m with CountCut d, drawMass hkn d * pairFailure (drawFormula d) (p d)) ≤
      (∑ d, drawMass hkn d * u d) +
      uniformEventMass (drawMass (m := m) hkn) drawSolutions
        (fun d x ↦ auxiliaryRate hkn (f x) d (x 0) (x 1))
        (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) (cutoffFactor n k m) := by
  have hfilter :
      (univ.filter fun d : FormulaDraw n k m ↦
        2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m ≤ cutoffFactor n k m * (drawSolutions d).card ∧
          (drawSolutions d).Nonempty) = univ.filter CountCut := by
    ext d
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, CountCut.nonempty hk h⟩⟩
  unfold uniformEventMass
  rw [hfilter]
  have hu' : (∑ d with CountCut d, drawMass hkn d * u d) ≤ ∑ d, drawMass hkn d * u d :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun d _ _ ↦ mul_nonneg (drawMass_pos hkn d).le (hu d))
  refine le_trans ?_ (add_le_add_left hu' _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun d hd ↦ ?_
  rw [mul_div_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (pairFailure_le_split hkn d (CountCut.nonempty hk (mem_filter.mp hd).2) (h d))
    (drawMass_pos hkn d).le

/-- A finite union bound under the Poisson law, including any further randomness
represented by rates on the multiset of clauses. -/
theorem poissonMass_union {ι : Type*} [Fintype ι] (hkn : k ≤ n) (m : ℕ)
    {F : Multiset (RandomClause n k) → ℝ} {G : ι → Multiset (RandomClause n k) → ℝ}
    (hF : ∀ S, F S ∈ Set.Icc (0 : ℝ) 1) (hG : ∀ i S, G i S ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ S, F S ≤ ∑ i, G i S) :
    poissonMass (clauseWeight hkn) F m ≤ ∑ i, poissonMass (clauseWeight hkn) (G i) m := by
  have hw := fun c ↦ (clauseWeight_pos hkn c).le
  have hw' := sum_clauseWeight hkn
  have hs := fun i (_ : i ∈ (univ : Finset ι)) ↦ poissonMass_summable hw hw' (hG i) m
  unfold poissonMass
  rw [← Summable.tsum_finsetSum hs]
  refine Summable.tsum_le_tsum ?_ (poissonMass_summable hw hw' hF m) (summable_sum hs)
  intro j
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [fixedMass_draw]
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_le_sum fun d _ ↦ ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h _) (drawMass_pos hkn d).le

end

end Papers.arxiv_2611_05981
