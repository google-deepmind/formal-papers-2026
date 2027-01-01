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

public import Papers.arxiv_2611_05981.WitnessDomination
public import Papers.arxiv_2611_05981.SupportCombine
import Mathlib.Tactic.FieldSimp

/-!
# Poisson event probabilities and changes of intensity
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {A B C M : Type} [Fintype A] [Fintype B] [Fintype C]
  [AddCommMonoid M] {p : A → ℝ} {q : B → ℝ} {c : C → ℝ}
  {y : A → M} {z : B → M} {u : C → M} {f : M → ℝ} {t : M}
open PoissonSupport
variable {P Q : Cloud A → Prop} {w : A → ℝ} {K : ℝ}

/-- Probability of an event in the ordered Poisson experiment. -/
@[expose] def chance (p : A → ℝ) (P : Cloud A → Prop) := ∑' d, weight p d * hit P d

omit [Fintype A] in
theorem chance_sum [Finite A] (hp : ∀ i, 0 ≤ p i) (P : Cloud A → Prop) :
    HasSum (fun d ↦ weight p d * hit P d) (chance p P) := by
  let : Fintype A := Fintype.ofFinite _
  exact ((hit_probe P).weighted_sum (weight_nonneg hp)
    (weight_total hp (hasSum_fintype _).summable).summable id).hasSum

omit [Fintype A] in
theorem chance_nonneg (hp : ∀ i, 0 ≤ p i) (P : Cloud A → Prop) : 0 ≤ chance p P :=
  tsum_nonneg fun d ↦ mul_nonneg (weight_nonneg hp _) ((hit_probe P).nonneg d)

omit [Fintype A] in
theorem chance_mono [Finite A] (hp : ∀ i, 0 ≤ p i) (h : ∀ d, P d → Q d) :
    chance p P ≤ chance p Q := by
  classical
  refine hasSum_le (fun d ↦ mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp _))
    (chance_sum hp P) (chance_sum hp Q)
  rw [hit, hit]
  split
  · next he => rw [ite_eq_left (h d he)]
  · exact ite_nonneg zero_le_one le_rfl

omit [Fintype A] [Fintype B] in
theorem chance_union [Finite A] (hp : ∀ i, 0 ≤ p i) (S : Finset B) (R : B → Cloud A → Prop)
    (h : ∀ d, P d → ∃ i ∈ S, R i d) :
    chance p P ≤ ∑ i ∈ S, chance p (R i) := by
  refine hasSum_le ?_ (chance_sum hp P)
    (hasSum_sum fun i (_ : i ∈ S) ↦ chance_sum hp (R i))
  intro d
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp _)
  have hh (i) (_ : i ∈ S) : 0 ≤ hit (R i) d := (hit_probe _).nonneg _
  rw [hit]
  split
  · next he =>
      obtain ⟨i, hi, hr⟩ := h d he
      exact le_trans (by rw [hit, ite_eq_left hr]) (single_le_sum hh hi)
  · exact sum_nonneg hh

theorem tilt_sum (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i) (y : A → M)
    (hf : Probe f) (K : ℝ) :
    HasSum (fun d : Cloud A ↦ weight p d *
      (K * (∏ i, w (d.2 i)) * f (shift y d)))
      (exp (-(∑ i, p i)) * K * series (fun i ↦ p i * w i) y f 0) := by
  let q (i) := p i * w i
  have hq (i) : 0 ≤ q i := mul_nonneg (hp _) (hw _)
  have hh := hf.weighted_sum (weight_nonneg hq)
    (weight_total hq (hasSum_fintype _).summable).summable (shift y)
  rw [series, applyShifts]
  simp only [zero_add, mul_assoc]
  refine ((((hh.hasSum.mul_left _).mul_left _).mul_left _)).congr_fun fun d ↦ ?_
  simp only [weight, tsum_fintype, q, prod_mul_distrib]
  rw [exp_neg (∑ i, p i * w i)]
  field_simp

theorem chance_tilt (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i) (y : A → M)
    (hf : Probe f) (hk : 0 ≤ K)
    (h : ∀ d : Cloud A, P d → 1 ≤ K * (∏ i, w (d.2 i)) * f (shift y d)) :
    chance p P ≤ exp (-(∑ i, p i)) * K * series (fun i ↦ p i * w i) y f 0 := by
  classical
  refine hasSum_le (fun d ↦ mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp _))
    (chance_sum hp P) (tilt_sum hp hw y hf K)
  rw [hit]
  split
  · exact h d ‹_›
  · exact mul_nonneg (mul_nonneg hk (prod_nonneg fun _ _ ↦ hw _)) (hf.nonneg _)

end

end

end Papers.arxiv_2611_05981.Witness
