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

public import Papers.arxiv_2611_05981.ExploreTrial
public import Papers.arxiv_2611_05981.RepairLocalLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Conditional comparison under partial exposure of the forcing rows
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Finset Augmentation ForwardForcing

variable {n k m : ℕ} {z : Assignment n} {hkn : k ≤ n}

/-- An event on the full draw. -/
abbrev RowEvent (n k : ℕ) := Multiset (RandomClause n k) → Prop

/-- A witness established by an exploration on the displayed set of labels. -/
abbrev Witness (n k : ℕ) := Option ℕ → Finset (Fin n) → RowEvent n k

/-- Fresh forcing rows can be changed without affecting the past. -/
@[expose] def Past (z : Assignment n) (B : Finset (Fin n)) (A : RowEvent n k) :=
  ∀ v ∉ B, ∀ S c, Forces (drawClause c) z v → (A ({c} + S) ↔ A S)

/-- Every further continuation, after revealing the rows in U and obtaining
a witness, still has conditional probability at least the stated payoff.
Keep the probability of the past as a factor to allow null events. -/
@[expose] def Continues (hkn : k ≤ n) (m : ℕ) (z : Assignment n)
    (B W : Finset (Fin n)) (A E : RowEvent n k) (R : Witness n k) (b : ℕ)
    (p : Option ℕ → ℝ) : Prop :=
  ∀ x U D, U.card ≤ b → Disjoint U (B ∪ W) → Past z (B ∪ U) D →
    (∀ S, D S → A S ∧ R x U S) →
    risk hkn m D * p x ≤ risk hkn m (fun S ↦ D S ∧ E S)

/-- Compare a branching trial to a finite exploration, uniformly over a
past on B, with labels W reserved for later calls. -/
@[expose] def Simulates (hkn : k ≤ n) (m : ℕ) (z : Assignment n)
    (B W : Finset (Fin n)) (T : Trial) (R : Witness n k) (b : ℕ) (δ : ℝ) : Prop :=
  ∀ (A E : RowEvent n k) (p : Option ℕ → ℝ), Past z B A →
    (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) → Continues hkn m z B W A E R b p →
    risk hkn m A * (testMean T p - δ) ≤ risk hkn m (fun S ↦ A S ∧ E S)

theorem row_risk_nonneg (hkn : k ≤ n) (m : ℕ) (A : RowEvent n k) : 0 ≤ risk hkn m A := by
  classical
  rw [risk_eq, poissonMass]
  exact tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ mul_nonneg
    (prod_nonneg fun _ _ ↦ (clauseWeight_pos hkn _).le) (ite_nonneg zero_le_one le_rfl))

variable {B W : Finset (Fin n)} {R : Witness n k} {b : ℕ} {δ : ℝ}

theorem sim_trivial (x : Option ℕ) (h : ∀ S, R x ∅ S) (hd : 0 ≤ δ) :
    Simulates hkn m z B W (trivialTrial x) R b δ := by
  intro A E p ha _ hc
  rw [test_trivial]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ hd) (row_risk_nonneg _ _ _)).trans
    (hc x ∅ A (by simp) (by simp) (by simpa using ha) (fun S hs ↦ ⟨hs, h S⟩))

/-- Two successive explorations may use the same formula. The second
conditions on the rows exposed by the first and avoids their labels. -/
theorem sim_pair {T V : Trial} {u w a c : ℝ} {R₁ R₂ : Witness n k}
    {D : Finset (Fin n)} {b₁ b₂ : ℕ} {δ₁ δ₂ : ℝ}
    (ht : Moments T u w) (hv : Moments V a c) (hd : 0 ≤ δ₂)
    (f : Option ℕ → Option ℕ → Option ℕ)
    (h₁ : Simulates hkn m z B (W ∪ D) T R₁ b₁ δ₁)
    (h₂ : ∀ U : Finset (Fin n), U.card ≤ b₁ → Disjoint U (B ∪ (W ∪ D)) →
      Simulates hkn m z (B ∪ U) W V R₂ b₂ δ₂)
    (hb : b₁ + b₂ ≤ b) (he : δ₁ + δ₂ ≤ δ)
    (hj : ∀ x y U U' S, Disjoint U U' → R₁ x U S → R₂ y U' S → R (f x y) (U ∪ U') S) :
    Simulates hkn m z B W (pair T V f) R b δ := by
  intro A E p ha hp hc
  let q := fun x ↦ testMean V (fun y ↦ p (f x y))
  have hq (x) : q x ∈ Set.Icc (0 : ℝ) 1 := test_range hv (fun _ ↦ hp _)
  have hq' (x) : max 0 (q x - δ₂) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one ((sub_le_self _ hd).trans (hq x).2)⟩
  rw [test_pair ht hv f hp]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (row_risk_nonneg _ _ _))
    (h₁ A E _ ha hq' ?_)
  · change testMean T q - δ ≤ _
    linarith only [he, test_lower ht hq hd]
  intro x U A₁ hU hu hA₁ hx
  rw [mul_max_of_nonneg _ _ (row_risk_nonneg _ _ _), mul_zero]
  refine max_le (row_risk_nonneg _ _ _) (h₂ U hU hu A₁ E _ hA₁ (fun _ ↦ hp _) ?_)
  intro y U' A₂ hU' hu' hA₂ hy
  apply hc (f x y) (U ∪ U') A₂
  · exact (card_union_le _ _).trans ((Nat.add_le_add hU hU').trans hb)
  · simp only [disjoint_union_left, disjoint_union_right] at hu hu' ⊢
    exact ⟨⟨hu.1, hu'.1.1⟩, hu.2.1, hu'.2⟩
  · rwa [← union_assoc]
  · intro S hS
    obtain ⟨hh, hy'⟩ := hy S hS
    obtain ⟨ha', hx'⟩ := hx S hh
    simp only [disjoint_union_right] at hu'
    exact ⟨ha', hj x y U U' S hu'.1.2.symm hx' hy'⟩

end

end

end Papers.arxiv_2611_05981.LocalRepair
