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

public import Papers.arxiv_2611_05981.TreeFlowAverage
public import Papers.arxiv_2611_05981.RowLabelsBound
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Expectations of bounded payoffs under repeated independent draws
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {A B : Type} {p : A → ℝ} {q : B → ℝ} {f g : A → ℝ}

/-- A payoff normalized to the unit interval. -/
@[expose] def Pay (f : A → ℝ) : Prop := ∀ x, f x ∈ Set.Icc (0 : ℝ) 1

/-- A discrete probability distribution, including distributions on trees. -/
structure Prob (p : A → ℝ) : Prop where
  pos : ∀ x, 0 ≤ p x
  total : HasSum p 1

/-- Expectation with respect to a specified mass function. -/
@[expose] def avg (p f : A → ℝ) := ∑' x, p x * f x

/-- Joint mass function for an independent tuple. -/
@[expose] def iid (p : A → ℝ) (d : ℕ) (x : Fin d → A) := ∏ i, p (x i)

theorem Pay.comp (hf : Pay f) (u : B → A) : Pay (fun x ↦ f (u x)) :=
  fun _ ↦ hf _

theorem Pay.probe (hf : Pay f) : Probe f := ⟨fun _ ↦ (hf _).1, 1, fun _ ↦ (hf _).2⟩

theorem Prob.summable (hp : Prob p) (hf : Pay f) :
    Summable (fun x ↦ p x * f x) := hf.probe.weighted_sum hp.pos hp.total.summable id

theorem Prob.unit (hp : Prob p) (hf : Pay f) : avg p f ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun x ↦ mul_nonneg (hp.pos x) (hf x).1, ?_⟩
  exact ((hp.summable hf).tsum_le_tsum
    (fun x ↦ mul_le_of_le_one_right (hp.pos x) (hf x).2) hp.total.summable).trans_eq
    hp.total.tsum_eq

theorem Prob.compare (hp : Prob p) (hf : Pay f) (hg : Pay g) {ε : ℝ}
    (h : ∀ x, f x ≤ g x + ε) : avg p f ≤ avg p g + ε := by
  have he := (hp.summable hg).hasSum.add (hp.total.mul_right ε)
  rw [one_mul] at he
  refine ((hp.summable hf).tsum_le_tsum ?_ he.summable).trans_eq he.tsum_eq
  intro x
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h x) (hp.pos x)

theorem Prob.tuple (hp : Prob p) (d : ℕ) : Prob (iid p d) :=
  ⟨fun _ ↦ prod_nonneg fun _ _ ↦ hp.pos _, tuples d hp.total⟩

theorem cloud_prob (hp : ∀ i, 0 ≤ p i) (hs : Summable p) : Prob (weight p) :=
  ⟨weight_nonneg hp, weight_total hp hs⟩

theorem tree_prob {d : ℕ} (S : Finset (Shape d)) {μ : ℝ} (hμ : 0 ≤ μ) (r : ℕ) :
    Prob (mass S μ r) := ⟨mass_nonneg S hμ r, mass_sum S hμ r⟩

theorem Prob.cons (hp : Prob p) {j : ℕ} {f : (Fin (j + 1) → A) → ℝ} (hf : Pay f) :
    avg (iid p (j + 1)) f =
      avg p (fun x ↦ avg (iid p j) (fun y ↦ f (Fin.cons x y))) := by
  let e := Fin.consEquiv (fun _ : Fin (j + 1) ↦ A)
  let g (x : Fin (j + 1) → A) := iid p (j + 1) x * f x
  have hg : Summable (fun z ↦ g (e z)) := e.summable_iff.mpr ((hp.tuple _).summable hf)
  change ∑' x, g x = _
  rw [← e.tsum_eq g, hg.tsum_prod]
  simp only [e, g, avg, iid, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_assoc, ← tsum_mul_left]

/-- Disintegrate a countable law along a chosen decomposition of its histories. -/
theorem Prob.split {T : A → Type} {r : A → ℝ} {s : ∀ a, T a → ℝ}
    (hq : Prob q) (e : (Σ a, T a) ≃ B)
    (he : ∀ a b, q (e ⟨a, b⟩) = r a * s a b) {u : B → ℝ} (hu : Pay u) :
    avg q u = avg r (fun a ↦ avg (s a) fun b ↦ u (e ⟨a, b⟩)) := by
  let g (b : B) := q b * u b
  have hg : Summable (fun z ↦ g (e z)) := e.summable_iff.mpr (hq.summable hu)
  change ∑' b, g b = _
  rw [← e.tsum_eq g, hg.tsum_sigma]
  simp only [g, avg, he, mul_assoc, ← tsum_mul_left]

end

end

end Papers.arxiv_2611_05981.Neighborhood
