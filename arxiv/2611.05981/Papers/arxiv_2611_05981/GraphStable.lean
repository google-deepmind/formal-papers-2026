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

public import Papers.arxiv_2611_05981.GraphTest

/-!
# Preserving empirical weights when a vertex is reinserted
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter Augmentation
open scoped Topology

variable {n d m N K t : ℕ} {D α b c : ℝ} {f : ℝ → ℝ}

/-- A bounded graph statistic with vanishing expected change under root insertion. -/
structure Stable (d : ℕ) (w : ∀ {n : ℕ}, 0 < n → Instance n (d + 1) → ℝ) : Prop where
  unit : ∀ {n} (hn : 0 < n) F, w hn F ∈ Set.Icc (0 : ℝ) 1
  insert : ∀ N, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ {n m} (hn : 0 < n) (h : d ≤ n) (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m),
      E (iid (ordered h) N) (fun x ↦
        |w (Nat.succ_pos n) (restore v y (Prod.snd ∘ x)) - w hn (bag y)|) ≤ e n

theorem stable_one (d : ℕ) : Stable d (fun _ _ ↦ 1) where
  unit := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  insert := by
    intro N
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
    intro n m hn h v y
    simp only [sub_self, abs_zero, E_const, le_refl]

theorem stable_empirical (d K t : ℕ) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    Stable d (fun hn F ↦ empirical hn K t F f) where
  unit hn F := empirical_unit hn _ _ F hf
  insert N := ⟨_, perturbation_zero d K t N, fun hn h v y ↦ empirical_change hn h v y _ _ N hf⟩

/-- Mean variation of the empirical prior distribution about a target experiment. -/
@[expose] def meanVariation (d K t : ℕ) (X : Signal) (i : Index) :=
  random d i fun F ↦ variation (uniformIdx (positive d i.1)) (prior K t F) X

theorem weighted_error {A : Type} [Fintype A] (μ : CoreLaw.Dist A)
    (w g : A → ℝ) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (he : E μ (fun x ↦ |w x - a|) ≤ b) (hc : |E μ g - c| ≤ D) :
    |E μ (fun x ↦ w x * g x) - a * c| ≤ b + D := by
  refine (abs_sub_le _ (a * E μ g) _).trans (add_le_add ?_ ?_)
  · rw [← E_mul, ← E_sub]
    refine (abs_E _ _).trans ((E_mono fun x _ ↦ ?_).trans he)
    rw [← sub_mul, abs_mul, abs_of_nonneg (hg x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg x).2
  rw [← mul_sub, abs_mul, abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hc

theorem close_tendsto {A : Type} {l : Filter A} {u v e : A → ℝ}
    (hv : Tendsto v l (𝓝 b)) (he : Tendsto e l (𝓝 0))
    (h : ∀ a, |u a - v a| ≤ e a) : Tendsto u l (𝓝 b) := by
  have hl := hv.sub he
  have hh := hv.add he
  rw [sub_zero] at hl
  rw [add_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hh
    (fun a ↦ by linarith only [(abs_le.mp (h a)).1])
    (fun a ↦ by linarith only [(abs_le.mp (h a)).2])

theorem fewer_zero (d : ℕ) (i : Index) (N : ℕ) (f : Graph d i → ℝ) :
    random d (fewer 0 N i) f =
      E (formulaLaw (fits d i.1) (i.2 - N)) (fun y ↦ f (bag y)) := rfl

end

end

end Papers.arxiv_2611_05981.GraphLaw
