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

public import Papers.arxiv_2611_05981.BallLimitPoisson

/-!
# The fixed-radius conclusions with a random clause count
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {A : Type} {l : Filter A} {n : A → ℕ} {L : A → ℝ} {d : ℕ} {α C : ℝ}

/-- Random number of independent marked clauses with a Poisson law of mean `M`. -/
@[expose] def poisson (P : Policy d) (t : ℕ) (M : ℝ)
    (f : Graph d (t, 0) → Assignment (size d t) → ℝ) :=
  mixDegree M (fun j ↦ finite P (t, j) f)

theorem poisson_forest (P : Policy d) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hn : Tendsto n l atTop) (hL : ∀ a, 0 ≤ L a)
    (hr : Tendsto (fun a ↦ L a / size d (n a)) l (𝓝 α))
    (rs : List ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ (I : List (Fin (size d (n a))))
      (f : Instance (size d (n a)) (d + 1) → Assignment (size d (n a)) → ℝ)
      (g : List (Tree d) → ℝ), I.length = rs.length → I.Nodup →
      Uniform C f → Bdd C g → Compatible rs I [] f g →
      |poisson P (n a) (L a) f - forest P (rate d α) rs g| < ε := by
  let Q (t : ℕ) (z : ℕ → ℝ) (c : ℝ) :=
    ∃ (I : List (Fin (size d t)))
      (f : Instance (size d t) (d + 1) → Assignment (size d t) → ℝ) (g : List (Tree d) → ℝ),
      I.length = rs.length ∧ I.Nodup ∧ Uniform C f ∧ Bdd C g ∧ Compatible rs I [] f g ∧
      z = (fun j ↦ finite P (t, j) f) ∧ c = forest P (rate d α) rs g
  have hb : ∀ t z c, Q t z c → Bdd C z ∧ |c| ≤ C := by
    rintro t z c ⟨I, f, g, _, _, hf, hg, _, rfl, rfl⟩
    exact ⟨fun _ ↦ finite_bound _ _ hf, forest_contracts _ (rate_nonneg d hα) _ hg⟩
  have hs : ∀ b : ℝ, 0 < b →
      ∀ᶠ i in density α, ∀ z c, Q i.1 z c → |z i.2 - c| < b := by
    intro b h
    filter_upwards [forest_limit P hα hC rs h] with i hi
    rintro z c ⟨I, f, g, hl, hu, hf, hg, he, rfl, rfl⟩
    exact hi I f g hl hu hf hg he
  filter_upwards [mix_limit hn hL (ratio_excess hn d hr) hC hb hs hε] with a ha
  intro I f g hl hu hf hg he
  exact ha _ _ ⟨I, f, g, hl, hu, hf, hg, he, rfl, rfl⟩

theorem poisson_empirical (P : Policy d) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hn : Tendsto n l atTop) (hL : ∀ a, 0 ≤ L a)
    (hr : Tendsto (fun a ↦ L a / size d (n a)) l (𝓝 α))
    (r : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ T : ∀ j, TestAt d r C (n a, j),
      mixDegree (L a) (fun j ↦ failure P α δ (T j)) < ε := by
  let Q (t : ℕ) (z : ℕ → ℝ) (c : ℝ) :=
    ∃ T : ∀ j, TestAt d r C (t, j), z = (fun j ↦ failure P α δ (T j)) ∧ c = 0
  have hb : ∀ t z c, Q t z c → Bdd 1 z ∧ |c| ≤ 1 := by
    rintro t z c ⟨T, rfl, rfl⟩
    refine ⟨fun j ↦ ?_, by norm_num⟩
    obtain ⟨hp, he⟩ := failure_unit P α δ (T j)
    exact (abs_of_nonneg hp).le.trans he
  have hs : ∀ b : ℝ, 0 < b →
      ∀ᶠ i in density α, ∀ z c, Q i.1 z c → |z i.2 - c| < b := by
    intro b h
    filter_upwards [empirical_limit P hα hC r hδ h] with i hi
    rintro z c ⟨T, rfl, rfl⟩
    rw [sub_zero, abs_of_nonneg (failure_unit _ _ _ _).1]
    exact hi _
  filter_upwards [mix_limit hn hL (ratio_excess hn d hr) zero_le_one hb hs hε] with a ha
  intro T
  have he := ha _ _ ⟨T, rfl, rfl⟩
  rw [sub_zero] at he
  exact (le_abs_self _).trans_lt he

end

end

end Papers.arxiv_2611_05981.BallLimit
