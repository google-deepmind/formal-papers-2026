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


public import Papers.arxiv_2611_05981.BallRealization
public import Papers.arxiv_2611_05981.BallLimitTheorem

/-!
# Total variation and empirical convergence for all bounded functions of balls
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree Ordinary ConnectEvents

open Filter
open scoped Topology

variable {n d r : ℕ} {G : Instance n (d + 1)} {x : Assignment n}
  {ts : List (Tree d)} {v w : Fin n} {C α : ℝ}

theorem Realizes.single_ball (h : Realizes [r] [v] [] G x ts) :
    readBall r v G x = seeTree r (firstTree ts) := by
  have he := h.balls
  cases ts <;> simp_all only [List.zipWith_cons_cons, List.zipWith_nil_right,
    List.zipWith_nil_left, List.cons_ne_nil, List.cons.injEq, firstTree, List.headD_cons,
    and_true]

theorem Realizes.pair_ball (h : Realizes [r, r] [v, w] [] G x ts) :
    readBall r v G x = seeTree r (firstTree ts) ∧
      readBall r w G x = seeTree r (firstTree ts.tail) := by
  have he := h.balls
  rcases ts with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at he
  · simp at he
  simpa [firstTree] using he

/-- Test at one variable, with agreement proved for both one and two roots. -/
@[expose] def ballTest (d r : ℕ) (i : GraphLaw.Index) (π : Kind → Kind) (g : Kind → ℝ)
    (hg : ∀ a, |g a| ≤ C) : TestAt d r C i where
  read v F x := g (π (readBall r v F x))
  test t := g (π (seeTree r t))
  bound _ _ _ := hg _
  limitBound _ := hg _
  at_root _ _ _ _ h := congrArg (g ∘ π) h.single_ball
  at_pair _ _ _ _ _ _ h :=
    ⟨congrArg (g ∘ π) h.pair_ball.1, congrArg (g ∘ π) h.pair_ball.2⟩

/-- A joint observation at two distinct roots. -/
@[expose] def joint (π : Kind → Kind) (r : ℕ) (v w : Fin n) (g : Kind → Kind → ℝ)
    (G : Instance n (d + 1)) (x : Assignment n) :=
  g (π (readBall r v G x)) (π (readBall r w G x))

/-- Deviation of the empirical average from the tree expectation. -/
@[expose] def deviation (π : Kind → Kind) (r : ℕ) (μ : (Kind → ℝ) → ℝ) (δ : ℝ)
    (g : Kind → ℝ) (G : Instance n (d + 1)) (x : Assignment n) : ℝ :=
  if δ ≤ |(∑ v, g (π (readBall r v G x))) / n - μ g| then 1 else 0

/-- The four limits of Lemma 2.4. The bounds are uniform in the roots and tests. Taking
event indicators gives total variation. The two nested expectations draw independent
truncations. The empirical estimates are stated as bounds on deviation probabilities. -/
structure BallConvergence (P : Policy d) (α : ℝ) (π : Kind → Kind)
    (μ : ℕ → (Kind → ℝ) → ℝ) : Prop where
  fixed : ∀ (r : ℕ) (C ε : ℝ), 0 ≤ C → 0 < ε →
    ∀ᶠ i in density α, ∀ (v w : Vertex d i), v ≠ w → ∀ g : Kind → Kind → ℝ,
      (∀ a b, |g a b| ≤ C) →
      |finite P i (joint π r v w g) - μ r (fun a ↦ μ r (g a))| < ε
  empirical : ∀ (r : ℕ) (C δ ε : ℝ), 0 ≤ C → 0 < δ → 0 < ε →
    ∀ᶠ i in density α, ∀ g : Kind → ℝ, (∀ a, |g a| ≤ C) →
      finite P i (deviation π r (μ r) δ g) < ε
  poissonized : ∀ (L : ℕ → ℝ), (∀ t, 0 ≤ L t) →
    Tendsto (fun t ↦ L t / size d t) atTop (𝓝 α) →
    ∀ (r : ℕ) (C ε : ℝ), 0 ≤ C → 0 < ε →
    ∀ᶠ t in atTop, ∀ (v w : Fin (size d t)), v ≠ w → ∀ g : Kind → Kind → ℝ,
      (∀ a b, |g a b| ≤ C) →
      |poisson P t (L t) (joint π r v w g) - μ r (fun a ↦ μ r (g a))| < ε
  empirical_poisson : ∀ (L : ℕ → ℝ), (∀ t, 0 ≤ L t) →
    Tendsto (fun t ↦ L t / size d t) atTop (𝓝 α) →
    ∀ (r : ℕ) (C δ ε : ℝ), 0 ≤ C → 0 < δ → 0 < ε →
    ∀ᶠ t in atTop, ∀ g : Kind → ℝ, (∀ a, |g a| ≤ C) →
      poisson P t (L t) (deviation π r (μ r) δ g) < ε

/-- Identification of the single-tree expectation suffices for all four limits. -/
theorem ball_convergence (P : Policy d) (hα : 0 ≤ α) (π : Kind → Kind)
    (μ : ℕ → (Kind → ℝ) → ℝ)
    (hm : ∀ r (g : Kind → ℝ) (C : ℝ), (∀ a, |g a| ≤ C) →
      tree P (rate d α) r (fun t ↦ g (π (seeTree r t))) = μ r g) :
    BallConvergence P α π μ := by
  let g' (r : ℕ) (g : Kind → Kind → ℝ) :=
    fun a b : Tree d ↦ g (π (seeTree r a)) (π (seeTree r b))
  have agree (r : ℕ) {n : ℕ} (v w : Fin n) (g : Kind → Kind → ℝ) :
      Compatible [r, r] [v, w] [] (joint π r v w g) (both (g' r g)) := by
    intro F x ts h
    unfold joint
    rw [h.pair_ball.1, h.pair_ball.2]
    rfl
  have law (r : ℕ) (g : Kind → Kind → ℝ) (C : ℝ) (hg : ∀ a b, |g a b| ≤ C) :
      forest P (rate d α) [r, r] (both (g' r g)) = μ r (fun a ↦ μ r (g a)) := by
    have h (a) := hm r (g a) C (hg a)
    have hb (a) : |μ r (g a)| ≤ C := by
      rw [← h]
      exact tree_contracts _ (rate_nonneg d hα) _ fun _ ↦ hg _ _
    rw [both_eq, ← hm r _ C hb]
    exact congrArg (tree P (rate d α) r) (funext fun t ↦ h _)
  have emp (r : ℕ) (i : GraphLaw.Index) (δ : ℝ) (g : Kind → ℝ) (C : ℝ)
      (hg : ∀ a, |g a| ≤ C) :
      failure P α δ (ballTest d r i π g hg) = finite P i (deviation π r (μ r) δ g) := by
    unfold failure deviation
    simp only [average_eq, ballTest, hm r g C hg]
  have lim := exchangeable P hα
  constructor
  · intro r C ε hC hε
    filter_upwards [lim.fixed C hC [r, r] ε hε] with i hi v w hv g hg
    rw [← law r g C hg]
    exact hi [v, w] _ _ rfl (by simp [hv]) (fun _ _ ↦ hg _ _) (fun _ ↦ hg _ _) (agree r v w g)
  · intro r C δ ε hC hδ hε
    filter_upwards [lim.empirical C hC r δ ε hδ hε] with i hi g hg
    rw [← emp r i δ g C hg]
    exact hi _
  · intro L hL hr r C ε hC hε
    filter_upwards [lim.poissonized L hL hr C hC [r, r] ε hε] with t ht v w hv g hg
    rw [← law r g C hg]
    exact ht [v, w] _ _ rfl (by simp [hv]) (fun _ _ ↦ hg _ _) (fun _ ↦ hg _ _) (agree r v w g)
  intro L hL hr r C δ ε hC hδ hε
  filter_upwards [lim.empirical_poisson L hL hr C hC r δ ε hδ hε] with t ht g hg
  have hh := ht (fun j ↦ ballTest d r (t, j) π g hg)
  simp only [emp] at hh
  exact hh

end

end

end Papers.arxiv_2611_05981.BallLimit
