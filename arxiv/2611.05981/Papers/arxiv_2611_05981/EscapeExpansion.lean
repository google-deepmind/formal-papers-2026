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

public import Papers.arxiv_2611_05981.EscapeCheeger
public import Papers.arxiv_2611_05981.EscapeStep
public import Papers.arxiv_2611_05981.EscapeMass
import Mathlib.Tactic.Linarith

/-!
# Small-set expansion and the law of a lazy walk

This is the deterministic implication used in Lemma 7.9. The transition is
symmetric and lazy on the finite state space. Only sets of at most `L` good
states need an outgoing flow estimate. The first `N` transitions are enough
to control every later time.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {P : A → A → ℝ}
    {G : Finset A} {c L : ℝ}

/-- The lower bound on flow leaving small subsets of the good states. -/
@[expose] def Expands (P : A → A → ℝ) (G : Finset A) (c L : ℝ) : Prop :=
  ∀ S : Finset A, S ⊆ G → (S.card : ℝ) ≤ L →
    c * S.card ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, P x y

/-- A finite-time form of the small-set estimate in Lemma 7.9. -/
theorem small_set_bound (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x y, P x y = P y x)
    (hr : ∀ x, ∑ y, P x y = 1) (hlazy : ∀ x, 1 / 2 ≤ P x x)
    (hL : 0 < L) (hc : 0 ≤ c) (hc' : c ≤ 1) (he : Expands P G c L)
    {u : ℕ → A → ℝ} (hu0 : ∀ x, 0 ≤ u 0 x) (hu1 : ∑ x, u 0 x = 1)
    (hu : ∀ t y, u (t + 1) y = ∑ x, u t x * P x y)
    (B : Finset A) {N t : ℕ} (ht : N ≤ t) :
    (∑ x ∈ B, u t x) ≤ (∑ j ∈ range (N + 1), ∑ x ∈ Gᶜ, u j x) +
      Real.sqrt (B.card * (2 / L + Real.exp (-(c ^ 2 / 2) * N))) := by
  have hq : c ^ 2 / 2 ≤ 1 := by linarith [pow_le_one₀ hc hc' (n := 2)]
  exact mass_bound hp hr hu0 hu1 hu hq (by positivity)
    (advance_sq_le hp hs hr hlazy hL (cheeger hp hs hr hc he))
    (advance_nonexpanding hp hs hr) B ht

end

end Papers.arxiv_2611_05981.Escape
