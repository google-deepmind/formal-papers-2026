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

public import Papers.arxiv_2611_05981.NeighborhoodRead
public import Papers.arxiv_2611_05981.NeighborhoodRealizes
public import Papers.arxiv_2611_05981.RevealFlow

/-!
# Pointwise score of a completed active exploration
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

open ConnectEvents Reveal

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}
variable {m : ℕ} {d : FormulaDraw n k m} {I : Finset (Fin m)}
  {R : Multiset (RandomClause n k)}
variable {θ : ℝ}

theorem Seal.payoff {x : Plain (active (k - 1)) r} (hs : Seal L z (r + 1) o x)
    (h : Closed L z o (r + 1)) (hp : θ ∈ Set.Icc (0 : ℝ) 1) :
    average k θ x ≤ Reveal.flow r θ L.form z o := by
  have hx := hs.realizes h (d := indexed L.form) (I := univ) (Spread.bag_indexed _)
  rw [h.zero] at hx
  exact hx.flow h.forest h.valid hp k

theorem Seal.score {x : Plain (active (k - 1)) r} (hs : Seal L z (r + 1) o x)
    (h : Closed L z o (r + 1)) (hp : θ ∈ Set.Icc (0 : ℝ) 1)
    (hr : Outside L z R) (hd : ∀ v ∈ L.seen, degree R v < k ^ 4) :
    average k θ x ≤ Reveal.score r θ (L.form + R) z o := by
  rw [Reveal.score, h.read hr hd]
  exact hs.payoff h hp

theorem score_filter (r : ℕ) (θ : ℝ) (A : Multiset (RandomClause n k)) (z : Assignment n)
    (o : Fin n) : Reveal.score r θ (Escape.alive A z) z o =
      Reveal.score r θ (A.filter (Escape.active z)) z o := by
  have he : (Escape.alive A z).filter (Escape.active z) =
      (A.filter (Escape.active z)).filter (Escape.active z) := by
    rw [Escape.alive, Multiset.filter_filter, Multiset.filter_filter]
    exact Multiset.filter_congr fun _ _ ↦
      (and_iff_left_of_imp fun ha ↦ card_pos.mp ha.1).trans and_self_iff.symm
  have hh : readBall (r + 1) (Escape.alive A z) z o =
      readBall (r + 1) (A.filter (Escape.active z)) z o := by
    unfold readBall
    rw [he]
  simp only [Reveal.score, hh]

end

end

end Papers.arxiv_2611_05981.Neighborhood
