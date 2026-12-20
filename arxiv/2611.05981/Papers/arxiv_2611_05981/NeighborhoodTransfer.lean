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

public import Papers.arxiv_2611_05981.NeighborhoodBoundary
public import Papers.arxiv_2611_05981.NeighborhoodScore
public import Papers.arxiv_2611_05981.NeighborhoodSimulation

/-!
# A finite lower bound for the planted mean in Lemma 4.11
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

open ProbabilityTheory

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}
variable {m : ℕ} {θ : ℝ}

theorem total_mean (hkn : k ≤ n) (ht : θ ∈ Set.Icc (0 : ℝ) 1) (r m : ℕ)
    (z : Assignment n) :
    poissonMass (clauseWeight hkn) (Escape.total (Reveal.score r θ) z) m =
      ∑ o : Fin n, poissonMass (clauseWeight hkn)
        (fun A ↦ Reveal.score r θ (A.filter (Escape.active z)) z o) m := by
  let f (o : Fin n) (A : Multiset (RandomClause n k)) :=
    Reveal.score r θ (A.filter (Escape.active z)) z o
  have hs (o : Fin n) (_ : o ∈ univ) := poissonMass_summable
    (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
    (f := f o) (fun _ ↦ (Reveal.score_marked ht).unit _ _ _) m
  unfold poissonMass
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun j ↦ ?_
  simp only [fixedMass, Escape.total, score_filter, f, mul_sum]
  rw [sum_comm]

/-- One root in the retained Poissonized formula. The same variable
budget b controls both internal collisions and all boundary degrees. -/
theorem Scale.root_mean (h : Scale n k b (forcingMean n k m)) (z : Assignment n)
    (o : Fin n) (ht : θ ∈ Set.Icc (0 : ℝ) 1) (hb : 1 + cost k (r + 1) ≤ b) :
    mean (active (k - 1)) k (forcingMean n k m) θ r ≤
      poissonMass (clauseWeight h.hkn)
        (fun A ↦ Reveal.score r θ (A.filter (Escape.active z)) z o) m +
        b * loss k + error k (r + 1) := by
  let f (A : Multiset (RandomClause n k)) := Reveal.score r θ A z o
  have hf : Pay f := fun _ ↦ (Reveal.score_marked ht).unit _ _ _
  have hg : Pay (fun x : Sample k (r + 1) ↦ average k θ (S := active (k - 1)) (r := r) x) :=
    fun _ ↦ average_unit ht k _
  rw [← (average_sum (active (k - 1)) h.pos ht k r).tsum_eq,
    initial_mean h.hk h.hkn m z o hf]
  refine h.root z o hf hb hg (mul_nonneg (Nat.cast_nonneg _) (loss_pos k).le) ?_
  intro L x hw hl he hx
  exact h.finish z hf he (hg x).2 fun _ hr hd ↦ hx.score ⟨hw, hl⟩ ht hr hd

theorem Scale.total (h : Scale n k b (forcingMean n k m)) (z : Assignment n)
    (ht : θ ∈ Set.Icc (0 : ℝ) 1) (hb : 1 + cost k (r + 1) ≤ b) {a : ℝ}
    (ha : a + b * loss k + error k (r + 1) ≤ mean (active (k - 1)) k (forcingMean n k m) θ r) :
    a * n ≤ poissonMass (clauseWeight h.hkn) (Escape.total (Reveal.score r θ) z) m := by
  rw [total_mean h.hkn ht, show a * n = ∑ _ : Fin n, a by simp [mul_comm]]
  refine sum_le_sum fun o _ ↦ ?_
  exact le_of_add_le_add_right (le_of_add_le_add_right
    (ha.trans (h.root_mean z o ht hb)))

end

end

end Papers.arxiv_2611_05981.Neighborhood
