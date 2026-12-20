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

public import Papers.arxiv_2611_05981.NeighborhoodForest
public import Papers.arxiv_2611_05981.RevealBall

/-!
# The truncated ball returns the explored multiset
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

/-- Unexamined clauses must be active and avoid all examined vertices. -/
@[expose] def Outside (L : Ledger n k) (z : Assignment n)
    (R : Multiset (RandomClause n k)) :=
  ∀ c ∈ R, Escape.active z c ∧ Disjoint (drawClause c).vars L.done

theorem Outside.avoids (h : Outside L z R) (hu : u ∈ L.done) : degree R u = 0 :=
  degree_zero fun c hc hv ↦ disjoint_left.mp (h c hc).2 hv hu

theorem Closed.degrees (h : Closed L z o H) (hr : Outside L z R)
    (hd : ∀ v ∈ L.seen, degree R v < k ^ 4) (hu : u ∈ L.seen) :
    degree (L.form + R) u ≤ k ^ 4 := by
  rw [degree_add]
  have hh := h.cap u hu
  by_cases hv : u ∈ L.done
  · rw [hr.avoids hv, add_zero]
    rwa [ite_eq_left hv] at hh
  · rw [ite_eq_right hv] at hh
    have := hd u hu
    omega

theorem Closed.local_tree (h : Closed L z o (r + 1)) (hr : Outside L z R)
    (hd : ∀ v ∈ L.seen, degree R v < k ^ 4) :
    LocallyTreeStructured (drawFormula (indexed (L.form + R))) univ (r + 1) (k ^ 4) o := by
  have ha := h.extra (R := R) fun c hc ↦ (hr c hc).2
  refine ⟨h.forest_of_agrees ha, fun u hu ↦ ?_⟩
  rw [h.ball ha] at hu
  rw [degree_indexed]
  exact h.degrees hr hd hu

theorem Closed.read (h : Closed L z o (r + 1)) (hr : Outside L z R)
    (hd : ∀ v ∈ L.seen, degree R v < k ^ 4) :
    readBall (r + 1) (L.form + R) z o = some L.form := by
  classical
  have ht := h.local_tree hr hd
  have ha := h.extra (R := R) fun c hc ↦ (hr c hc).2
  have he : (L.form + R).filter (Escape.active z) = L.form + R := by
    refine Multiset.filter_eq_self.mpr fun c hc ↦ ?_
    exact (Multiset.mem_add.mp hc).elim h.active_clause (fun hc ↦ (hr _ hc).1)
  let Q (A : Multiset (RandomClause n k)) := extractBall (indexed A)
    (truncatedBall (drawFormula (indexed A)) univ (r + 1) (k ^ 4) o)
  change Q ((L.form + R).filter (Escape.active z)) = _
  rw [he]
  unfold Q
  rw [truncatedBall, ite_eq_left ht, extractBall, h.ball ha, h.sample ha,
    ite_eq_left (show L.seen.Nonempty from ⟨o, h.root⟩)]

end

end

end Papers.arxiv_2611_05981.Neighborhood
