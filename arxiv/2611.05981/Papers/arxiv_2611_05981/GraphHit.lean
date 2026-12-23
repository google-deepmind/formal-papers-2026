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

public import Papers.arxiv_2611_05981.GraphFootprint

/-!
# Effect of inserting a random set of root clauses on a reference probability
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n d k N l K t : ℕ}

/-- Number of partner positions hitting a given set of enlarged labels. -/
@[expose] def hits (v : Fin (n + 1)) (S : Finset (Fin (n + 1))) (I : Fin l → Fin n) : ℝ :=
  ∑ j, if skip v (I j) ∈ S then 1 else 0

theorem hits_nonneg (v : Fin (n + 1)) (S : Finset (Fin (n + 1))) (I : Fin l → Fin n) :
    0 ≤ hits v S I := sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl

theorem hits_small {v : Fin (n + 1)} {S : Finset (Fin (n + 1))} {I : Fin l → Fin n}
    (h : hits v S I < 1) (j : Fin l) : skip v (I j) ∉ S := by
  intro he
  have ht := single_le_sum (f := fun i ↦ if skip v (I i) ∈ S then (1 : ℝ) else 0)
    (fun _ _ ↦ ite_nonneg zero_le_one le_rfl) (mem_univ j)
  rw [ite_eq_left he] at ht
  exact h.not_ge ht

theorem expected_hits (hn : 0 < n) (v : Fin (n + 1)) (S : Finset (Fin (n + 1))) (l : ℕ) :
    E (sites hn l) (hits v S) ≤ l * (S.card / (n : ℝ)) := by
  have he : E (uniformIdx hn) (fun i ↦ if skip v i ∈ S then (1 : ℝ) else 0) ≤
      S.card / (n : ℝ) := by
    let T := univ.filter fun i ↦ skip v i ∈ S
    have ht : T.card ≤ S.card :=
      card_le_card_of_injOn (skip v) (fun _ hi ↦ (mem_filter.mp hi).2)
        (skip v).injective.injOn
    rw [E, uniformIdx]
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)
  unfold hits sites iid
  rw [E_sum _ _ (fun j (I : Fin l → Fin n) ↦ if skip v (I j) ∈ S then 1 else 0)]
  simpa only [E_draw_at, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_sum (s := (univ : Finset (Fin l))) (fun j _ ↦
      (E_draw_at (fun _ : Fin l ↦ uniformIdx hn) j
        (fun i ↦ if skip v i ∈ S then (1 : ℝ) else 0)).le.trans he)

theorem added_avoids {v : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (x : Fin N → Ordered n d) (hv : v ∉ S) (hh : hits v S (partners x) < 1) :
    ∀ c ∈ added v (Prod.snd ∘ x), ∀ i ∈ S, i ∉ c.1.val := by
  rw [added, bag_forall]
  intro j i hi hm
  rcases mem_insert.mp hm with rfl|hm
  · exact hv hi
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hm
  obtain ⟨a, rfl⟩ := (order_range (x j) u).mp hu
  exact hits_small hh (finProdFinEquiv (j, a)) (by rwa [partners_at])

end

end

end Papers.arxiv_2611_05981.GraphLaw
