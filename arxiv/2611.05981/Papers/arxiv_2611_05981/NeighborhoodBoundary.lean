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
public import Papers.arxiv_2611_05981.NeighborhoodRequest

/-!
# The remaining Poisson cloud and the degree cutoff at the boundary
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}
variable {f : Multiset (RandomClause n k) → ℝ} {ε : ℝ}

/-- Positive-mass histories of the residual cloud avoid every inspected label. -/
theorem outside_of_mass {x : Cloud (RandomClause n k)}
    (h : weight (fresh μ z L.done) x ≠ 0) : Outside L z (bag x.2) := by
  intro c hc
  obtain ⟨i, hi, he⟩ := Multiset.mem_sum.mp hc
  obtain rfl := Multiset.mem_singleton.mp he
  by_contra hn
  have hh : fresh μ z L.done (x.2 i) = 0 := ite_eq_right hn
  exact h (by rw [weight, prod_eq_zero hi hh, mul_zero])

/-- Exponential majorant for the excess degree at any one label.
The uninspected mean can only have decreased. -/
theorem Scale.degree_sum (h : Scale n k b μ) (z : Assignment n) (B : Finset (Fin n))
    (v : Fin n) :
    ∃ a ≤ loss k, HasSum (fun x : Cloud (RandomClause n k) ↦ weight (fresh μ z B) x *
      exp ((degree (bag x.2) v : ℝ) - (k : ℝ) ^ 4)) a := by
  have he := entry_sum (k := k) μ z v B (fun _ ↦ 1)
  simp only [mul_one] at he
  have hr := (he.symm.le.trans (entry_bound h.hk h.hkn h.pos z v B)).trans h.rate
  simp only [degree, countP_bag]
  exact exp_count (fresh_nn h.pos z B) (fun c ↦ v ∈ (drawClause c).vars) hr

theorem Scale.finish (h : Scale n k b μ) (z : Assignment n) (hf : Pay f)
    (hb : L.seen.card ≤ b) {a : ℝ} (ha : a ≤ 1)
    (hd : ∀ R, Outside L z R → (∀ v ∈ L.seen, degree R v < k ^ 4) → a ≤ f (L.form + R)) :
    a ≤ value μ z f L + b * loss k := by
  let p := weight (fresh (k := k) μ z L.done)
  have hp : Prob p := fresh_prob h.pos k z _
  choose d hd' hs using h.degree_sum z L.done
  have ht := hasSum_sum (s := L.seen) fun v _ ↦ hs v
  have hm : (∑ v ∈ L.seen, d v) ≤ (b : ℝ) * loss k := by
    refine (sum_le_sum (s := L.seen) (fun v _ ↦ hd' v)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (loss_pos _).le
  let g (x : Cloud (RandomClause n k)) := f (L.form + bag x.2)
  have hg : Pay g := fun _ ↦ hf _
  have hh := hp.total.mul_right a
  rw [one_mul] at hh
  refine (hasSum_le ?_ hh ((hp.summable hg).hasSum.add ht)).trans (add_le_add le_rfl hm)
  intro x
  let q (v : Fin n) := p x * exp ((degree (bag x.2) v : ℝ) - (k : ℝ) ^ 4)
  have hq (v) : 0 ≤ q v := mul_nonneg (hp.pos x) (exp_pos _).le
  change p x * a ≤ p x * g x + ∑ v ∈ L.seen, q v
  by_cases hz : p x = 0
  · rw [hz, zero_mul, zero_mul, zero_add]
    exact sum_nonneg fun _ _ ↦ hq _
  by_cases hD : ∀ v ∈ L.seen, degree (bag x.2) v < k ^ 4
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (hd _ (outside_of_mass hz) hD) (hp.pos x)) (sum_nonneg fun _ _ ↦ hq _)
  push Not at hD
  obtain ⟨v, hv, hdeg⟩ := hD
  have he : (k : ℝ) ^ 4 ≤ degree (bag x.2) v := by exact_mod_cast hdeg
  refine le_add_of_nonneg_of_le (mul_nonneg (hp.pos x) (hg x).1) ?_
  exact le_trans (mul_le_mul_of_nonneg_left
    (ha.trans (one_le_exp_iff.mpr (sub_nonneg.mpr he))) (hp.pos x))
    (single_le_sum (f := q) (fun _ _ ↦ hq _) hv)

end

end

end Papers.arxiv_2611_05981.Neighborhood
