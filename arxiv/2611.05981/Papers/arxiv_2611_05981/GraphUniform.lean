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

public import Papers.arxiv_2611_05981.GraphBinomial

/-!
# Uniform clauses and conditioning on the degree of a variable
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n d k m : ℕ}

/-- The uniform law with an explicit cardinality premise. -/
@[expose] def flat (A : Type) [Fintype A] (h : 0 < Fintype.card A) : CoreLaw.Dist A where
  wt _ := (Fintype.card A : ℝ)⁻¹
  pos _ := by positivity
  total := by simp [h.ne']

theorem flat_mean (h : 0 < Fintype.card A) (f : A → ℝ) :
    E (flat A h) f = (∑ a, f a) / Fintype.card A := by
  rw [E, flat]
  simp only [← mul_sum, div_eq_inv_mul]

theorem flat_pair (h : 0 < Fintype.card (A × B)) (ha : 0 < Fintype.card A)
    (hb : 0 < Fintype.card B) :
    flat (A × B) h = pair (flat A ha) (flat B hb) := by
  simp only [flat, pair, Fintype.card_prod, Nat.cast_mul, mul_inv]

theorem flat_sum (e : A ⊕ B ≃ C) (ha : 0 < Fintype.card A) (hb : 0 < Fintype.card B)
    (hc : 0 < Fintype.card C) (f : C → ℝ) :
    E (flat C hc) f =
      (Fintype.card B / (Fintype.card C : ℝ)) * E (flat B hb) (fun x ↦ f (e (.inr x))) +
      (1 - Fintype.card B / (Fintype.card C : ℝ)) * E (flat A ha) (fun x ↦ f (e (.inl x))) := by
  rw [flat_mean, flat_mean, flat_mean, ← Equiv.sum_comp e f, Fintype.sum_sum_type]
  have he : (Fintype.card C : ℝ) = Fintype.card A + (Fintype.card B : ℝ) := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Nat.cast_add]
  rw [he]
  field_simp
  ring

theorem clause_card_pos (hk : k ≤ n) : 0 < Fintype.card (RandomClause n k) := by
  rw [card_randomClause]
  exact Nat.mul_pos (Nat.choose_pos hk) (by positivity)

/-- Uniform simple signed clause. -/
@[expose] def clauseLaw (hk : k ≤ n) := flat _ (clause_card_pos hk)

/-- Uniform formula law of the paper, including repetitions of a clause. -/
@[expose] def formulaLaw (hk : k ≤ n) (m : ℕ) := iid (clauseLaw hk) m

theorem formula_wt (hk : k ≤ n) (x : FormulaDraw n k m) :
    (formulaLaw hk m).wt x = drawMass hk x := by
  simp [formulaLaw, iid, CoreLaw.draw, clauseLaw, flat, drawMass]

/-- Probability that the sampled clause meets a particular site. -/
@[expose] def hit (n k : ℕ) := (k : ℝ) / n

theorem split_uniform (v : Fin (n + 1)) (h : d + 1 ≤ n)
    (f : RandomClause (n + 1) (d + 1) → ℝ) :
    E (clauseLaw (h.trans (Nat.le_succ _))) f =
      hit (n + 1) (d + 1) * E (pair fair (clauseLaw (Nat.le_of_succ_le h)))
        (fun y ↦ f (join v y.1 y.2)) +
      (1 - hit (n + 1) (d + 1)) * E (clauseLaw h) (f ∘ lift v) := by
  have hd := clause_card_pos (Nat.le_of_succ_le h)
  have hh := clause_card_pos (h.trans (Nat.le_succ _))
  have hp : 0 < Fintype.card (Bool × RandomClause n d) := by
    rw [Fintype.card_prod, Fintype.card_bool]
    exact Nat.mul_pos (by decide) hd
  have he : Fintype.card (Bool × RandomClause n d) /
      (Fintype.card (RandomClause (n + 1) (d + 1)) : ℝ) = hit (n + 1) (d + 1) := by
    rw [hit, div_eq_div_iff (by positivity) (by positivity), mul_comm]
    exact_mod_cast incident_card n d
  have hb : flat Bool (by decide) = fair := by
    have ht : (fun _ : Bool ↦ (Fintype.card Bool : ℝ)⁻¹) = signed (1 / 2) := by
      funext b; cases b <;> norm_num [signed]
    simp only [flat, fair, bern, ht]
  have ht := flat_sum (splitClause v d) (clause_card_pos h) hp hh f
  rw [flat_pair hp (by decide) hd, hb, he] at ht
  exact ht

/-- Root falsifying bit and the residual signed subclause. -/
abbrev Spoke (n d : ℕ) := Bool × RandomClause n d

/-- Insert the incident clauses into the lifted formula. -/
@[expose] def restore {N : ℕ} (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Spoke n d) :=
  bag (lift v ∘ y) + bag ((fun z : Spoke n d ↦ join v z.1 z.2) ∘ x)

/-- Uniform formula conditioned on the degree of a site, in multiset form. -/
theorem split_formula (v : Fin (n + 1)) (h : d + 1 ≤ n) (m : ℕ)
    (f : Multiset (RandomClause (n + 1) (d + 1)) → ℝ) :
    E (formulaLaw (h.trans (Nat.le_succ _)) m) (fun x ↦ f (bag x)) =
      ∑ j ∈ range (m + 1), bin m (hit (n + 1) (d + 1)) j *
        E (formulaLaw h (m - j)) (fun y ↦
          E (iid (pair fair (clauseLaw (Nat.le_of_succ_le h))) j)
            (fun x ↦ f (restore v y x))) := by
  unfold restore formulaLaw
  exact split_sample (clauseLaw (h.trans (Nat.le_succ _)))
    (pair fair (clauseLaw (Nat.le_of_succ_le h))) (clauseLaw h)
    (fun x : Spoke n d ↦ join v x.1 x.2) (lift v) (hit (n + 1) (d + 1))
    (fun g ↦ split_uniform v h g) m f

end

end

end Papers.arxiv_2611_05981.GraphLaw
