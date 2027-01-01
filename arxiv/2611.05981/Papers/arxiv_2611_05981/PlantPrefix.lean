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

public import Papers.arxiv_2611_05981.PlantList
public import Papers.arxiv_2611_05981.Shattering

/-!
# The law of a prefix of independent clauses
-/

namespace Papers.arxiv_2611_05981.Planted

public section

noncomputable section

open Finset Real CoreLaw

variable {n k m j q r l h : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N η α u ξ T ρ : ℝ}

open AuxiliaryCore Filter
open scoped Topology

open PoissonSupport Augmentation

/-- The first l entries of an indexed draw. -/
@[expose] def takeDraw {C : Type} (hl : l ≤ m) (a : Fin m → C) : Fin l → C :=
  fun i ↦ a (Fin.castLE hl i)

theorem included (hl : l ≤ m) (a : FormulaDraw n k m) :
    Included (drawFormula (takeDraw hl a)) (drawFormula a) :=
  ⟨Fin.castLEEmb hl, fun _ ↦ rfl⟩

theorem pr_eq {C : Type} [Fintype C] (p : CoreLaw.Dist C) (P : C → Prop) :
    p.pr P = ∑ a, p.wt a * hit P a := by
  classical
  simp only [CoreLaw.Dist.pr, sum_filter, hit, mul_ite, mul_one, mul_zero]

theorem take_pr {C : Type} [Fintype C] (p : CoreLaw.Dist C) (hl : l ≤ m)
    (P : (Fin l → C) → Prop) :
    (draw (fun _ : Fin m ↦ p)).pr (fun a ↦ P (takeDraw hl a)) =
      (draw (fun _ : Fin l ↦ p)).pr P := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [pr_eq, pr_eq, ← Equiv.sum_comp (Fin.appendEquiv (α := C) l r), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  have he (b : Fin r → C) : takeDraw hl (Fin.append a b) = a := by
    funext i
    change Fin.append a b (Fin.castAdd r i) = _
    simp
  have hw (b : Fin r → C) : (draw (fun _ : Fin (l + r) ↦ p)).wt (Fin.append a b) =
      (draw (fun _ : Fin l ↦ p)).wt a * (draw (fun _ : Fin r ↦ p)).wt b := by
    simp [draw, Fin.prod_univ_add]
  change (∑ b, (draw (fun _ : Fin (l + r) ↦ p)).wt (Fin.append a b) *
    hit (fun a ↦ P (takeDraw hl a)) (Fin.append a b)) = _
  have hh (b : Fin r → C) : hit (fun a ↦ P (takeDraw hl a)) (Fin.append a b) = hit P a :=
    by
      classical
      exact if_congr (show P (takeDraw hl (Fin.append a b)) ↔ P a by rw [he]) rfl rfl
  simp only [hw, hh, ← sum_mul, ← mul_sum, CoreLaw.Dist.total, mul_one]

open scoped Classical in
/-- Uniform law of the first l clauses of the ordinary model. -/
theorem plain_prefix (hn : k ≤ n) (hl : l ≤ m) (P : FormulaDraw n k l → Prop) :
    (∑ a : FormulaDraw n k m with P (takeDraw hl a), drawMass hn a) =
      ∑ a with P a, drawMass hn a := by
  let p : CoreLaw.Dist (RandomClause n k) :=
    ⟨clauseWeight hn, fun c ↦ (clauseWeight_pos hn c).le, sum_clauseWeight hn⟩
  simpa only [CoreLaw.Dist.pr, draw, p, prod_clauseWeight] using take_pr p hl P

theorem law_eq (hk : 0 < k) (hn : k ≤ n) (x : Assignment n) (P : FormulaDraw n k m → Prop) :
    (law hk hn x m).pr P =
      (∑ a with x ∈ drawSolutions a, drawMass hn a * hit P a) /
        (∑ a : FormulaDraw n k m with x ∈ drawSolutions a, drawMass hn a) := by
  have ht := tupleMass_one (m := m) hn (fun _ ↦ x)
  simp only [tupleMass, Fintype.mem_piFinset, Fin.forall_fin_one] at ht
  rw [pr_eq, ht, sum_filter, sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [law, draw, single, plantWeight, prod_div_distrib, prod_const, card_fin]
  split
  · next hi =>
      have hh : ∀ i, (sat (drawClause (a i)) x).Nonempty := by
        simpa only [drawSolutions, mem_solutions, Satisfies, mem_univ,
          forall_true_left, drawFormula] using hi
      simp only [hh, ite_true, prod_clauseWeight, div_mul_eq_mul_div]
  · next hi =>
      have hh : ¬∀ i, (sat (drawClause (a i)) x).Nonempty := by
        simpa only [drawSolutions, mem_solutions, Satisfies, mem_univ,
          forall_true_left, drawFormula] using hi
      obtain ⟨i, hi⟩ := not_forall.mp hh
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_div, zero_mul]

/-- Transfer a planted failure estimate on an initial segment to the
expected share of bad solutions of the whole instance, on the count event. -/
theorem prefix_transfer (hk : 0 < k) (hn : k ≤ n) (hl : l ≤ m)
    (P : FormulaDraw n k l → Assignment n → Prop) {a : ℝ}
    (hp : ∀ x, (law hk hn x l).pr (fun d ↦ P d x) ≤ a) :
    Obstruction.cutMass hn (fun d x ↦ P (takeDraw hl d) x) ≤ a * cutoffFactor n k m := by
  refine Obstruction.cutMass_transfer hk hn _ (fun x ↦ ?_)
  have he : (law hk hn x m).pr (fun d ↦ P (takeDraw hl d) x) ≤ a :=
    (take_pr (single hk hn x) hl (fun d ↦ P d x)).trans_le (hp x)
  rw [law_eq] at he
  exact he

end

end

end Papers.arxiv_2611_05981.Planted
