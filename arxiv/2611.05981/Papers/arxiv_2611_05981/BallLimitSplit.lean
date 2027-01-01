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

public import Papers.arxiv_2611_05981.BallLimitMarks

/-!
# Exact exposure of the degree and marks at a specified vertex
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {n d N : ℕ} {A B : Type} [Fintype A] [Fintype B]

/-- Reordering the partners separates the scope from the marks. -/
@[expose] def separation (n d : ℕ) : Ordered n d ≃ (Fin d ↪ Fin n) × Signs d :=
  Equiv.ofBijective (fun z ↦ (⟨order z, order_inj z⟩, pattern z)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ he ↦ ordered_inj n d (congrArg (fun z ↦ (z.1.toFun, z.2)) he), ?_⟩
    rw [card_order]
    simp only [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin])

theorem pattern_law (h : d ≤ n) (f : Signs d → ℝ) :
    E (ordered h) (fun z ↦ f (pattern z)) = E (literals d) f := by
  have he (z : Ordered n d) :
      (ordered h).wt z = (n.descFactorial d : ℝ)⁻¹ * (literals d).wt (pattern z) := by
    simp [ordered_wt, literals, pair, iid, CoreLaw.draw, fair_wt]
  have hp : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr h
  let g (z : (Fin d ↪ Fin n) × Signs d) := (literals d).wt z.2 * f z.2
  simp only [E, he, mul_assoc, ← mul_sum]
  change (n.descFactorial d : ℝ)⁻¹ * ∑ z, g (separation n d z) = _
  rw [(separation n d).sum_comp, Fintype.sum_prod_type]
  simp only [g, sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n.descFactorial d : ℝ) ≠ 0)]

/-- Ordered incident-clause law with the chosen marks. -/
@[expose] def spoke (P : Policy d) (h : d ≤ n) : CoreLaw.Dist (Ordered n d) where
  wt z := (ordered h).wt z * P.mass (ones (pattern z))
  pos z := mul_nonneg ((ordered h).pos _) (P.pos _)
  total := by
    refine (pattern_law h (fun s ↦ P.mass (ones s))).trans ?_
    simpa only [marks_wt, E] using (marks P).total

theorem spoke_pattern (P : Policy d) (h : d ≤ n) (f : Signs d → ℝ) :
    E (spoke P h) (fun z ↦ f (pattern z)) = E (marks P) f := by
  simpa only [E, spoke, marks_wt, mul_assoc] using
    pattern_law h (fun s ↦ P.mass (ones s) * f s)

theorem iid_map (p : CoreLaw.Dist A) (q : CoreLaw.Dist B) (J : A → B)
    (h : ∀ f : B → ℝ, E p (fun z ↦ f (J z)) = E q f) (N : ℕ) (g : (Fin N → B) → ℝ) :
    E (iid p N) (fun z ↦ g (J ∘ z)) = E (iid q N) g := by
  induction N with
  | zero =>
    have e (z : Fin 0 → B) : z = Fin.elim0 := Subsingleton.elim _ _
    simp only [e, E_const]
    exact (E_le (p := iid q 0) (f := g) (fun z _ ↦ le_of_eq (congrArg g (e z)))).antisymm' (by
      rw [← E_const (iid q 0) (g Fin.elim0)]
      exact E_mono fun z _ ↦ (congrArg g (e z)).symm.le)
  | succ N ih =>
    rw [E_iid_cons, E_iid_cons, E_pair, E_pair]
    have he (a : A) (x : Fin N → A) :
        J ∘ Fin.cons (α := fun _ ↦ A) a x =
          Fin.cons (α := fun _ ↦ B) (J a) (J ∘ x) := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [he]
    refine Eq.trans ?_ (h (fun b ↦ E (iid q N) (fun x ↦ g (Fin.cons b x))))
    exact E_congr fun a _ ↦ ih (fun x ↦ g (Fin.cons (J a) x))

theorem split_clause (P : Policy d) (v : Fin (n + 1)) (h : d + 1 ≤ n)
    (f : RandomClause (n + 1) (d + 1) → ℝ) :
    E (clause P (h.trans (Nat.le_succ _))) f =
      hit (n + 1) (d + 1) * E (spoke P (Nat.le_of_succ_le h))
        (fun z ↦ f (GraphLaw.join v z.2.1 z.2.2)) +
      (1 - hit (n + 1) (d + 1)) * E (clause P h) (f ∘ GraphLaw.lift v) := by
  rw [E_clause, split_uniform v h, E_clause]
  simp only [count_lift, Function.comp_def]
  congr 2
  have hh := Nat.le_of_succ_le h
  let g (z : Spoke n d) := P.mass (count (GraphLaw.join v z.1 z.2)) *
    f (GraphLaw.join v z.1 z.2)
  have he : E (pair fair (clauseLaw hh)) g = E (ordered hh) (fun z ↦ g z.2) := by
    simp only [ordered, E_pair, E_const]
  exact he.trans (by simp only [g, count_join, E, spoke, mul_assoc])

/-- Indexed independent draws after forgetting the arbitrary clause order. -/
@[expose] def formula (P : Policy d) (h : d + 1 ≤ n) (m : ℕ)
    (f : Instance n (d + 1) → ℝ) := E (iid (clause P h) m) (fun z ↦ f (bag z))

/-- Restore the root and its incident list after exposing the untouched formula. -/
@[expose] def attach (v : Fin (n + 1)) (x : Fin N → Ordered n d)
    (F : Instance n (d + 1)) :=
  promote v F + added v (Prod.snd ∘ x)

theorem split_formula (P : Policy d) (v : Fin (n + 1)) (h : d + 1 ≤ n) (m : ℕ)
    (f : Instance (n + 1) (d + 1) → ℝ) :
    formula P (h.trans (Nat.le_succ _)) m f =
      ∑ j ∈ range (m + 1), bin m (hit (n + 1) (d + 1)) j *
        E (iid (spoke P (Nat.le_of_succ_le h)) j) (fun x ↦
          formula P h (m - j) (fun F ↦ f (attach v x F))) := by
  rw [formula, split_sample _ (spoke P (Nat.le_of_succ_le h)) (clause P h)
    (fun z ↦ GraphLaw.join v z.2.1 z.2.2) (GraphLaw.lift v) _ (split_clause P v h)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [E_comm]
  simp only [formula, attach, promote, map_bag, added, Function.comp_def]

end

end

end Papers.arxiv_2611_05981.BallLimit
