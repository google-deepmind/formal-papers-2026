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

public import Papers.arxiv_2611_05981.TypicalConnectivity

/-!
# Joint mass of an indexed formula and a uniform solution
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

/-- The entire law of a uniform solution, with zero mass on unsatisfiable draws. -/
@[expose] def uniform (d : FormulaDraw n k m) (x : Assignment n) :=
  if x ∈ drawSolutions d then ((drawSolutions d).card : ℝ)⁻¹ else 0

theorem uniform_nonneg (d : FormulaDraw n k m) (x : Assignment n) : 0 ≤ uniform d x := by
  unfold uniform
  split <;> positivity

open scoped Classical in
/-- Joint mass restricted to the given formula-solution event. -/
@[expose] def term (P : FormulaDraw n k m → Assignment n → Prop) (d : FormulaDraw n k m)
    (x : Assignment n) : ℝ := if P d x then uniform d x else 0

/-- Unconditional expectation of the fraction of solutions with property P. -/
@[expose] def mass (h : k ≤ n) (P : FormulaDraw n k m → Assignment n → Prop) :=
  ∑ d, drawMass h d * ∑ x, term P d x

/-- The same expectation restricted to formulas satisfying the count cutoff. -/
@[expose] def cutMass (h : k ≤ n) (P : FormulaDraw n k m → Assignment n → Prop) :=
  mass h (fun d x ↦ CountCut d ∧ P d x)

variable {P Q R : FormulaDraw n k m → Assignment n → Prop}

theorem term_nonneg (P : FormulaDraw n k m → Assignment n → Prop)
    (d : FormulaDraw n k m) (x : Assignment n) : 0 ≤ term P d x :=
  by unfold term; split <;> [exact uniform_nonneg _ _; exact le_rfl]

open scoped Classical in
theorem term_sum (P : FormulaDraw n k m → Assignment n → Prop) (d : FormulaDraw n k m) :
    ∑ x, term P d x =
      ((drawSolutions d).filter (P d)).card / ((drawSolutions d).card : ℝ) := by
  simp only [term, uniform, ← ite_and, and_comm (a := P d _), ← sum_filter,
    filter_and, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [show drawSolutions d ∩ univ.filter (P d) = (drawSolutions d).filter (P d) by ext; simp]

open scoped Classical in
theorem mass_eq (h : k ≤ n) (P : FormulaDraw n k m → Assignment n → Prop) :
    mass h P = ∑ d, drawMass h d *
      (((drawSolutions d).filter (P d)).card / ((drawSolutions d).card : ℝ)) := by
  simp only [mass, term_sum]

open scoped Classical in
theorem cutMass_eq (h : k ≤ n) (P : FormulaDraw n k m → Assignment n → Prop) :
    cutMass h P = ∑ d with CountCut d, drawMass h d *
      (((drawSolutions d).filter (P d)).card / ((drawSolutions d).card : ℝ)) := by
  rw [cutMass, mass_eq, sum_filter]
  refine sum_congr rfl fun d _ ↦ ?_
  by_cases hc : CountCut d <;> simp [hc]

theorem mass_mono (h : k ≤ n) (he : ∀ d x, P d x → Q d x) : mass h P ≤ mass h Q := by
  classical
  rw [mass_eq, mass_eq]
  refine sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ (drawMass_pos h d).le
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card fun x hx ↦ mem_filter.mpr
      ⟨(mem_filter.mp hx).1, he d x (mem_filter.mp hx).2⟩)) (by positivity)

theorem mass_add (h : k ≤ n) (he : ∀ d x, P d x → Q d x ∨ R d x) :
    mass h P ≤ mass h Q + mass h R := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ ↦ ?_
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (drawMass_pos h d).le
  by_cases hp : P d x
  · rw [term, ite_eq_left hp]
    rcases he d x hp with hq | hr
    · exact le_add_of_le_of_nonneg (by rw [term, ite_eq_left hq]) (term_nonneg ..)
    · exact le_add_of_nonneg_of_le (term_nonneg ..) (by rw [term, ite_eq_left hr])
  · rw [term, ite_eq_right hp]
    exact add_nonneg (term_nonneg ..) (term_nonneg ..)

theorem mass_union {A : Type} (h : k ≤ n) (s : Finset A)
    (Q : A → FormulaDraw n k m → Assignment n → Prop)
    (he : ∀ d x, P d x → ∃ a ∈ s, Q a d x) :
    mass h P ≤ ∑ a ∈ s, mass h (Q a) := by
  unfold mass
  rw [sum_comm (s := s)]
  refine sum_le_sum fun d _ ↦ ?_
  rw [← mul_sum, sum_comm (s := s)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (drawMass_pos h d).le
  by_cases hp : P d x
  · obtain ⟨a, ha, hq⟩ := he d x hp
    exact le_trans (by rw [term, term, ite_eq_left hp, ite_eq_left hq])
      (single_le_sum (f := fun i ↦ term (Q i) d x) (fun _ _ ↦ term_nonneg ..) ha)
  · rw [term, ite_eq_right hp]
    exact sum_nonneg fun _ _ ↦ term_nonneg ..

theorem cutMass_mono (h : k ≤ n) (he : ∀ d x, P d x → Q d x) :
    cutMass h P ≤ cutMass h Q :=
  mass_mono h fun d x hp ↦ ⟨hp.1, he d x hp.2⟩

theorem cutMass_le (h : k ≤ n) (P : FormulaDraw n k m → Assignment n → Prop) :
    cutMass h P ≤ mass h P :=
  mass_mono h fun _ _ hp ↦ hp.2

theorem cutMass_union {A : Type} (h : k ≤ n) (s : Finset A)
    (Q : A → FormulaDraw n k m → Assignment n → Prop)
    (he : ∀ d x, P d x → ∃ a ∈ s, Q a d x) :
    cutMass h P ≤ ∑ a ∈ s, cutMass h (Q a) := by
  refine mass_union h s (fun a d x ↦ CountCut d ∧ Q a d x) ?_
  intro d x hp
  obtain ⟨a, ha, hq⟩ := he d x hp.2
  exact ⟨a, ha, hp.1, hq⟩

theorem cutMass_add (h : k ≤ n) (he : ∀ d x, P d x → Q d x ∨ R d x) :
    cutMass h P ≤ cutMass h Q + cutMass h R := by
  apply mass_add
  rintro d x ⟨hc, hp⟩
  exact (he d x hp).imp (fun hq ↦ ⟨hc, hq⟩) fun hr ↦ ⟨hc, hr⟩

end

end

end Papers.arxiv_2611_05981.Obstruction
