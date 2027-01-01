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

public import Papers.arxiv_2611_05981.WitnessPair
public import Papers.arxiv_2611_05981.ObstructionSeries

/-!
# The exponential moment for exceptional incidences
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}

/-- One exceptional clause with all true variables in W. -/
@[expose] def Heavy (x : Assignment n) (W : Finset (Fin n)) (c : RandomClause n k) :=
  sat (drawClause c) x ⊆ W ∧ 3 ≤ ((drawClause c).vars ∩ W).card

instance (x : Assignment n) (W : Finset (Fin n)) (c : RandomClause n k) :
    Decidable (Heavy x W c) := by
  unfold Heavy
  infer_instance

/-- Unnormalized tilted weight of one exceptional occurrence. -/
@[expose] def extra (x : Assignment n) (W : Finset (Fin n)) (T : ℝ) (c : RandomClause n k) :=
  if Heavy x W c then exp (2 * T * ((drawClause c).vars ∩ W).card) else 0

theorem extra_nonneg (x : Assignment n) (W : Finset (Fin n)) (T : ℝ) (c : RandomClause n k) :
    0 ≤ extra x W T c := ite_nonneg (exp_pos _).le le_rfl

theorem patterns (s : Scope n k) (x : Assignment n) (W : Finset (Fin n)) :
    #{b : ↥s.val → Bool | Heavy x W (k := k) ⟨s, b⟩} ≤ 2 ^ (s.val ∩ W).card := by
  rw [← card_powerset]
  let g (b : ↥s.val → Bool) := sat (drawClause (k := k) ⟨s, b⟩) x
  refine card_le_card_of_injOn g ?_ ?_
  · intro b hb
    exact mem_powerset.mpr (subset_inter (fun _ h ↦ (mem_sat.mp h).1)
      (mem_filter.mp hb).2.1)
  · intro b _ b' _ he
    have hi : (⟨s, b⟩ : RandomClause n k) = ⟨s, b'⟩ :=
      (Neighborhood.signAt_sat x ⟨s, b⟩).symm.trans
        ((congrArg (Neighborhood.signAt x s) he).trans (Neighborhood.signAt_sat x ⟨s, b'⟩))
    exact eq_of_heq (Sigma.mk.inj hi).2

/-- Scope contribution, starting at three intersections. -/
@[expose] def triple (W : Finset (Fin n)) (a : ℝ) (s : Finset (Fin n)) :=
  if 3 ≤ (s ∩ W).card then a ^ (s ∩ W).card else 0

theorem extra_scope (m : ℕ) (x : Assignment n) (W : Finset (Fin n))
    (T : ℝ) (s : Scope n k) :
    (∑ b, intensity m x (k := k) ⟨s, b⟩ * extra x W T (k := k) ⟨s, b⟩) ≤
      unitRate n k m * triple W (2 * exp (2 * T)) s.val := by
  have hi (c : RandomClause n k) : intensity m x c ≤ unitRate n k m := by
    rw [intensity]
    split
    · exact le_rfl
    · exact unit_nonneg ..
  refine le_trans (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
    (hi ⟨s, b⟩) (extra_nonneg ..)) ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (unit_nonneg ..)
  by_cases he : 3 ≤ (s.val ∩ W).card
  · simp only [extra, ← sum_filter, triple, ite_eq_left he]
    change (∑ _b ∈ _, exp (2 * T * (s.val ∩ W).card)) ≤ _
    rw [sum_const, nsmul_eq_mul, mul_comm (2 * T), exp_nat_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast patterns s x W) (by positivity)
  · have ht (b : ↥s.val → Bool) : ¬Heavy x W (k := k) ⟨s, b⟩ := fun h ↦ he h.2
    simp [extra, ht, triple, he]

end

end

end Papers.arxiv_2611_05981.Witness
