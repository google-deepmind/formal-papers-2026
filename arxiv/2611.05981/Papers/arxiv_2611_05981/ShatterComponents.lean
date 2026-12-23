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

public import Papers.arxiv_2611_05981.ShatterTransfer

/-!
# From a bound on exceptional solutions to confinement of every component
-/

namespace Papers.arxiv_2611_05981.Shatter

public section

noncomputable section

open Finset Real CoreLaw

variable {n k m j q r l h : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N η α u ξ T ρ : ℝ}

open AuxiliaryCore Filter
open scoped Topology
open ForcingDrift
variable {i s : ℕ}
open Planted
variable {a b δ ζ : ℝ}

open Witness (energyCap)

/-- Satisfiability and the mass bound for the solutions in every component of
the low-energy graph. The reference point z may be any assignment. -/
@[expose] def Confined (F : Formula n m) (D h : ℕ) (b : ℝ) :=
  (solutions F univ).Nonempty ∧ ∀ z : Assignment n,
    ((region F D h z).card : ℝ) ≤ b * (solutions F univ).card

theorem Confined.shattered {F : Formula n m} {D : ℕ} (hc : Confined F D h b) (hd : 1 ≤ D) :
    Shattered F D h b :=
  shattered_of_region_bound hd hc.1 (fun z _ ↦ hc.2 z)

/-- The incidence condition on the low-density prefix. -/
@[expose] def incidence (hl : prefixCount k n ≤ m) (ε κ : ℝ) (d : FormulaDraw n k m) :=
  SparseIncidence (drawFormula (takeDraw hl d)) k (stepSize k n) ε κ (expectedUnforced k n)

theorem confined_of_share (hk : Large k) (hn : k ≤ n) (hl : prefixCount k n ≤ m)
    (he : 0 < ε) (he' : ε < 6 / 7) (hc : 0 < κ) (hs : 2 / ε ≤ expectedUnforced k n)
    (hd : (stepSize k n : ℝ) ≤ ε * expectedUnforced k n / 2)
    (d : FormulaDraw n k m) (hz : (drawSolutions d).Nonempty)
    (hz' : exp (n / (2 * log k)) ≤ (drawSolutions d).card)
    (hb : share (marked hl ε κ) d ≤ target k n η) (hi : incidence hl ε κ d) :
    Confined (drawFormula d) (stepSize k n) (energyCap k n) (target k n η) := by
  classical
  let B := (drawSolutions d).filter (marked hl ε κ d)
  have hB : (B.card : ℝ) ≤ target k n η * (drawSolutions d).card :=
    (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hz))).mp hb
  refine ⟨hz, fun z ↦ region_bound_of_exceptions (F := drawFormula d)
    (bad := B) hB (sphere_target hk hn η hz') ?_ z⟩
  intro x hx hxb y hy
  have hgood : ¬marked hl ε κ d x := fun hh ↦
    hxb (mem_filter.mpr ⟨mem_solutions.mpr hx, hh⟩)
  have hw (i) : (drawFormula (takeDraw hl d) i).vars.card = k :=
    (mem_powersetCard.mp ((takeDraw hl d i).1.property)).2
  have hnw := not_not.mp (not_or.mp hgood).1
  have hex := not_not.mp (not_or.mp hgood).2
  exact Nat.le_floor (component_in_ball (included hl d) hx hw he he' hc hs hd hi hnw hex
    (mem_region.mp hy).2).le

open scoped Classical in
theorem remove_exception (hn : k ≤ n) (G I J : FormulaDraw n k m → Prop)
    (heq : ∀ d, J d ↔ (I d → G d)) :
    (∑ d with J d, drawMass hn d) + (∑ d with I d, drawMass hn d) ≤
      (∑ d with G d, drawMass hn d) + 1 := by
  rw [← sum_drawMass (m := m) hn, sum_filter, sum_filter, sum_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun d _ ↦ ?_
  have hh := drawMass_pos hn d
  by_cases he : I d <;> by_cases hg : G d <;> simp [heq, he, hg, hh.le]

open scoped Classical in
theorem finite_components (hk : Large k) (hn : k ≤ n) (hl : prefixCount k n ≤ m)
    (he : 0 < ε) (he' : ε < 6 / 7) (hc : 0 < κ) (hs : 2 / ε ≤ expectedUnforced k n)
    (hd : (stepSize k n : ℝ) ≤ ε * expectedUnforced k n / 2)
    (hi : 1 - a ≤ ∑ d with incidence hl ε κ d, drawMass hn d)
    (hz : 1 - 1 / (2 * (n : ℝ)) ≤ ∑ d : FormulaDraw n k m with CountCut d, drawMass hn d)
    (hz' : exp (n / (2 * log k)) ≤
      (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) / cutoffFactor n k m)
    (hb : Obstruction.cutMass hn (marked hl ε κ) / target k n η ≤ target k n η)
    (ha : a + target k n η ≤ 1 / (2 * n)) :
    1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
      Confined (drawFormula d) (stepSize k n) (energyCap k n) (target k n η), drawMass hn d := by
  let G (d : FormulaDraw n k m) :=
    Confined (drawFormula d) (stepSize k n) (energyCap k n) (target k n η)
  let I := incidence hl ε κ
  have hk' : 0 < k := by have := hk.hk; omega
  have hn' := hk'.trans_le hn
  have hh := count_compare hn (marked hl ε κ) (fun d ↦ I d → G d) (exp_pos (-decay k η * n))
    (fun d hZ ↦ confined_of_share hk hn hl he he' hc hs hd d (hZ.nonempty hk')
      (hz'.trans ((div_le_iff₀ (cutoffFactor_pos hn')).mpr (hZ.trans_eq (mul_comm _ _)))))
  have hu := remove_exception hn G I (fun d ↦ I d → G d) (fun _ ↦ Iff.rfl)
  change 1 - 1 / (n : ℝ) ≤ ∑ d with G d, drawMass hn d
  change 1 - a ≤ ∑ d with I d, drawMass hn d at hi
  unfold target at hb ha
  have h₁ := add_le_add (hz.trans (hh.trans (add_le_add le_rfl hb))) hi
  rw [add_right_comm] at h₁
  have h₂ := h₁.trans (add_le_add hu le_rfl)
  rw [show 1 - 1 / (n : ℝ) = 1 - 1 / (2 * (n : ℝ)) - 1 / (2 * n) by ring]
  linarith only [h₂, ha]

theorem eventual_quarter {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, exp (-a * n) ≤ 1 / (4 * (n : ℝ)) := by
  filter_upwards [absorb 4 (by norm_num) 1 ha, eventually_gt_atTop 0] with n he hn
  rw [pow_one, neg_zero, zero_mul, exp_zero] at he
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith : 4 * (n : ℝ) ≤ 4 * (n + 1))
    (exp_pos _).le).trans he

theorem eventual_errors (hk : Large k) (hη : 0 < η) (he : 0 < ε) (hc : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,
      exp (-(ε * κ / 256) * n / (k : ℝ) ^ 2) + target k n η ≤ 1 / (2 * n) := by
  have hp := hk.kpos
  filter_upwards [eventual_quarter (decay_pos hk hη), eventual_quarter
    (by positivity : 0 < ε * κ / 256 / (k : ℝ) ^ 2)] with n hu hv
  rw [target, show -(ε * κ / 256) * n / (k : ℝ) ^ 2 =
    -(ε * κ / 256 / (k : ℝ) ^ 2) * n by ring]
  exact (add_le_add hv hu).trans_eq (by ring)

end

end

end Papers.arxiv_2611_05981.Shatter
