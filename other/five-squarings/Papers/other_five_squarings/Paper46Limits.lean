/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Gap

namespace Papers.other_five_squarings

@[expose] public section

/-!
# A slope gap for admissible limits of four writes

At the seventeen contacts the signed interpolation errors are all nonnegative.
Their sum is the slope deficit. Interpolating each coefficient of the difference
therefore gives a linear bound on the distance to the optimizer in coefficient
space, even for polynomials satisfying the range constraints only at the contacts.
-/

namespace Paper46Limits

open Polynomial Finset Paper46Rows Paper46Factor Paper46Composition Paper46Closure

noncomputable section

private theorem coeff_interpolate {y : Fin 17 → ℝ} (hy : StrictMono y)
    {p : ℝ[X]} (hp : p.natDegree ≤ 16) (k : ℕ) :
    p.coeff k = ∑ i, p.eval (y i) * (Lagrange.basis univ y i).coeff k := by
  have he := Lagrange.eq_interpolate hy.injective.injOn (degree_lt_nodes hp)
  refine (congrArg (fun q : ℝ[X] => q.coeff k) he).trans ?_
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  simp only [coeff_C_mul]

/-- Every coefficient of a polynomial is controlled by its value at zero if
all the terms of its interpolation formula at zero are nonnegative. The
constant depends only on the nodes and works for all seventeen coefficients. -/
theorem interpolation_stability {y : Fin 17 → ℝ} (hy : StrictMono y)
    (hp : ∀ i, 0 < y i) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℝ[X], p.natDegree ≤ 16 →
      (∀ i, 0 ≤ p.eval (y i) * (Lagrange.basis univ y i).eval 0) →
      ∀ k : Fin 17, |p.coeff k.val| ≤ K * p.eval 0 := by
  let w (i : Fin 17) := (Lagrange.basis univ y i).eval 0
  have hw (i : Fin 17) : w i ≠ 0 := by
    have hs : 0 < (-1 : ℝ) ^ i.val * w i := signed_basis_pos hy hp i
    exact right_ne_zero_of_mul hs.ne'
  let r (k i : Fin 17) := (Lagrange.basis univ y i).coeff k.val / w i
  let K := (∑ k, ∑ i, |r k i|) + 1
  have hn (k : Fin 17) : 0 ≤ ∑ i, |r k i| :=
    sum_nonneg fun _ _ => abs_nonneg _
  have hK (k i : Fin 17) : |r k i| ≤ K := by
    calc
      _ ≤ ∑ j, |r k j| :=
        single_le_sum (f := fun j => |r k j|) (fun _ _ => abs_nonneg _) (mem_univ i)
      _ ≤ ∑ l, ∑ j, |r l j| :=
        single_le_sum (f := fun l => ∑ j, |r l j|) (fun l _ => hn l) (mem_univ k)
      _ ≤ K := (lt_add_one _).le
  refine ⟨K, add_pos_of_nonneg_of_pos (sum_nonneg fun k _ => hn k) zero_lt_one, ?_⟩
  intro p hd hsign k
  rw [coeff_interpolate hy hd, interpolate_origin hy p hd, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have he : p.eval (y i) * (Lagrange.basis univ y i).coeff k.val =
      r k i * (p.eval (y i) * w i) := by
    rw [mul_left_comm (r k i), show r k i * w i =
      (Lagrange.basis univ y i).coeff k.val from div_mul_cancel₀ _ (hw i)]
  rw [he, abs_mul, abs_of_nonneg (hsign i)]
  exact mul_le_mul_of_nonneg_right (hK k i) (hsign i)

/-- A degree-16 competitor need only respect the range at the seventeen
contacts for its slope deficit to bound its distance from the maximizer. -/
theorem contact_slope_stability {x : Fin 17 → ℝ} (hm : StrictMono x)
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1) {h : ℝ[X]} (hd : h.natDegree ≤ 16)
    (hc : ∀ i, (oddPoly h).eval (x i) = target i) :
    ∃ K : ℝ, 0 < K ∧ ∀ g : ℝ[X], g.natDegree ≤ 16 →
      (∀ i, (oddPoly g).eval (x i) ∈ Set.Icc (0 : ℝ) 1) →
      dist (coeffVec g) (coeffVec h) ≤
        K * ((derivative (oddPoly h)).eval 0 - (derivative (oddPoly g)).eval 0) := by
  let y (i : Fin 17) := x i ^ 2
  have hy : StrictMono y := fun i j hij =>
    (sq_lt_sq₀ (hx i).1.le (hx j).1.le).mpr (hm hij)
  have hp : ∀ i, 0 < y i := fun i => sq_pos_of_pos (hx i).1
  obtain ⟨K, hK, hbound⟩ := interpolation_stability hy hp
  refine ⟨K, hK, ?_⟩
  intro g hg hrange
  have hdif : (h - g).natDegree ≤ 16 :=
    (natDegree_sub_le _ _).trans (max_le hd hg)
  have hsign (i : Fin 17) : 0 ≤ (h - g).eval (y i) * (Lagrange.basis univ y i).eval 0 := by
    have hgi := hrange i
    have hhi := hc i
    rw [oddPoly_eval] at hgi hhi
    rw [eval_sub, sub_mul, sub_nonneg]
    exact term_le i (hx i).1 (signed_basis_pos hy hp i) hgi hhi
  rw [slope_eq, slope_eq, ← eval_sub, dist_pi_le_iff']
  intro k
  rw [Real.dist_eq, abs_sub_comm]
  change |h.coeff k.val - g.coeff k.val| ≤ _
  rw [← coeff_sub]
  exact hbound _ hdif hsign k

/-- A positive obstruction gives a common slope gap on the whole zero locus.
The competitor may violate the range constraints between contact points. -/
theorem contact_gap_of_obstruction_pos {x : Fin 17 → ℝ} (hm : StrictMono x)
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1) {h : ℝ[X]} (hd : h.natDegree ≤ 16)
    (hc : ∀ i, (oddPoly h).eval (x i) = target i) (hpos : 0 < obstruction h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : ℝ[X], g.natDegree ≤ 16 →
      (∀ i, (oddPoly g).eval (x i) ∈ Set.Icc (0 : ℝ) 1) → obstruction g = 0 →
      (derivative (oddPoly g)).eval 0 + ε ≤ (derivative (oddPoly h)).eval 0 := by
  obtain ⟨K, hK, hbound⟩ := contact_slope_stability hm hx hd hc
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuous_iff.mp continuous_obstructionVec (coeffVec h) (obstruction h) hpos
  refine ⟨δ / K, div_pos hδ hK, ?_⟩
  intro g hg hrange hzero
  have hsep : δ ≤ dist (coeffVec g) (coeffVec h) := by
    refine le_of_not_gt fun hlt => ?_
    have hbad := hcont (coeffVec g) hlt
    rw [Real.dist_eq, obstructionVec_coeffVec, obstructionVec_coeffVec, hzero,
      zero_sub, abs_neg, abs_of_pos hpos] at hbad
    exact lt_irrefl _ hbad
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hK, mul_comm _ K]
  exact hsep.trans (hbound g hg hrange)

/-- Uniform error on the closed unit interval. -/
def uniformError (h g : ℝ[X]) : ℝ :=
  sSup ((fun x => |(oddPoly g).eval x - (oddPoly h).eval x|) '' Set.Icc (0 : ℝ) 1)

private theorem zero_four_writes : FourWrites ExtendedWrite 0 := by
  have hw (u v : ℝ[X]) : PolarWrite u v 0 u :=
    ⟨Or.inl rfl, 0, 0, 0, u, Or.inl rfl, by simp⟩
  exact extended_four_of_polar
    ⟨0, 0, X, 0, 0, 0, 0, 0, by simp, hw X 0, hw 0 X, hw 0 0, hw 0 0⟩

/-- The infimum is taken over all four-write circuits, without a range constraint. -/
theorem uniformError_inf_pos {h : ℝ[X]} (hd : h.natDegree ≤ 16)
    (hpos : 0 < obstruction h) :
    0 < sInf (uniformError h '' {g : ℝ[X] | FourWrites ExtendedWrite g}) := by
  obtain ⟨ε, hε, hsep⟩ := uniform_separation_of_obstruction_pos hd hpos
  refine lt_of_lt_of_le hε (le_csInf ⟨_, 0, zero_four_writes, rfl⟩ ?_)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx, hxgap⟩ := hsep g hg
  have hcont : Continuous fun t => |(oddPoly g).eval t - (oddPoly h).eval t| :=
    ((oddPoly g).continuous.sub (oddPoly h).continuous).abs
  exact hxgap.trans (le_csSup (isCompact_Icc.bddAbove_image hcont.continuousOn)
    ⟨x, hx, rfl⟩)

private theorem certified_contacts :
    ∃ (h : ℝ[X]) (x : Fin 17 → ℝ), admissible h ∧ 0 < obstruction h ∧
      StrictMono x ∧ (∀ i, 0 < x i ∧ x i ≤ 1) ∧
      (∀ i, (oddPoly h).eval (x i) = target i) := by
  obtain ⟨z, h, c, hz, hF, he, ha, _, hc, hf, hQ, hQd, hΔ, _⟩ :=
    optimality_with_obstruction
  have hpos : 0 < obstruction h := by
    rw [hf, obstruction_monic_square hQ hQd c]
    exact mul_pos (mul_pos (by norm_num) (pow_pos hc 5)) hΔ
  obtain ⟨hm, hx⟩ := contact_geometry z hz
  exact ⟨h, contact z, ha, hpos, hm, hx, fun i => (he _).trans (contact_of_zero z hF i)⟩

private theorem obstruction_zero_of_limit {g : ℝ[X]}
    (hw : coeffVec g ∈ closure (FourWriteCoeffs ExtendedWrite)) :
    obstruction g = 0 :=
  (obstructionVec_coeffVec g).symm.trans (obstructionVec_vanishes_on_closure hw)

private theorem polar_closure_subset :
    closure (FourWriteCoeffs PolarWrite) ⊆ closure (FourWriteCoeffs ExtendedWrite) := by
  apply closure_mono
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, extended_four_of_polar hg, rfl⟩

/-- The same positive gap applies to admissible outputs and all admissible
coefficient limits, including limits approached by inadmissible outputs.
It even applies to every admissible polynomial on the obstruction hypersurface.
The optimizer and the uniform error bound refer to the same polynomial. -/
theorem uniform_slope_gap_on_closure :
    ∃ (h : ℝ[X]) (ε : ℝ), admissible h ∧ 0 < ε ∧
      (∀ p : ℝ[X], admissible p → p.eval 0 ≤ h.eval 0 ∧ (p.eval 0 = h.eval 0 → p = h)) ∧
      (∀ g : ℝ[X], admissible g → obstruction g = 0 →
        (derivative (oddPoly g)).eval 0 + ε ≤ (derivative (oddPoly h)).eval 0) ∧
      (∀ g : ℝ[X], admissible g → FourWrites ExtendedWrite g →
        (derivative (oddPoly g)).eval 0 + ε ≤ (derivative (oddPoly h)).eval 0) ∧
      (∀ g : ℝ[X], admissible g → coeffVec g ∈ closure (FourWriteCoeffs ExtendedWrite) →
        (derivative (oddPoly g)).eval 0 + ε ≤ (derivative (oddPoly h)).eval 0) ∧
      (∀ g : ℝ[X], admissible g → coeffVec g ∈ closure (FourWriteCoeffs PolarWrite) →
        (derivative (oddPoly g)).eval 0 + ε ≤ (derivative (oddPoly h)).eval 0) ∧
      0 < sInf (uniformError h '' {g : ℝ[X] | FourWrites ExtendedWrite g}) := by
  obtain ⟨h, x, ha, hpos, hm, hx, hc⟩ := certified_contacts
  obtain ⟨ε, hε, hgap⟩ := contact_gap_of_obstruction_pos hm hx ha.1 hc hpos
  have hbound (g : ℝ[X]) (hg : admissible g) (hz₀ : obstruction g = 0) :
      (derivative (oddPoly g)).eval 0 + ε ≤ (derivative (oddPoly h)).eval 0 :=
    hgap g hg.1 (fun i => hg.2 (x i) ⟨(hx i).1.le, (hx i).2⟩) hz₀
  refine ⟨h, ε, ha, hε, ?_, hbound, ?_, ?_, ?_, uniformError_inf_pos ha.1 hpos⟩
  · intro p hp
    rw [← slope_eq p, ← slope_eq h]
    exact compare_slopes hm hx ha.1 hc p hp
  · exact fun g hg hw => hbound g hg (obstruction_vanishes_four_writes hw)
  · exact fun g hg hw => hbound g hg (obstruction_zero_of_limit hw)
  · exact fun g hg hw => hbound g hg (obstruction_zero_of_limit (polar_closure_subset hw))

end
end Paper46Limits

end

end Papers.other_five_squarings
