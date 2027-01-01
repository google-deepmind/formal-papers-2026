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

public import Papers.other_five_squarings.Paper46CertifiedBoxes
public import Papers.other_five_squarings.Paper46Opt
public import Papers.other_five_squarings.Paper46Rays

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Degree 33 and four writes

The optimizer and the seventeen interpolation rays enclose the vertices
of both simplices. A quadratic cone certifies the two quantitative gaps.
-/

namespace Paper46CertifiedConclusion

open Polynomial Paper46Simplex Paper46Weights Paper46Bounds Paper46Witness
open Paper46Rows Paper46Closure Paper46Composition Paper46Factor Paper46Limits
open Paper46Origins Paper46CertifiedBoxes

noncomputable section

/-- All 108 base intervals follow from the contact equations and their certified ball. -/
theorem enclosures {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (Paper46Bridge.center Paper46Scalar.D Paper46Scalar.scaledCenter)
      (1 / (2 : ℝ) ^ 100))
    (hF : ∀ r : Paper46System.RowIdx, Paper46System.evalFReal (Paper46Bridge.unpack z) r = 0)
    {h : ℝ[X]} (hd : h.natDegree ≤ 16) (he : ∀ x, (oddPoly h).eval x = Paper46Rows.value z x) :
    BaseBounds (contact z) h := by
  intro k j
  cases j using Fin.cases with
  | zero =>
    simpa only [Paper46Origins.base, Fin.cons_zero] using Paper46Opt.optimizer hz hF hd he k
  | succ i =>
    simpa only [Paper46Origins.base, Fin.cons_succ] using Paper46Rays.ray_bounds hz k i

/-- The slope optimizer is unique. Its slope is separated by more than
9/200 from every admissible four-write limit. The uniform separation
also applies to limits which are not admissible. -/
theorem quantitative_gaps :
    ∃ (z : Fin 33 → ℝ) (h : ℝ[X]),
      z ∈ Metric.closedBall (Paper46Bridge.center Paper46Scalar.D Paper46Scalar.scaledCenter)
        (1 / (2 : ℝ) ^ 100) ∧
      (∀ r : Paper46System.RowIdx, Paper46System.evalFReal (Paper46Bridge.unpack z) r = 0) ∧
      (∀ x, (oddPoly h).eval x = Paper46Rows.value z x) ∧ admissible h ∧
      (∀ p : ℝ[X], admissible p → p.eval 0 ≤ h.eval 0 ∧ (p.eval 0 = h.eval 0 → p = h)) ∧
      (∀ g : ℝ[X], admissible g → coeffVec g ∈ closure (FourWriteCoeffs ExtendedWrite) →
        (derivative (oddPoly g)).eval 0 + 9 / 200 < (derivative (oddPoly h)).eval 0) ∧
      (∀ g : ℝ[X], g.natDegree ≤ 16 → coeffVec g ∈ closure (FourWriteCoeffs ExtendedWrite) →
        100001 / 8000000 < uniformError h g) ∧
      1 / 80 < sInf (uniformError h '' {g : ℝ[X] | FourWrites ExtendedWrite g}) := by
  obtain ⟨z, h, hz, hF, he, ha, hopt⟩ := Paper46Defect.optimality
  obtain ⟨hm, hx⟩ := contact_geometry z hz
  have hb := enclosures hz hF ha.1 he
  have hc (i : Fin 17) : (oddPoly h).eval (contact z i) = target i :=
    (he _).trans (contact_of_zero z hF i)
  have ho (g : ℝ[X]) (hw : coeffVec g ∈ closure (FourWriteCoeffs ExtendedWrite)) :
      obstruction g = 0 :=
    (obstructionVec_coeffVec g).symm.trans (obstructionVec_vanishes_on_closure hw)
  refine ⟨z, h, hz, hF, he, ha, ?_, ?_, ?_, uniform_infimum hz ha.1 hb⟩
  · intro p hp
    rw [← slope_eq p, ← slope_eq h]
    exact hopt p hp
  · intro g hg hw
    exact slope_gap hm (fun i => (hx i).1) ha.1 hc hb hg.1
      (fun i => hg.2 (contact z i) ⟨(hx i).1.le, (hx i).2⟩) (ho g hw)
  · intro g hg hw
    exact uniform_gap hz ha.1 hb hg (ho g hw)

end
end Paper46CertifiedConclusion

end

end Papers.other_five_squarings
