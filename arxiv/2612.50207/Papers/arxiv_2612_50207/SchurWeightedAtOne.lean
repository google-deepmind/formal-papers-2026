/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurWeightedDysonBoundary
public import Papers.arxiv_2612_50207.EndpointExteriorTargets
public import Papers.arxiv_2612_50207.EffectiveTraceContinuation
import Mathlib.Tactic

/-! # The weighted resolvent at the exterior level one -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The expression for the weighted resolvent in the two marginal traces. It only uses
the Dyson matrix and stays defined when its coefficient matrix is singular at one. -/
noncomputable def dysonWeightedTrace (t u v : ℝ) : Two :=
  let D := diagonal ![u,v]
  (-D) + D * dysonTraceMatrix t u v * D

/-- The formula in the marginal traces satisfies the Schur identity even at one. -/
theorem dysonWeightedTrace_forward {t u v : ℝ} (hD : dysonDenom t u v ≠ 0) :
    dysonTraceMatrix t u v = dysonCoefficient t +
      dysonCoefficient t * dysonWeightedTrace t u v * dysonCoefficient t := by
  let E := dysonCoefficient t
  let D := diagonal ![u,v]
  let A : Two := 1 + D*E
  let F := E*A⁻¹
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr ((det_dysonDenominator t u v) ▸ hD)
  have hr : F + F*D*E = E := calc
    _ = E*(A⁻¹*A) := by dsimp only [F,A]; noncomm_ring
    _ = E := by rw [nonsing_inv_mul _ ha,Matrix.mul_one]
  have hl : F + E*D*F = E := calc
    _ = E*(A*A⁻¹) := by dsimp only [F,A]; noncomm_ring
    _ = E := by rw [mul_nonsing_inv _ ha,Matrix.mul_one]
  change F = E+E*(-D + D*F*D)*E
  symm
  calc
    _ = E-E*D*(E-F*D*E) := by noncomm_ring
    _ = E-E*D*F := by rw [sub_eq_iff_eq_add.mpr hr.symm]
    _ = F := sub_eq_iff_eq_add.mpr hl.symm

/-- The weighted trace is uniquely determined at all nonsingular exterior levels. -/
theorem weightedTrace_eq_dysonWeightedTrace {t u v : ℝ} {G : Two}
    (ht : t^2 ≠ 1) (hD : dysonDenom t u v ≠ 0)
    (h : dysonTraceMatrix t u v = dysonCoefficient t + dysonCoefficient t * G * dysonCoefficient t) :
    G = dysonWeightedTrace t u v :=
  (weightedTrace_eq_explicit ht h).trans
    (weightedTrace_eq_explicit ht (dysonWeightedTrace_forward hD)).symm

/-- Right continuity identifies the weighted trace at one from nearby exterior levels.
The same marginal-trace formula then holds on the entire exterior interval. -/
theorem weightedTrace_eq_dysonWeightedTrace_exterior {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (G : ℝ → Two)
    (hG : Tendsto G (𝓝[>] 1) (𝓝 (G 1)))
    (hforward : ∀ t > (candidateEdgeValues g k (x,y)).1, let z := exteriorTracePair g k x y t
      dysonTraceMatrix t z.1 z.2 = dysonCoefficient t +
        dysonCoefficient t * G t * dysonCoefficient t)
    {t : ℝ} (ht : (candidateEdgeValues g k (x,y)).1 < t) :
    let z := exteriorTracePair g k x y t
    G t = dysonWeightedTrace t z.1 z.2 := by
  let e := (candidateEdgeValues g k (x,y)).1
  let z := exteriorTracePair g k x y
  let D := fun s ↦ diagonal ![(z s).1,(z s).2]
  let F := fun s ↦ dysonTraceMatrix s (z s).1 (z s).2
  let H := fun s ↦ dysonWeightedTrace s (z s).1 (z s).2
  have hregular (s : ℝ) (hs : e < s) (hs₁ : s ≠ 1) : G s = H s := by
    have hpos := (candidateEdgeValues_spec (p := (x,y)) hg hk hx hy).1.1.trans hs
    have hsq : s^2 ≠ 1 := by
      intro h
      rcases mul_self_eq_one_iff.mp (by simpa only [sq] using h) with h | h
      · exact hs₁ h
      · linarith only [h,hpos]
    exact weightedTrace_eq_dysonWeightedTrace hsq
      (exteriorTracePair_dyson_spec hg hk hx hy hs).2.2.2.2 (hforward s hs)
  change G t = H t
  by_cases h : t = 1
  · subst t
    have hz := exteriorTracePair_continuousAt_one hg hk hx hy
    have hD : ContinuousAt D 1 := by
      apply continuousAt_pi.mpr
      intro i
      apply continuousAt_pi.mpr
      intro j
      fin_cases i <;> fin_cases j <;> first | exact hz.fst | exact hz.snd | exact continuousAt_const
    have hF : ContinuousAt F 1 := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      exteriorDysonTrace_entry_continuousAt_one hg hk hx hy i j
    have hH : ContinuousAt H 1 := hD.neg.add ((hD.mul hF).mul hD)
    apply tendsto_nhds_unique hG
    apply (hH.continuousWithinAt (s := Ioi 1)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact (hregular s (ht.trans hs) hs.ne').symm
  · exact hregular t ht h

end Papers.arxiv_2612_50207.SphericalDesign
