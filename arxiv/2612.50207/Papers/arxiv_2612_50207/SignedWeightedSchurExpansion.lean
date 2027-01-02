/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AnalyticEdgeCoordinates
public import Papers.arxiv_2612_50207.FixedBandwidthSchur
import Mathlib.Tactic

/-! # The real exterior expansion of the weighted trace in the signed edge coordinate -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private theorem entry_mul_analytic {A B : ℝ → Two}
    (ha : ∀ i j, AnalyticAt ℝ (fun h ↦ A h i j) 0)
    (hb : ∀ i j, AnalyticAt ℝ (fun h ↦ B h i j) 0) (i j : Fin 2) :
    AnalyticAt ℝ (fun h ↦ (A h * B h) i j) 0 := by
  simpa only [Matrix.mul_apply,Fin.sum_univ_two] using
    ((ha i 0).fun_mul (hb 0 j)).fun_add ((ha i 1).fun_mul (hb 1 j))

private theorem entry_mul_deriv {A B : ℝ → Two} {a b : Two}
    (ha : ∀ i j, HasDerivAt (fun h ↦ A h i j) (a i j) 0)
    (hb : ∀ i j, HasDerivAt (fun h ↦ B h i j) (b i j) 0) (i j : Fin 2) :
    HasDerivAt (fun h ↦ (A h * B h) i j) ((a * B 0 + A 0 * b) i j) 0 := by
  convert ((ha i 0).fun_mul (hb 0 j)).fun_add ((ha i 1).fun_mul (hb 1 j)) using 1
  · simp [Matrix.mul_apply,Fin.sum_univ_two]
  · simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
    ring

private theorem inverse_coefficient_entry {e : ℝ} (he : e^2 ≠ 1) (i j : Fin 2) :
    AnalyticAt ℝ (fun t ↦ (dysonCoefficient t)⁻¹ i j) e := by
  have hn : e*e-1 ≠ 0 := sub_ne_zero.mpr (by simpa only [sq] using he)
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,det_fin_two,adjugate_fin_two,dysonCoefficient]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := first | exact hn | nlinarith [he])

/-- The weighted exterior trace has an analytic quadratic remainder on the positive
signed coordinate. The first derivative comes entirely from the trace matrix, since
the spectral argument `e+h²` has derivative zero at the origin. -/
theorem weightedSchur_signed_real_expansion {g k : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (i j : Fin 2) :
    let e := (candidateEdgeValues g k z).1
    let T := (dysonCoefficient e)⁻¹
    let F := boundaryTraceMatrix g k z
    let G₀ := -T + T * F * T
    let B := T * boundaryTraceCoefficient g k z * T
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      let t := e+h^2
      let uv := exteriorTracePair g k z.1 z.2 t
      dysonWeightedTrace t uv.1 uv.2 i j = G₀ i j + h * B i j + h^2 * R h := by
  intro e T F G₀ B
  have hp : ({z} : Set (ℝ × ℝ)) ⊆ Ioi 0 ×ˢ Ioi 0 := singleton_subset_iff.mpr ⟨hx,hy⟩
  obtain ⟨U,H,X,Y,RF,RS,ch⟩ :=
    analytic_edge_coordinates_on_compact hg hk (ρ := 0) le_rfl zero_lt_one isCompact_singleton hp
  have hz := ch.neighborhood.2.1 (mem_singleton z)
  have hr := ch.radius_pos
  have zeroIn : (z,(0:ℝ)) ∈ U ×ˢ Icc (-H) H := ⟨hz,neg_nonpos.mpr hr.le,hr.le⟩
  have hR := (ch.expansions _ zeroIn).2.analytic_bulk_remainder
  have hrEntry (a b : Fin 2) : AnalyticAt ℝ (fun h : ℝ ↦ RF (z,h) a b) 0 :=
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hR a) b).fun_comp_of_eq (by fun_prop) rfl
  let L := boundaryTraceCoefficient g k z
  let P := fun h : ℝ ↦ F + h • L + h^2 • RF (z,h)
  let t := fun h : ℝ ↦ e+h^2
  let N := fun h ↦ (dysonCoefficient (t h))⁻¹
  have eSpec : e ∈ Ioo 0 1 := (candidateEdgeValues_spec (p := z) hg hk hx hy).1
  have he : e^2 ≠ 1 := by
    intro eq
    rcases mul_self_eq_one_iff.mp (by simpa only [sq] using eq) with h | h <;>
      linarith only [h,eSpec.1,eSpec.2]
  have t0 : t 0 = e := by simp [t]
  have N0 : N 0 = T := by simp only [N,t0,T]
  have P0 : P 0 = F := by simp [P]
  have at' : AnalyticAt ℝ t 0 := by dsimp only [t]; fun_prop
  have dt : HasDerivAt t 0 0 := by
    simpa [t] using ((hasDerivAt_id (0:ℝ)).fun_pow 2).const_add e
  have an (a b : Fin 2) : AnalyticAt ℝ (fun h ↦ N h a b) 0 :=
    (inverse_coefficient_entry he a b).fun_comp_of_eq at' t0
  have dn (a b : Fin 2) : HasDerivAt (fun h ↦ N h a b) ((0:Two) a b) 0 := by
    simpa only [N, Function.comp_def, mul_zero, Matrix.zero_apply] using
      ((inverse_coefficient_entry he a b).differentiableAt.hasDerivAt.comp_of_eq 0 dt t0.symm)
  have ap (a b : Fin 2) : AnalyticAt ℝ (fun h ↦ P h a b) 0 := by
    change AnalyticAt ℝ (fun h ↦ F a b + h * L a b + h^2 * RF (z,h) a b) 0
    exact (analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)).fun_add
      ((analyticAt_id.fun_pow 2).fun_mul (hrEntry a b))
  have dp (a b : Fin 2) : HasDerivAt (fun h ↦ P h a b) (L a b) 0 := by
    change HasDerivAt (fun h ↦ F a b + h * L a b + h^2 * RF (z,h) a b) (L a b) 0
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (L a b)).const_add (F a b)).fun_add
      (((hasDerivAt_id (0:ℝ)).fun_pow 2).fun_mul (hrEntry a b).differentiableAt.hasDerivAt)
  let f := fun h ↦ (-N h + N h * P h * N h) i j
  have af : AnalyticAt ℝ f 0 :=
    (an i j).fun_neg.fun_add (entry_mul_analytic (entry_mul_analytic an ap) an i j)
  have df : HasDerivAt f (B i j) 0 := by
    simpa only [f,Matrix.add_apply,Matrix.neg_apply,B,L,N0,P0,Matrix.zero_apply,neg_zero,zero_add,zero_mul,mul_zero,
      add_zero] using (dn i j).fun_neg.fun_add (entry_mul_deriv (entry_mul_deriv dn dp) dn i j)
  have f0 : f 0 = G₀ i j := by simp only [f,N0,P0,G₀]
  obtain ⟨R,hR',htay⟩ := af.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨R,hR',?_⟩
  have near : ∀ᶠ h in 𝓝[>] (0:ℝ), h < H := (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  have reg : ∀ᶠ h in 𝓝[>] (0:ℝ), t h ^ 2 ≠ 1 :=
    ((at'.continuousAt.pow 2).eventually_ne (show t 0 ^ 2 ≠ 1 by rwa [t0])).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,near,reg,htay.filter_mono nhdsWithin_le_nhds]
    with h (hh : 0 < h) hH hreg hTaylor
  let uv := exteriorTracePair g k z.1 z.2 (t h)
  have Fh : dysonTraceMatrix (t h) uv.1 uv.2 = P h :=
    (signed_edge_eq_exterior 0 hg hk hx hy hh).2.1.symm.trans
      (ch.expansions (z,h) ⟨hz,(neg_nonpos.mpr hr.le).trans hh.le,hH.le⟩).2.bulk_eq
  have hd := (exteriorTracePair_dyson_spec hg hk hx hy
    (lt_add_of_pos_right e (sq_pos_of_pos hh))).2.2.2.2
  have hw := weightedTrace_eq_explicit hreg (dysonWeightedTrace_forward hd)
  change dysonWeightedTrace (t h) uv.1 uv.2 = -N h + N h * dysonTraceMatrix (t h) uv.1 uv.2 * N h at hw
  rw [Fh] at hw
  change dysonWeightedTrace (t h) uv.1 uv.2 i j = _
  rw [hw]
  change f h = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_succ,
    iteratedDeriv_zero, df.deriv, f0, smul_eq_mul] at hTaylor
  norm_num [Nat.factorial] at hTaylor
  linarith only [hTaylor]

end Papers.arxiv_2612_50207.SphericalDesign
