/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, A Sharp Rank Bound for the Matrix LASSO (29 December 2026).
Manuscript at paper/main.pdf in the following revision:
https://github.com/SamPetkov/matrix-lasso-rank/tree/b1409641268527b05988c5a1c278e4d99e47a3d0
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Adapted from the author's Apache-2.0 Lean proofs in the lean directory of
https://github.com/SamPetkov/matrix-lasso-rank at the same revision.
Changes cover module declarations, namespaces, public imports and line wrapping.
-/

public import Papers.other_matrix_lasso_rank.RipContact
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Continuation for noisy rectangular nuclear minimization

We put the operator norm topology on the unknown rectangular map. A rank-one
dual test bounds this norm uniformly on the minimizing graph. Compactness
then yields a continuous certificate even when the last metric is singular.
-/

namespace Papers.other_matrix_lasso_rank

@[expose] public section

namespace RipContinuation

open RipContact Set Filter
open scoped InnerProductSpace Topology

variable {V U ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι]

variable {e : ι → V} {lam ε : ℝ}

/-- Interpolate the metric with the identity. -/
noncomputable def path (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U))
    (t : (Set.Icc (0 : ℝ) 1)) : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U) :=
  (1 - t.val) • LinearMap.id + t.val • H

private lemma form {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)}
    (t : (Set.Icc (0 : ℝ) 1)) (A B : (V →ₗ[ℝ] U)) :
    RipContact.frobenius e (path H t A) B =
      (1 - t.val) * RipContact.frobenius e A B + t.val * RipContact.frobenius e (H A) B := by
  simp only [path, RipContact.frobenius, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply,
    inner_add_left, real_inner_smul_left, Finset.sum_add_distrib, Finset.mul_sum]

theorem symmetric {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)}
    (hs : ∀ A B : (V →ₗ[ℝ] U), RipContact.frobenius e (H A) B = RipContact.frobenius e (H B) A)
    (t : (Set.Icc (0 : ℝ) 1)) (A B : (V →ₗ[ℝ] U)) :
    RipContact.frobenius e (path H t A) B = RipContact.frobenius e (path H t B) A := by
  have hc : RipContact.frobenius e A B = RipContact.frobenius e B A := by
    unfold RipContact.frobenius
    exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  rw [form, form, hc, hs A B]

theorem positive {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)}
    (hp : ∀ A : (V →ₗ[ℝ] U), 0 ≤ RipContact.frobenius e (H A) A)
    (t : (Set.Icc (0 : ℝ) 1)) (A : (V →ₗ[ℝ] U)) :
    0 ≤ RipContact.frobenius e (path H t A) A := by
  have hn : 0 ≤ RipContact.frobenius e A A := by
    unfold RipContact.frobenius
    refine Finset.sum_nonneg fun i _ => ?_
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  rw [form]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hn)
    (mul_nonneg t.property.1 (hp A))

private lemma difference (e : ι → V) (A B : (V →ₗ[ℝ] U)) :
    nuclear e A ≤ nuclear e B + ∑ i, ‖e i‖ * ‖A (e i) - B (e i)‖ := by
  have hz : ∀ x, ‖(0 : (V →ₗ[ℝ] U)) x‖ ≤ ‖x‖ := by simp
  unfold nuclear
  refine csSup_le ⟨_, 0, hz, rfl⟩ ?_
  rintro t ⟨R, hR, rfl⟩
  have hf : RipContact.frobenius e R (A - B) ≤ ∑ i, ‖e i‖ * ‖A (e i) - B (e i)‖ := by
    unfold RipContact.frobenius
    refine Finset.sum_le_sum fun i _ => ?_
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hR (e i)) (norm_nonneg _))
  rw [frobenius_sub_right] at hf
  exact (sub_le_iff_le_add'.mp hf).trans (add_le_add (frobenius_le_nuclear e hR B) le_rfl)

theorem continuous_nuclear (e : ι → V) :
    Continuous (fun X : (V →L[ℝ] U) => nuclear e X.toLinearMap) := by
  apply continuous_iff_continuousAt.mpr
  intro X
  let d (A : (V →L[ℝ] U)) := ∑ i, ‖e i‖ * ‖A (e i) - X (e i)‖
  have hd : Continuous d := by
    unfold d
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (((ContinuousLinearMap.apply ℝ U (e i)).continuous.sub continuous_const).norm)
  have hz : d X = 0 := by simp [d]
  have ht := hd.tendsto X
  rw [hz] at ht
  let c := nuclear e X.toLinearMap
  have h₁ := (show Filter.Tendsto (fun _ : (V →L[ℝ] U) => c) (𝓝 X) (𝓝 c) from
    tendsto_const_nhds).sub ht
  have h₂ := (show Filter.Tendsto (fun _ : (V →L[ℝ] U) => c) (𝓝 X) (𝓝 c) from
    tendsto_const_nhds).add ht
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  change Tendsto (fun A : (V →L[ℝ] U) => nuclear e A.toLinearMap) (𝓝 X) (𝓝 c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
  · intro A
    have h := difference e X.toLinearMap A.toLinearMap
    change c - d A ≤ nuclear e A.toLinearMap
    rw [sub_le_iff_le_add]
    apply h.trans
    refine le_of_eq (congrArg (fun r : ℝ => nuclear e A.toLinearMap + r) ?_)
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun r : ℝ => ‖e i‖ * r) (norm_sub_rev (X (e i)) (A (e i)))
  · exact fun A => difference e A.toLinearMap X.toLinearMap

private lemma penalty_bound {E : (V →ₗ[ℝ] U)} (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hε : ε < 1) (hE : ∀ x, ‖E x‖ ≤ ε * ‖x‖) (X : (V →L[ℝ] U)) :
    (1 - ε) * ‖X‖ ≤ nuclear e X.toLinearMap - RipContact.frobenius e E X.toLinearMap := by
  let A := X.toLinearMap
  have hb := sub_pos.mpr hε
  have hc : ∀ x, ‖E x‖ ≤ ‖x‖ :=
    fun x => (hE x).trans (mul_le_of_le_one_left (norm_nonneg _) hε.le)
  rw [mul_comm, ← le_div_iff₀ hb]
  apply X.opNorm_le_bound (div_nonneg (sub_nonneg.mpr (frobenius_le_nuclear e hc A)) hb.le)
  intro x
  by_cases hx : X x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (frobenius_le_nuclear e hc A)) hb.le)
      (norm_nonneg _)
  have hn := norm_pos_iff.mpr hx
  have hx' : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  let a := ‖x‖ * ‖X x‖
  have ha : 0 < a := mul_pos (norm_pos_iff.mpr hx') hn
  let R := (innerₛₗ ℝ x).smulRight (X x)
  have hr (v : V) : ‖R v‖ ≤ a * ‖v‖ := by
    change ‖⟪x, v⟫_ℝ • X x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x v) hn.le).trans_eq
      (mul_right_comm _ _ _)
  have hR (v : V) : ‖(E + ((1 - ε) / a) • R) v‖ ≤ ‖v‖ := by
    rw [LinearMap.add_apply, LinearMap.smul_apply]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb ha)]
    refine (add_le_add (hE v) (mul_le_mul_of_nonneg_left (hr v) (div_pos hb ha).le)).trans ?_
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
    exact le_of_eq (by ring)
  have hf : RipContact.frobenius e R A = ‖X x‖ * ‖X x‖ := by
    calc
      _ = ⟪X x, A (∑ i, ⟪x, e i⟫_ℝ • e i)⟫_ℝ := by
        simp only [RipContact.frobenius, R, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
          map_sum, map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right]
      _ = _ := by rw [he x]; exact real_inner_self_eq_norm_mul_norm _
  have ht := frobenius_le_nuclear e hR A
  have hsplit (c : ℝ) : RipContact.frobenius e (E + c • R) A =
      RipContact.frobenius e E A + c * RipContact.frobenius e R A := by
    simp only [RipContact.frobenius, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
      real_inner_smul_left, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit, hf, ← le_sub_iff_add_le', div_mul_eq_mul_div₀, div_le_iff₀ ha] at ht
  rw [div_mul_eq_mul_div₀, le_div_iff₀ hb]
  apply le_of_mul_le_mul_right _ hn
  unfold a at ht
  change ‖X x‖ * (1 - ε) * ‖X x‖ ≤ (nuclear e A - RipContact.frobenius e E A) * ‖x‖ * ‖X x‖
  linarith only [ht]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

/-- Joint parameter and unknown, on the closed interval. -/
noncomputable def loss (e : ι → V) (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (lam : ℝ) (E Y : (V →ₗ[ℝ] U))
    (p : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U)) : ℝ := objective e (path H p.1) lam E Y p.2.toLinearMap

/-- The certificate as a function of both variables. -/
noncomputable def dual (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (lam : ℝ) (E Y : (V →ₗ[ℝ] U))
    (p : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U)) : (V →L[ℝ] U) :=
  (certificate (path H p.1) lam E Y p.2.toLinearMap).toContinuousLinearMap

private lemma cont_path {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)}
    {f : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U) → (V →L[ℝ] U)} (hf : Continuous f) :
    Continuous (fun p => (path H p.1 (f p).toLinearMap).toContinuousLinearMap) := by
  let j : (V →ₗ[ℝ] U) ≃ₗ[ℝ] (V →L[ℝ] U) := LinearMap.toContinuousLinearMap
  let L : (V →L[ℝ] U) →ₗ[ℝ] (V →L[ℝ] U) := j.toLinearMap.comp (H.comp j.symm.toLinearMap)
  have ht : Continuous (fun p : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U) => p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hL : Continuous (fun p => j (H (j.symm (f p)))) :=
    L.continuous_of_finiteDimensional.comp hf
  have h := (((continuous_const (y := (1 : ℝ))).sub ht).smul hf).add (ht.smul hL)
  refine h.congr fun p => ?_
  apply ContinuousLinearMap.coe_injective
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply',
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    j, LinearMap.coe_toContinuousLinearMap_symm, LinearMap.coe_toContinuousLinearMap,
    path, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
private lemma cont_frob {f g : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U) → (V →L[ℝ] U)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => RipContact.frobenius e (f p).toLinearMap (g p).toLinearMap) := by
  unfold RipContact.frobenius
  refine continuous_finsetSum _ fun i _ => ?_
  change Continuous (fun p => ⟪f p (e i), g p (e i)⟫_ℝ)
  exact (hf.clm_apply (continuous_const (y := e i))).inner
    (hg.clm_apply (continuous_const (y := e i)))

theorem continuous_loss (e : ι → V) (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U))
    (lam : ℝ) (E Y : (V →ₗ[ℝ] U)) :
    Continuous (loss e H lam E Y) := by
  have hd : Continuous (fun p : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U) =>
      p.2 - Y.toContinuousLinearMap) :=
    continuous_snd.sub continuous_const
  have he : Continuous (fun _ : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U) =>
      E.toContinuousLinearMap) := continuous_const
  have hQ := cont_frob (e := e) (cont_path (H := H) hd) hd
  simp only [LinearMap.coe_toContinuousLinearMap, ContinuousLinearMap.toLinearMap_sub] at hQ
  have hE := cont_frob (e := e) he continuous_snd
  simp only [LinearMap.coe_toContinuousLinearMap] at hE
  have hN : Continuous (fun p : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U) => nuclear e p.2.toLinearMap) :=
    (continuous_nuclear e).comp continuous_snd
  unfold loss objective
  exact (hQ.div_const 2).add ((continuous_const (y := lam)).mul (hN.sub hE))

theorem continuous_dual (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (lam : ℝ) (E Y : (V →ₗ[ℝ] U)) :
    Continuous (dual H lam E Y) := by
  have hd : Continuous (fun p : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U) =>
      Y.toContinuousLinearMap - p.2) :=
    continuous_const.sub continuous_snd
  have hm := cont_path (H := H) hd
  simp only [ContinuousLinearMap.toLinearMap_sub, LinearMap.coe_toContinuousLinearMap] at hm
  unfold dual certificate
  simp only [map_add, map_smul]
  exact ((continuous_const (y := lam⁻¹)).smul hm).add
    (continuous_const (y := E.toContinuousLinearMap))

/-- The entire solution graph, including every minimizer at time one. -/
def graph (e : ι → V) (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U))
    (lam : ℝ) (E Y : (V →ₗ[ℝ] U)) : Set ((Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U)) :=
  {p | ∀ Z : (V →ₗ[ℝ] U), loss e H lam E Y p ≤ objective e (path H p.1) lam E Y Z}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
private lemma optimal_at {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)} {E Y : V →ₗ[ℝ] U}
    {p : Set.Icc (0 : ℝ) 1 × (V →L[ℝ] U)} (hm : p ∈ graph e H lam E Y) :
    ∀ Z, objective e (path H p.1) lam E Y p.2.toLinearMap ≤ objective e (path H p.1) lam E Y Z :=
  hm

omit [FiniteDimensional ℝ U] in
private lemma graph_iff (e : ι → V) (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U))
    (lam : ℝ) (E Y : (V →ₗ[ℝ] U))
    (p : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U)) :
    p ∈ graph e H lam E Y ↔ ∀ Z : (V →L[ℝ] U), loss e H lam E Y p ≤ loss e H lam E Y (p.1, Z) := by
  constructor
  · intro hm Z
    exact (optimal_at hm) Z.toLinearMap
  · intro hm Z
    have hz := hm Z.toContinuousLinearMap
    simp only [loss, LinearMap.coe_toContinuousLinearMap] at hz
    exact hz

private lemma closed_graph (e : ι → V) (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U))
    (lam : ℝ) (E Y : (V →ₗ[ℝ] U)) :
    IsClosed (graph e H lam E Y) := by
  have heq : graph e H lam E Y =
      {p | ∀ Z : (V →L[ℝ] U), loss e H lam E Y p ≤ loss e H lam E Y (p.1, Z)} :=
    Set.ext (graph_iff e H lam E Y)
  rw [heq, Set.ofPred_forall]
  refine isClosed_iInter fun Z => ?_
  have h := continuous_loss e H lam E Y
  have hz : Continuous (fun p : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U) => loss e H lam E Y (p.1, Z)) :=
    h.comp (continuous_fst.prodMk (continuous_const (y := Z)))
  exact isClosed_le (f := loss e H lam E Y) (g := fun p => loss e H lam E Y (p.1, Z)) h hz

/-- Uniform compactness and existence, without choosing a minimizer
continuously or assuming that the metric is invertible. -/
theorem compact_graph {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)} {E : (V →ₗ[ℝ] U)}
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hp : ∀ A : (V →ₗ[ℝ] U), 0 ≤ RipContact.frobenius e (H A) A)
    (hε : ε < 1) (hE : ∀ x, ‖E x‖ ≤ ε * ‖x‖) (Y : (V →ₗ[ℝ] U)) :
    IsCompact (graph e H lam E Y) ∧ ∀ t : (Set.Icc (0 : ℝ) 1),
      ∃ X : (V →L[ℝ] U), (t, X) ∈ graph e H lam E Y := by
  let f := loss e H lam E Y
  have hf : Continuous f := continuous_loss e H lam E Y
  let z (t : (Set.Icc (0 : ℝ) 1)) := f (t, 0)
  have hc : Continuous z :=
    hf.comp (continuous_id.prodMk (continuous_const (y := (0 : (V →L[ℝ] U)))))
  have ht : (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨⟨0, le_rfl, zero_le_one⟩, Set.mem_univ _⟩
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMaxOn ht hc.continuousOn
  let b := lam * (1 - ε)
  have hb : 0 < b := mul_pos hl (sub_pos.mpr hε)
  let K := Metric.closedBall (0 : (V →L[ℝ] U)) (z u / b)
  have hk : IsCompact K := isCompact_closedBall _ _
  have bound (t : (Set.Icc (0 : ℝ) 1)) (X : (V →L[ℝ] U)) (hx : f (t, X) ≤ z t) : X ∈ K := by
    change dist X 0 ≤ z u / b
    rw [dist_zero_right, le_div_iff₀ hb, mul_comm]
    refine le_trans ?_ (hx.trans (isMaxOn_iff.mp hu t (Set.mem_univ t)))
    unfold b
    rw [mul_assoc]
    unfold f loss objective
    exact (mul_le_mul_of_nonneg_left (penalty_bound he hε hE X) hl.le).trans
      (le_add_of_nonneg_left (div_nonneg (positive hp t (X.toLinearMap - Y)) zero_le_two))
  constructor
  · apply (isCompact_univ.prod hk).of_isClosed_subset (closed_graph e H lam E Y)
    intro p h
    exact ⟨Set.mem_univ _, bound p.1 p.2 ((graph_iff e H lam E Y p).mp h 0)⟩
  intro t
  have h0 := bound t 0 le_rfl
  have hct : Continuous (fun X : (V →L[ℝ] U) => f (t, X)) :=
    hf.comp ((continuous_const (y := t)).prodMk continuous_id)
  obtain ⟨X, _, hx⟩ := hk.exists_isMinOn ⟨0, h0⟩ hct.continuousOn
  refine ⟨X, (graph_iff e H lam E Y _).mpr ?_⟩
  intro Z
  rcases le_total (f (t, Z)) (z t) with h | h
  · exact isMinOn_iff.mp hx Z (bound t Z h)
  · exact (isMinOn_iff.mp hx _ h0).trans h

omit [FiniteDimensional ℝ U] in
private theorem equal_on_fiber {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)} {E Y : (V →ₗ[ℝ] U)}
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B : (V →ₗ[ℝ] U), RipContact.frobenius e (H A) B = RipContact.frobenius e (H B) A)
    (hp : ∀ A : (V →ₗ[ℝ] U), 0 ≤ RipContact.frobenius e (H A) A)
    {p q : Set.Icc (0 : ℝ) 1 × (V →L[ℝ] U)}
    (hx : p ∈ graph e H lam E Y) (hz : q ∈ graph e H lam E Y)
    (ht : p.1 = q.1) : dual H lam E Y p = dual H lam E Y q := by
  have hm := optimal_at (p := p) (e := e) (H := H) (lam := lam) (E := E) (Y := Y) hx
  have hn := optimal_at (p := q) (e := e) (H := H) (lam := lam) (E := E) (Y := Y) hz
  rw [ht] at hm
  have hu := common_certificate (X := p.2.toLinearMap) (Z := q.2.toLinearMap)
    (H := path H q.1) (E := E) (Y := Y) he hl (symmetric hs q.1) (positive hp q.1) hm hn
  unfold dual
  rw [ht, hu.2]

/-- The unique dual value along the full path is continuous. Its preimage
of any closed set is the projection of a compact piece of the solution graph. -/
theorem continuous_certificate {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)} {E : (V →ₗ[ℝ] U)}
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B : (V →ₗ[ℝ] U), RipContact.frobenius e (H A) B = RipContact.frobenius e (H B) A)
    (hp : ∀ A : (V →ₗ[ℝ] U), 0 ≤ RipContact.frobenius e (H A) A)
    (hε : ε < 1) (hE : ∀ x, ‖E x‖ ≤ ε * ‖x‖) (Y : (V →ₗ[ℝ] U)) :
    ∃ W : (Set.Icc (0 : ℝ) 1) → (V →L[ℝ] U), Continuous W ∧
      ∀ p ∈ graph e H lam E Y, W p.1 = dual H lam E Y p := by
  obtain ⟨hc, h⟩ := compact_graph he hl hp hε hE Y
  let X (t : (Set.Icc (0 : ℝ) 1)) := Classical.choose (h t)
  have hx (t : (Set.Icc (0 : ℝ) 1)) : (t, X t) ∈ graph e H lam E Y := Classical.choose_spec (h t)
  let W (t : (Set.Icc (0 : ℝ) 1)) := dual H lam E Y (t, X t)
  have ht (p : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U))
      (hm : p ∈ graph e H lam E Y) : W p.1 = dual H lam E Y p := by
    exact equal_on_fiber (H := H) (E := E) (Y := Y) (p := (p.1, X p.1)) (q := p)
      he hl hs hp (hx p.1) hm rfl
  refine ⟨W, continuous_iff_isClosed.mpr ?_, ht⟩
  intro C hC
  have heq : W ⁻¹' C = Prod.fst '' (graph e H lam E Y ∩ dual H lam E Y ⁻¹' C) := by
    ext t
    constructor
    · intro hmem
      exact ⟨(t, X t), ⟨hx t, hmem⟩, rfl⟩
    · rintro ⟨p, ⟨hm, hd⟩, rfl⟩
      change W p.1 ∈ C
      rw [ht p hm]
      exact hd
  rw [heq]
  exact ((hc.inter_right (hC.preimage (continuous_dual H lam E Y))).image continuous_fst).isClosed

section Defect

omit [FiniteDimensional ℝ U]

private lemma closed_rank (k : ℕ) :
    IsClosed {X : (V →L[ℝ] U) | Module.finrank ℝ (LinearMap.range X.toLinearMap) < k} := by
  have ho := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := V) (F := U) k
  have heq : {X : (V →L[ℝ] U) | Module.finrank ℝ (LinearMap.range X.toLinearMap) < k} =
      {X : (V →L[ℝ] U) | (k : Cardinal) ≤ X.toLinearMap.rank}ᶜ := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, LinearMap.rank,
      ← Module.finrank_eq_rank, Nat.cast_le, not_le]
  rw [heq]
  exact ho.isClosed_compl

/-- The right defect I − WᵀW in a Parseval frame. -/
noncomputable def defect (e : ι → V) (W : (V →L[ℝ] U)) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (LinearMap.id -
    ∑ i, ((innerₛₗ ℝ (W (e i))).comp W.toLinearMap).smulRight (e i))

private lemma defect_apply (e : ι → V) (W : (V →L[ℝ] U)) (x : V) :
    defect e W x = x - ∑ i, ⟪W (e i), W x⟫_ℝ • e i := by
  simp only [defect, LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
    innerₛₗ_apply_apply, ContinuousLinearMap.coe_coe]

private lemma cont_defect (e : ι → V) : Continuous (defect (U := U) e) := by
  apply continuous_clm_apply.mpr
  intro x
  simp only [defect_apply]
  refine continuous_const.sub (continuous_finsetSum _ fun i _ => ?_)
  exact (((ContinuousLinearMap.apply ℝ U (e i)).continuous.inner
    (ContinuousLinearMap.apply ℝ U x).continuous).smul continuous_const)

theorem mem_defect (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    {W : (V →L[ℝ] U)} (hc : ∀ x, ‖W x‖ ≤ ‖x‖) (x : V) :
    x ∈ LinearMap.ker (defect e W).toLinearMap ↔ ‖W x‖ = ‖x‖ := by
  let d := defect e W x
  have hd (y : V) : ⟪y, d⟫_ℝ = ⟪y, x⟫_ℝ - ⟪W y, W x⟫_ℝ := by
    have h : ⟪W y, W x⟫_ℝ = ∑ i, ⟪W (e i), W x⟫_ℝ * ⟪y, e i⟫_ℝ := by
      calc
        _ = ⟪W (∑ i, ⟪y, e i⟫_ℝ • e i), W x⟫_ℝ := by rw [he]
        _ = _ := by
          simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [d, defect_apply, inner_sub_right, inner_sum, real_inner_smul_right, h]
  change d = 0 ↔ _
  constructor
  · intro h
    have ha := hd x
    rw [h, inner_zero_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at ha
    nlinarith only [ha, norm_nonneg x, norm_nonneg (W x)]
  · intro h
    have ha := pow_le_pow_left₀ (norm_nonneg _) (hc (x - d)) 2
    rw [map_sub, norm_sub_sq_real, norm_sub_sq_real, h, real_inner_comm d x,
      real_inner_comm (W d) (W x)] at ha
    have hb := hd d
    rw [real_inner_self_eq_norm_sq] at hb
    apply norm_eq_zero.mp
    nlinarith only [ha, hb, sq_nonneg ‖W d‖, norm_nonneg d]

private lemma closed_contact (e : ι → V) (k : ℕ) :
    IsClosed {W : (V →L[ℝ] U) | k ≤ Module.finrank ℝ (LinearMap.ker (defect e W).toLinearMap)} := by
  have heq : {W : (V →L[ℝ] U) | k ≤ Module.finrank ℝ (LinearMap.ker (defect e W).toLinearMap)} =
      (defect (U := U) e) ⁻¹' {A : V →L[ℝ] V |
        Module.finrank ℝ (LinearMap.range A.toLinearMap) < Module.finrank ℝ V + 1 - k} := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have h := LinearMap.finrank_range_add_finrank_ker (defect e W).toLinearMap
    omega
  rw [heq]
  exact (closed_rank _).preimage (cont_defect (U := U) e)

end Defect

omit [FiniteDimensional ℝ U] in
private theorem rank_le_defect {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)} {E Y : (V →ₗ[ℝ] U)}
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B : (V →ₗ[ℝ] U), RipContact.frobenius e (H A) B = RipContact.frobenius e (H B) A)
    {p : Set.Icc (0 : ℝ) 1 × (V →L[ℝ] U)}
    (hm : p ∈ graph e H lam E Y) :
    Module.finrank ℝ (LinearMap.range p.2.toLinearMap) ≤
      Module.finrank ℝ (LinearMap.ker (defect e (dual H lam E Y p)).toLinearMap) := by
  have ha := optimal_at (p := p) (e := e) (H := H) (lam := lam) (E := E) (Y := Y) hm
  have hc := (subgradient_of_minimum (H := path H p.1) (X := p.2.toLinearMap) (Y := Y)
    (E := E) he hl (symmetric hs p.1) ha).1
  have hr := (support_of_minimum (H := path H p.1) (X := p.2.toLinearMap) (Y := Y)
    (E := E) he hl (symmetric hs p.1) ha).1
  have hrow : (LinearMap.ker p.2.toLinearMap)ᗮ ≤
      LinearMap.ker (defect e (dual H lam E Y p)).toLinearMap := by
    intro x hmem
    apply (mem_defect (W := dual H lam E Y p) he hc x).mpr
    exact hr x hmem
  refine le_trans ?_ (Submodule.finrank_mono hrow)
  have h₁ := LinearMap.finrank_range_add_finrank_ker p.2.toLinearMap
  have h₂ := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker p.2.toLinearMap)
  omega

omit [FiniteDimensional ℝ U] in
private theorem contact_pos {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)} {E Y : (V →ₗ[ℝ] U)}
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B : (V →ₗ[ℝ] U), RipContact.frobenius e (H A) B = RipContact.frobenius e (H B) A)
    (hε : ε < 1) (hE : ∀ x, ‖E x‖ ≤ ε * ‖x‖)
    {k : ℕ} (hk : Module.finrank ℝ (LinearMap.range Y) < k)
    {p : Set.Icc (0 : ℝ) 1 × (V →L[ℝ] U)}
    (hm : p ∈ graph e H lam E Y)
    (hsize : k ≤ Module.finrank ℝ (LinearMap.ker (defect e (dual H lam E Y p)).toLinearMap)) :
    0 < p.1.val := by
  have ha := optimal_at (p := p) (e := e) (H := H) (lam := lam) (E := E) (Y := Y) hm
  have hc := (subgradient_of_minimum (H := path H p.1) (X := p.2.toLinearMap) (Y := Y)
    (E := E) he hl (symmetric hs p.1) ha).1
  by_contra hn
  have hz := le_antisymm (le_of_not_gt hn) p.1.property.1
  have hi : path H p.1 = LinearMap.id := by simp [path, hz]
  rw [hi] at ha
  refine (not_le_of_gt hk) (le_trans hsize (initial_rank_bound he hl ha hε hE
    (LinearMap.ker (defect e (dual H lam E Y p)).toLinearMap) ?_))
  intro x hx
  have hu := (mem_defect (W := dual H lam E Y p) he hc x).mp hx
  unfold dual at hu
  rw [hi] at hu
  exact hu

/-- If saturation occurs, its first time is positive and has a minimizer
of rank strictly below k, even when it is the endpoint. -/
theorem first_contact {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)} {E Y : (V →ₗ[ℝ] U)}
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B : (V →ₗ[ℝ] U), RipContact.frobenius e (H A) B = RipContact.frobenius e (H B) A)
    (hp : ∀ A : (V →ₗ[ℝ] U), 0 ≤ RipContact.frobenius e (H A) A)
    (hε : ε < 1) (hE : ∀ x, ‖E x‖ ≤ ε * ‖x‖)
    {k : ℕ} (hk : Module.finrank ℝ (LinearMap.range Y) < k) :
    let C := {p ∈ graph e H lam E Y |
      k ≤ Module.finrank ℝ (LinearMap.ker (defect e (dual H lam E Y p)).toLinearMap)}
    C.Nonempty → ∃ p ∈ C, 0 < p.1.val ∧
      Module.finrank ℝ (LinearMap.range p.2.toLinearMap) < k ∧
      ∀ q ∈ C, p.1 ≤ q.1 := by
  intro C hC
  obtain ⟨hg, hall⟩ := compact_graph he hl hp hε hE Y
  have hcc : IsCompact C := hg.inter_right
    ((closed_contact (U := U) e k).preimage (continuous_dual H lam E Y))
  obtain ⟨p, hm, hleast⟩ := hcc.exists_isMinOn hC continuous_fst.continuousOn
  have ht := contact_pos (H := H) (E := E) (Y := Y) (p := p) he hl hs hε hE hk hm.1 hm.2
  let B := {X : (V →L[ℝ] U) | Module.finrank ℝ (LinearMap.range X.toLinearMap) < k}
  let time (q : (Set.Icc (0 : ℝ) 1) × (V →L[ℝ] U)) := q.1.val
  have htime : Continuous time := continuous_subtypeVal.comp continuous_fst
  have hb : IsClosed (time '' (graph e H lam E Y ∩ Prod.snd ⁻¹' B)) :=
    ((hg.inter_right ((closed_rank (V := V) (U := U) k).preimage
      continuous_snd)).image htime).isClosed
  have hsub : Set.Ico 0 p.1.val ⊆ time '' (graph e H lam E Y ∩ Prod.snd ⁻¹' B) := by
    intro s h
    let t : (Set.Icc (0 : ℝ) 1) := ⟨s, h.1, h.2.le.trans p.1.property.2⟩
    obtain ⟨X, hx⟩ := hall t
    refine ⟨(t, X), ⟨hx, ?_⟩, rfl⟩
    change Module.finrank ℝ (LinearMap.range X.toLinearMap) < k
    by_contra hn
    have hr : Module.finrank ℝ (LinearMap.range X.toLinearMap) ≤
        Module.finrank ℝ (LinearMap.ker (defect e (dual H lam E Y (t, X))).toLinearMap) := by
      simpa only using rank_le_defect (H := H) (E := E) (Y := Y) (p := (t, X)) he hl hs hx
    have hlt : t < p.1 := h.2
    exact (not_le_of_gt hlt) (isMinOn_iff.mp hleast (t, X) ⟨hx, (le_of_not_gt hn).trans hr⟩)
  have hcl := closure_minimal hsub hb
  rw [closure_Ico ht.ne] at hcl
  obtain ⟨q, ⟨hq, hlow⟩, hqv⟩ := hcl (Set.right_mem_Icc.mpr ht.le)
  have hqt : q.1 = p.1 := Subtype.ext hqv
  have heq : dual H lam E Y p = dual H lam E Y q := by
    obtain ⟨W, _, hw⟩ := continuous_certificate he hl hs hp hε hE Y
    rw [← hw p hm.1, ← hw q hq, hqt]
  have hsat : k ≤ Module.finrank ℝ (LinearMap.ker (defect e (dual H lam E Y p)).toLinearMap) := hm.2
  rw [heq] at hsat
  exact ⟨q, ⟨hq, hsat⟩, by rw [hqt]; exact ht, hlow,
    fun z hz => hqt.trans_le (isMinOn_iff.mp hleast z hz)⟩

end RipContinuation

end

end Papers.other_matrix_lasso_rank
