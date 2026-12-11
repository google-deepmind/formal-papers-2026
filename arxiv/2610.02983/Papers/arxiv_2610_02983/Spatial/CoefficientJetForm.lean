module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.WeakWeightedForm

/-! The actual finite sum of all coefficient-weighted weak derivative pairings.
The weighted upper constant depends only on coefficient bounds. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
namespace Papers.arxiv_2610_02983
/-- A derivative order at most m together with an unordered multiset of that many coordinate
indices in dimension d. -/
abbrev MultiDerivativeIndex (d m : ℕ) := Σ k : Fin (m+1), Sym (Fin d) k.val

variable {d m : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] {S : Set (SpatialCoordinates d)}

-- Select the existing strong-dual topology instance explicitly.
local instance : ContinuousAdd (WeakSobolevJet d m ν S →L[ℝ] ℝ) :=
  (inferInstance : IsTopologicalAddGroup (WeakSobolevJet d m ν S →L[ℝ] ℝ)).toContinuousAdd

/-- The bounded linear map selecting the scalar L² component of a Sobolev jet indexed by
derivative order and coordinate multiset. -/
@[expose]
def jetScalarComponent (α : MultiDerivativeIndex d m) :
    WeakSobolevJet d m ν S →L[ℝ] Lp ℝ 2 ν :=
  (derivativeComponentCLM α.2).comp (WeakSobolevJet.fieldCLM α.1)

/-- The bilinear form summing L² pairings of jet components against the corresponding bounded
coefficient multipliers. -/
@[expose]
def coefficientJetForm (a : MultiDerivativeIndex d m → MultiDerivativeIndex d m →
    BoundedMultiplier ν) :
    WeakSobolevJet d m ν S →L[ℝ] WeakSobolevJet d m ν S →L[ℝ] ℝ :=
  ∑ α, ∑ β, (innerSL ℝ).bilinearComp ((a α β).continuousLinearMap.comp (jetScalarComponent β))
    (jetScalarComponent α)

theorem coefficientJetForm_apply
    (a : MultiDerivativeIndex d m → MultiDerivativeIndex d m → BoundedMultiplier ν)
    (u v : WeakSobolevJet d m ν S) :
    coefficientJetForm a u v=∑ α, ∑ β,
      inner ℝ ((a α β).map (jetScalarComponent β u)) (jetScalarComponent α v) := by
  simp only [coefficientJetForm,sum_apply,ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.comp_apply]
  rfl

theorem coefficientJetForm_integral
    (a : MultiDerivativeIndex d m → MultiDerivativeIndex d m → BoundedMultiplier ν)
    (u v : WeakSobolevJet d m ν S) :
    coefficientJetForm a u v=∑ α, ∑ β, ∫ x,
      (a α β).value x*(jetScalarComponent β u x)*(jetScalarComponent α v x) ∂ν := by
  rw [coefficientJetForm_apply]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(a α β).map_ae (jetScalarComponent β u)] with x hx
  rw [hx]
  simp only [RCLike.inner_apply,conj_trivial,smul_eq_mul]
  ring

theorem coefficientJetForm_symmetric
    (a : MultiDerivativeIndex d m → MultiDerivativeIndex d m → BoundedMultiplier ν)
    (hsym : ∀ α β, (a α β).value =ᵐ[ν] (a β α).value)
    (u v : WeakSobolevJet d m ν S) : coefficientJetForm a u v=coefficientJetForm a v u := by
  rw [coefficientJetForm_apply,coefficientJetForm_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  have he : (a β α).map (jetScalarComponent α u)=(a α β).map (jetScalarComponent α u) := by
    apply Lp.ext
    filter_upwards [(a β α).map_ae (jetScalarComponent α u),(a α β).map_ae (jetScalarComponent α u),
        hsym β α]
      with x hx hy ha
    rw [hx,hy,ha]
  rw [he,BoundedMultiplier.inner_map_left]
  exact real_inner_comm _ _

theorem jetScalarComponent_weighted_le {q : ℝ} (hq : 1 ≤ q)
    (w : BoundedMultiplier ν) (u : WeakSobolevJet d m ν S) (α : MultiDerivativeIndex d m) :
    w.seminorm (jetScalarComponent α u) ≤ WeakSobolevJet.weightedNorm q w u := by
  have hcomp := derivativeComponent_weighted_norm_le w α.2 (WeakSobolevJet.field α.1 u)
  have hpow : 1 ≤ q^(m-α.1.val) := one_le_pow₀ hq
  exact hcomp.trans ((le_mul_of_one_le_left (apply_nonneg _ _) hpow).trans
    (WeakSobolevJet.weighted_component_le (zero_le_one.trans hq) w u α.1))

theorem coefficientJetForm_weighted_upper
    (a : MultiDerivativeIndex d m → MultiDerivativeIndex d m → BoundedMultiplier ν)
    (w ξ : BoundedMultiplier ν) (hinv : ∀ᵐ x ∂ν, w.value x * ξ.value x = 1)
    {q : ℝ} (hq : 1 ≤ q) (u v : WeakSobolevJet d m ν S) :
    |coefficientJetForm a u v| ≤ (∑ α, ∑ β, (a α β).bound)*
      WeakSobolevJet.weightedNorm q w u*WeakSobolevJet.weightedNorm q ξ v := by
  rw [coefficientJetForm_apply]
  calc
    _ ≤ ∑ α, ∑ β, |inner ℝ ((a α β).map (jetScalarComponent β u)) (jetScalarComponent α v)| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _
          => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ α, ∑ β,
      (a α β).bound*WeakSobolevJet.weightedNorm q w u*WeakSobolevJet.weightedNorm q ξ v := by
      apply Finset.sum_le_sum
      intro α _
      apply Finset.sum_le_sum
      intro β _
      rw [← w.inner_inverse ξ hinv]
      have hb : ‖w.map ((a α β).map (jetScalarComponent β u))‖ ≤
          (a α β).bound*WeakSobolevJet.weightedNorm q w u := by
        rw [← w.map_map_comm]
        exact ((a α β).seminorm_le _).trans (mul_le_mul_of_nonneg_left
          (jetScalarComponent_weighted_le hq w u β) (a α β).bound_nonneg)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hb
        (jetScalarComponent_weighted_le hq ξ v α) (norm_nonneg _)
          (by positivity [(a α β).bound_nonneg,WeakSobolevJet.weightedNorm_nonneg q w u]))
    _ = _ := by simp only [Finset.sum_mul]


end Papers.arxiv_2610_02983
