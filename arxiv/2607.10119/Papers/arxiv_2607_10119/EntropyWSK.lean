module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.EntropyMixing
public import Papers.arxiv_2607_10119.Coloring
public import Papers.arxiv_2607_10119.Tensorization
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp

/-!
# Log-Sobolev bound for the WSK dynamics

The modified log-Sobolev conclusion of Theorem 1.3.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
variable {G : SimpleGraph V}

omit [DecidableEq C] in
private def wskColorPairEquivPowerset :
    WSKColorPair C ≃ {p // p ∈ (Finset.univ : Finset C).powersetCard 2} :=
  Equiv.subtypeEquivRight (fun _ ↦ by simp [Finset.mem_powersetCard])

omit [DecidableEq C] in
private theorem card_wskColorPair :
    Fintype.card (WSKColorPair C) = (Fintype.card C).choose 2 := by
  rw [Fintype.card_congr (wskColorPairEquivPowerset (C := C)), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]

omit [DecidableEq C] in
/-- An unordered pair exists when there are at least two colors. -/
theorem wskColorPair_nonempty_of_card (hq : 2 ≤ Fintype.card C) : Nonempty (WSKColorPair C) :=
  Fintype.card_pos_iff.mp (card_wskColorPair (C := C) ▸ Nat.choose_pos hq)

omit [DecidableEq C] in
private theorem inverse_wskColorPair_mul (K : ℝ) :
    (K * (Fintype.card (WSKColorPair C) : ℝ))⁻¹ =
      2 / (K * (Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1)) := by
  rw [card_wskColorPair, Nat.cast_choose_two, ← mul_div_assoc, inv_div, ← mul_assoc]

omit [DecidableEq C] in
/-- Sum over two-element palettes, expressed using the corresponding finite subtype. -/
theorem sum_wskColorPair (f : Finset C → ℝ) :
    (∑ S : WSKColorPair C, f S.val) = ∑ S ∈ (Finset.univ : Finset C).powersetCard 2, f S := by
  rw [Fintype.sum_equiv (wskColorPairEquivPowerset (C := C))
    (fun S ↦ f S.val) (fun S ↦ f S.val) (fun _ ↦ rfl)]
  exact Finset.sum_coe_sort _ _

private theorem card_wskFiber (σ : G.Coloring C) (S : WSKColorPair C) :
    Nat.card (WSKFiber σ S.val) = (Finset.univ.filter
      (fun τ : G.Coloring C ↦ revealOutside S.val τ = revealOutside S.val σ)).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

variable [Nonempty (G.Coloring C)] in
/-- The two-color WSK update computes conditional expectation for the remaining classes. -/
theorem expectation_wskColorPairKernel (σ : G.Coloring C) (S : WSKColorPair C)
    (f : G.Coloring C → ℝ) :
    expectation (wskColorPairKernel σ S) f =
      conditionalExpectation (uniformOfFintype (G.Coloring C)) (revealOutside S.val) f σ :=
  by
    classical
    have hs (d : DecidablePred
        (fun τ : G.Coloring C ↦ revealOutside S.val τ = revealOutside S.val σ)) :
        ((@Finset.filter _ _ d Finset.univ).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr ⟨σ, by simp⟩)
    let p := fun τ : G.Coloring C ↦ revealOutside S.val τ = revealOutside S.val σ
    have hfilter (d : DecidablePred p) :
        (@Finset.filter _ p d Finset.univ) =
          @Finset.filter _ p (fun τ ↦ Classical.propDecidable (p τ)) Finset.univ := by
      congr 1
    have hΩ : (Fintype.card (G.Coloring C) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [conditionalExpectation_eq_div]
    unfold expectation fiberSum fiberMass
    simp only [wskColorPairKernel_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ite_mul, zero_mul, ← Finset.sum_filter,
      card_wskFiber, uniformOfFintype_apply, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    dsimp only [p] at hfilter
    simp only [hfilter]
    field_simp [hs, hΩ]

private theorem expectation_wskKernel_eq_sum (hq : 2 ≤ Fintype.card C) (σ : G.Coloring C)
    (f : G.Coloring C → ℝ) :
    expectation (wskKernel hq σ) f =
      (∑ S : WSKColorPair C, expectation (wskColorPairKernel σ S) f) /
        (Fintype.card (WSKColorPair C) : ℝ) := by
  classical
  have hcard : (Fintype.card (WSKColorPair C) : ℝ≥0∞) ≠ 0 := by
    rw [card_wskColorPair]
    exact_mod_cast (Nat.choose_pos hq).ne'
  have hfinite (τ : G.Coloring C) (S : WSKColorPair C) :
      (↑(Fintype.card (WSKColorPair C)) : ℝ≥0∞)⁻¹ * wskColorPairKernel σ S τ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hcard) ((wskColorPairKernel σ S).apply_ne_top τ)
  unfold expectation
  simp only [wskKernel_apply, tsum_fintype, Nat.card_eq_fintype_card]
  rw [div_eq_inv_mul]
  simp only [ENNReal.toReal_sum (fun S _ ↦ hfinite _ S), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]

variable [Nonempty (G.Coloring C)]

private theorem acte_sum_wskColorPair {K : ℝ}
    (hAT : ACTE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v) K)
    (f : G.Coloring C → ℝ) (hf : ∀ x, 0 ≤ f x) :
    entropy (uniformOfFintype (G.Coloring C)) f ≤
      K * ∑ S : WSKColorPair C, expectedConditionalEntropy
        (uniformOfFintype (G.Coloring C)) (revealOutside S.val) f := by
  rw [sum_wskColorPair (fun S ↦ expectedConditionalEntropy
    (uniformOfFintype (G.Coloring C)) (revealOutside S) f)]
  exact hAT.2 f hf

/-- WSK applies the average of the heat-bath operators for its unordered color pairs. -/
theorem expectation_wskKernel_heatBathAverage (hq : 2 ≤ Fintype.card C) (σ : G.Coloring C)
    (f : G.Coloring C → ℝ) :
    let _ : Nonempty (WSKColorPair C) := wskColorPair_nonempty_of_card hq
    expectation (wskKernel hq σ) f =
      heatBathAverage (uniformOfFintype (G.Coloring C)) (fun S : WSKColorPair C ↦
        revealOutside S.val) f σ := by
  simp only [expectation_wskKernel_eq_sum, heatBathAverage_eq, expectation_wskColorPairKernel]

/-- Theorem 1.3, modified log-Sobolev bound from approximate colorwise tensorization. -/
theorem wsk_modifiedLogSobolev_of_tensorization (hq : 3 ≤ Fintype.card C) {K : ℝ}
    (hAT : ACTE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v) K)
    (f : G.Coloring C → ℝ) (hf : ∀ x, 0 < f x) :
    (2 / (K * (Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1))) *
      entropy (uniformOfFintype (G.Coloring C)) f ≤
      expectation (uniformOfFintype (G.Coloring C)) (fun x ↦
        f x * (Real.log (f x) -
          expectation (wskKernel (by omega : 2 ≤ Fintype.card C) x)
            (fun y ↦ Real.log (f y)))) := by
  classical
  have hpair : 2 ≤ Fintype.card C := by omega
  let : Nonempty (WSKColorPair C) := wskColorPair_nonempty_of_card hpair
  have h := heatBath_modifiedLogSobolev (I := WSKColorPair C)
    (uniformOfFintype (G.Coloring C)) (fun S ↦ revealOutside S.val) hAT.1
    (acte_sum_wskColorPair hAT) f hf
  simpa only [inverse_wskColorPair_mul, ← expectation_wskKernel_heatBathAverage hpair] using h

/-- The entropy contraction underlying the mixing-time conclusion of Theorem 1.3. -/
theorem wsk_entropy_contraction_of_acte (hq : 3 ≤ Fintype.card C) {K : ℝ}
    (hAT : ACTE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v) K)
    (f : G.Coloring C → ℝ) (hf : ∀ x, 0 ≤ f x) :
    entropy (uniformOfFintype (G.Coloring C)) (fun σ ↦
        expectation (wskKernel (by omega : 2 ≤ Fintype.card C) σ) f) ≤
      (1 - 2 / (K * (Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1))) *
        entropy (uniformOfFintype (G.Coloring C)) f := by
  classical
  have hpair : 2 ≤ Fintype.card C := by omega
  let : Nonempty (WSKColorPair C) := wskColorPair_nonempty_of_card hpair
  have h := heatBath_entropy_contraction (I := WSKColorPair C)
    (uniformOfFintype (G.Coloring C)) (fun S ↦ revealOutside S.val) hAT.1
    (acte_sum_wskColorPair hAT) f hf
  change entropy (uniformOfFintype (G.Coloring C)) (fun σ ↦ heatBathAverage
    (uniformOfFintype (G.Coloring C)) (fun S : WSKColorPair C ↦ revealOutside S.val) f σ) ≤ _ at h
  simpa only [inverse_wskColorPair_mul, ← expectation_wskKernel_heatBathAverage hpair] using h

end

end Papers.arxiv_2607_10119
