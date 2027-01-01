/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.GaussianDecayInstanceProfile
public import Papers.arxiv_2612_42617.GaussianDecayStructured

/-! # The fixed-instance learning functional under Gaussian eigenvalue decay -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

/-- A conditional witness in the specified spectrum. Only the rough regime in
which the nominal measurement term exceeds the clean rate asks for a pivot. -/
def GaussianDecayInstanceAlignment {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
    (c : ℕ → ℝ≥0) (ν a b : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ν < 2 →
    Real.sqrt (Real.log n)/n < gaussianDecayInstanceNoiseProfile ν (c n) →
    ∃ i, a*(c n:ℝ) ≤ d n i ∧ d n i ≤ b*(c n:ℝ)

theorem gaussianDecay_instanceAlignment_of_smooth {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
    (c : ℕ → ℝ≥0) {ν : ℝ} (hν : 2 ≤ ν) (a b : ℝ) :
    GaussianDecayInstanceAlignment d c ν a b :=
  .of_forall fun _ h => False.elim (not_lt_of_ge hν h)

/-- The structured lower bound and total upper bound hold without alignment.
A same-spectrum witness gives the additional lower bound only where needed. -/
theorem gaussianDecay_instance_learning_functional_of_aspect_lower {η ν L U φ a b : ℝ} (σsq : ℝ≥0)
    (hη : 0 < η) (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) (hφ : 0 < φ) (hσ : 0 < σsq)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, φ ≤ (p n : ℝ)/n) →
      Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasGaussianDecaySpectrum (d n) η L U) →
      ∀ᶠ n : ℕ in atTop,
        let x := Real.sqrt (Real.log n)/n
        let P := gaussianDecayInstanceNoiseProfile ν (c n)
        let W := classStructuredRate n {d n} (c n) σsq ν 1 +
          instancePerturbationSpectrum (d n) ν (c n)
        k*x ≤ W ∧ W ≤ K*(x+P) ∧
          ((ν < 2 → x < P → ∃ i, a*(c n:ℝ) ≤ d n i ∧ d n i ≤ b*(c n:ℝ)) → k*(x+P) ≤ W) := by
  obtain ⟨l,u,hl,hu,hstr⟩ := gaussianDecay_structuredRate_eventually σsq hη hL (hL.trans_le hLU)
    (R:=1) zero_lt_one (zero_lt_one.trans hν) hσ
  obtain ⟨g,G,hg,hG,hnoise⟩ := gaussianDecay_instance_measurement_profile hη hν hL hLU ha hb
  let C := Real.exp 1+2
  have hC : 1 ≤ C := by dsimp [C]; linarith [Real.exp_pos 1]
  have hD : 0 < 1+C := by linarith
  let k := min (l/(1+C)) g
  have hk : 0 < k := lt_min (div_pos hl hD) hg
  have hkl : k*(1+C) ≤ l := (le_div_iff₀ hD).mp (min_le_left ..)
  have hkl' : k ≤ l := (le_mul_of_one_le_right hk.le (by linarith : 1≤1+C)).trans hkl
  refine ⟨k,u+G,hk,add_pos hu hG,?_⟩
  intro p d c hratio hc hd
  have hcap := gaussianDecay_rank_fits_eventually (C:=1) (K:=1) (ν:=1)
    zero_lt_one zero_lt_one zero_lt_one hη hφ hratio
  simp only [inv_one,Real.rpow_one,one_mul] at hcap
  filter_upwards [hstr hφ hratio,hcap,hd,hratio,hc.eventually_le_const (Real.exp_pos (-η)),
    hc.eventually_le_const zero_lt_one, eventually_gt_atTop (1:ℕ)] with
      n hs hcapn hspec hpn hsmall hc₁ hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < p n := by
    by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hpn; linarith
  let x := Real.sqrt (Real.log n)/n
  let P := gaussianDecayInstanceNoiseProfile ν (c n)
  let N := instancePerturbationSpectrum (d n) ν (c n)
  have hx : 0 < x := div_pos (Real.sqrt_pos.mpr (Real.log_pos hn')) (zero_lt_one.trans hn')
  have hS := hs {d n} (Set.singleton_nonempty _) (by simpa using hspec) (c n) hc₁
  have hN := hnoise hp (d n) hspec (c n) hsmall
  have hP := gaussianDecayInstanceNoiseProfile_bounds hν (c n).val_nonneg hc₁
  change 0 ≤ P ∧ P ≤ C*(c n:ℝ) at hP
  dsimp only at hS hN ⊢
  have hbase : l*x ≤ classStructuredRate n {d n} (c n) σsq ν 1+N :=
    hS.1.trans (le_add_of_nonneg_right hN.1)
  have absorb (h : P ≤ C*x) : k*(x+P) ≤ classStructuredRate n {d n} (c n) σsq ν 1+N := by
    calc k*(x+P) ≤ k*((1+C)*x) := mul_le_mul_of_nonneg_left (by linarith) hk.le
         _ = (k*(1+C))*x := (mul_assoc ..).symm
         _ ≤ _ := (mul_le_mul_of_nonneg_right hkl hx.le).trans hbase
  refine ⟨(mul_le_mul_of_nonneg_right hkl' hx.le).trans hbase,?_⟩
  by_cases hcX : (c n:ℝ) ≤ x
  · constructor
    · calc _ ≤ u*x+G*x := add_le_add hS.2 (hN.2.1.trans (mul_le_mul_of_nonneg_left hcX hG.le))
           _ = (u+G)*x := (add_mul ..).symm
           _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hP.1) (add_pos hu hG).le
    · exact fun _ => absorb (hP.2.trans (mul_le_mul_of_nonneg_left hcX (zero_le_one.trans hC)))
  have hcx := le_of_lt (lt_of_not_ge hcX)
  have hfit := (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (Real.log_le_log (one_div_pos.mpr (hx.trans_le hcx))
      (one_div_le_one_div_of_le hx hcx)) hη.le)).trans hcapn
  obtain ⟨hupper,hlower⟩ := hN.2.2 hfit
  constructor
  · rw [mul_add]
    exact add_le_add (hS.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hG.le) hx.le))
      (hupper.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hu.le) hP.1))
  · intro hal
    by_cases hdom : x < P
    · rw [mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_right hkl' hx.le).trans hS.1)
        ((mul_le_mul_of_nonneg_right (min_le_right ..) hP.1).trans (hlower (fun hv => hal hv hdom)))
    · exact absorb ((le_of_not_gt hdom).trans (le_mul_of_one_le_left hx.le hC))

/-- Specialization to a convergent positive aspect ratio. -/
theorem gaussianDecay_instance_learning_functional {η ν L U φ a b : ℝ} (σsq : ℝ≥0)
    (hη : 0 < η) (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) (hφ : 0 < φ) (hσ : 0 < σsq)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasGaussianDecaySpectrum (d n) η L U) →
      ∀ᶠ n : ℕ in atTop,
        let x := Real.sqrt (Real.log n)/n
        let P := gaussianDecayInstanceNoiseProfile ν (c n)
        let W := classStructuredRate n {d n} (c n) σsq ν 1 +
          instancePerturbationSpectrum (d n) ν (c n)
        k*x ≤ W ∧ W ≤ K*(x+P) ∧
          ((ν < 2 → x < P → ∃ i, a*(c n:ℝ) ≤ d n i ∧ d n i ≤ b*(c n:ℝ)) → k*(x+P) ≤ W) := by
  obtain ⟨l, u, hl, hu, h⟩ := gaussianDecay_instance_learning_functional_of_aspect_lower
    σsq hη hν hL hLU (half_pos hφ) hσ ha hb
  exact ⟨l,u,hl,hu,fun d c hdim => h d c (hdim.eventually_const_le (half_lt_self hφ))⟩

end Papers.arxiv_2612_42617
