/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PhaseDiscount

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A circuit parameter for every pair of coherences

The entries z₀ and z₁ are the complex output multipliers of the same
experiment on the two processes. Dilution mixes that circuit with an
idle qubit. The conclusion is the acceptance probability gap for the
optimal final equatorial measurement.
-/

noncomputable section
namespace QuantumLearning.Phase

/-- `cost` is given by `(n:ℝ) * ‖v-u‖ / (11/32 + n * (1-((u+v)/2).re))`. -/
def cost (n : ℕ) (u v : ℂ) : ℝ :=
  (n:ℝ) * ‖v-u‖ / (11/32 + n * (1-((u+v)/2).re))

/-- `dilute` is given by `1 + (l:ℂ) * (u-1)`. -/
def dilute (l : ℝ) (u : ℂ) : ℂ := 1 + (l:ℂ) * (u-1)

private theorem visibility_to_gain (n : ℕ) (hn : 1 ≤ n) (k y l t : ℝ) (c h : ℂ)
    (hk : 0 ≤ k) (hk' : k ≤ 3 / 2) (hy : 0 ≤ y) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (ht : t = min (11 / 32 + y) (4 / 5)) (hly : l * y ≤ 4 / 5)
    (hc : (n : ℝ) * (1 - c.re) = l * y) (hh : (n : ℝ) * ‖h‖ = k * t / 2) :
    k/6 ≤ ‖(c+h)^n - (c-h)^n‖/2 := by
  have ht' : t ≤ 4/5 := ht ▸ min_le_right _ _
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hv : (n:ℝ)*(1-‖c‖) ≤ l*y := by
    rw [← hc]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Complex.re_le_norm c) _) hn0.le
  have hc0 : 0 < ‖c‖ := by
    by_contra! he
    nlinarith
  have hrel : ((n:ℝ)-1)*‖h‖ ≤ 3*t/4*‖c‖ := by
    apply le_of_mul_le_mul_left _ hn0
    have h1 : (n:ℝ)-1 ≤ (n:ℝ)*‖c‖ := by linarith
    have h2 : k*t/2 ≤ 3*t/4 := by nlinarith
    calc
      _ = ((n:ℝ)-1) * (k*t/2) := by rw [← hh]; ring
      _ ≤ ((n:ℝ)*‖c‖) * (3*t/4) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hvb := visibility n hn _ _ (mul_nonneg hl hy) (by linarith) (norm_nonneg _) hv
  have hdc := discount y (l*y) t hy (by nlinarith) hly ht
  have ht2 : 0 ≤ 1-t^2/10 := by nlinarith
  have hx := mul_le_mul_of_nonneg_right hvb (mul_nonneg ht0 ht2)
  refine le_trans ?_ (power_lower c h n hn hc0 t ht' hrel)
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_left (hdc.trans hx) hk]

/-- Existence of a single dilution with a uniform, finite-budget gap. -/
theorem dilution (n : ℕ) (hn : 1 ≤ n) (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ min (cost n u v) (3/2) / 6 ≤
        ‖(dilute l v)^n - (dilute l u)^n‖/2 := by
  let y : ℝ := (n:ℝ)*(1-((u+v)/2).re)
  have hmid : ((u+v)/2).re ≤ 1 := by
    apply le_trans (Complex.re_le_norm _)
    rw [norm_div, Complex.norm_ofNat]
    linarith only [hu,hv,norm_add_le u v]
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hmid)
  let s := cost n u v
  have hs : s = (n:ℝ)*‖v-u‖ / (11/32+y) := rfl
  by_cases hp : 0 < s
  · let k := min s (3/2)
    let t := min (11/32+y) (4/5)
    let l := (k/s) * (t/(11/32+y))
    have hk : 0 ≤ k := le_min hp.le (by norm_num)
    have ht : 0 ≤ t := le_min (by linarith) (by norm_num)
    have ha : 0 < 11/32+y := by linarith
    have hl : 0 ≤ l := by unfold l; positivity
    have h1 : k/s ≤ 1 := (div_le_one hp).mpr (min_le_left _ _)
    have h2 : t/(11/32+y) ≤ 1 := (div_le_one ha).mpr (min_le_left _ _)
    have hl' : l ≤ 1 :=
      (mul_le_of_le_one_left (by positivity) h1).trans h2
    have hly : l*y ≤ 4/5 := by
      calc
        l*y ≤ l*(11/32+y) := mul_le_mul_of_nonneg_left (by linarith) hl
        _ = (k/s)*t := by unfold l; field_simp
        _ ≤ t := mul_le_of_le_one_left ht h1
        _ ≤ _ := min_le_right _ _
    let c := (1:ℂ) + (l:ℂ)*((u+v)/2-1)
    let h := (l:ℂ)*((v-u)/2)
    have hc : (n:ℝ)*(1-c.re) = l*y := by
      unfold y c
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
        Complex.one_re, Complex.sub_re]
      ring
    have hh : (n:ℝ)*‖h‖ = k*t/2 := by
      have hs' := (eq_div_iff ha.ne').mp hs
      unfold h
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl, norm_div,
        Complex.norm_ofNat]
      calc
        _ = l*((n:ℝ)*‖v-u‖)/2 := by ring
        _ = k*t/2 := by rw [← hs']; unfold l; field_simp
    have H := visibility_to_gain n hn k y l t c h hk (min_le_right _ _) hy hl hl' rfl hly hc hh
    rw [show c+h = dilute l v by unfold c h dilute; ring,
        show c-h = dilute l u by unfold c h dilute; ring] at H
    exact ⟨l,hl,hl',H⟩
  · refine ⟨0,by norm_num,by norm_num,?_⟩
    have hx : min (cost n u v) (3/2) ≤ 0 :=
      (min_le_left _ _).trans (le_of_not_gt hp)
    exact le_trans (div_nonpos_of_nonpos_of_nonneg hx (by norm_num)) (by positivity)

end QuantumLearning.Phase
end

end Papers.quantum_learning_and_measurement
