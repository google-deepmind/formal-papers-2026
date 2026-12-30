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

public import Papers.quantum_learning_and_measurement.PhasePower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A sharp odd-power bound for relative displacement up to one

Keep the quadratic and cubic terms separate in the even and odd bounds.
The fourth and fifth order remainders propagate with factors q/4 and
q/20, where q = 1 / (6 (1 - u²/20)).
-/

noncomputable section
namespace Phase

open QuantumLearning.Phase

private def evenBound (n r q : ℝ) :=
  n*(n-1)*r^2/2 + q/4*n*(n-1)^3*r^4

private def oddBound (n r q : ℝ) :=
  n*(n-1)^2*r^3/6 + q/20*n*(n-1)^4*r^5

private lemma odd_compress {n r q u : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (he : 1 / 6 + q / 20 * u ^ 2 = q) (hu : (n - 1) * r ≤ u) :
    oddBound n r q ≤ q*n*(n-1)^2*r^3 := by
  have hn' : 0 ≤ n := by linarith
  have hs := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hn) hr) hu 2
  have hle : 1/6 + q/20 * ((n-1)*r)^2 ≤ q :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hs
      (show 0 ≤ q/20 by positivity)) _) he.le
  unfold oddBound
  linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ n*(n-1)^2*r^3 by positivity)]

private lemma even_rate {n r q u : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (he : 1 / 6 + q / 20 * u ^ 2 = q) (hu : (n - 1) * r ≤ u) :
    evenBound n r q + r * oddBound n r q + n*r^2 ≤ evenBound (n+1) r q := by
  have hn' : 0 ≤ n := by linarith
  have hpos : 0 ≤ 5*n-3 := by linarith
  have h := mul_le_mul_of_nonneg_left (odd_compress hn hr hq he hu) hr
  unfold evenBound
  linarith only [h, show 0 ≤ q*n*r^4*(5*n-3) by positivity]

private lemma odd_rate {n r q : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    oddBound n r q + r * evenBound n r q ≤ oddBound (n+1) r q := by
  have hn' : 0 ≤ n := by linarith
  have hpos : 0 ≤ 9*n^2-11*n+4 := by nlinarith [sq_nonneg (n-1)]
  unfold oddBound evenBound
  linarith only [show 0 ≤ n*r^3 by positivity, show 0 ≤ q*n*r^5*(9*n^2-11*n+4) by positivity]

private theorem powers (z : ℂ) (n : ℕ) (hn : 1 ≤ n) {q u : ℝ}
    (hq : 0 ≤ q) (he : 1 / 6 + q / 20 * u ^ 2 = q) (hu : ((n : ℝ) - 1) * ‖z‖ ≤ u) :
    ‖evenPart z n - 1‖ ≤ evenBound n ‖z‖ q ∧
    ‖oddPart z n - (n:ℂ)*z‖ ≤ oddBound n ‖z‖ q := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [evenPart, oddPart, pow_one, Nat.cast_one]
    rw [show ((1+z)+(1-z))/2 - 1 = 0 by ring, show ((1+z)-(1-z))/2 - 1*z = 0 by ring]
    simp [evenBound, oddBound]
  | succ n hn ih =>
    have hu' : ((n:ℝ)-1)*‖z‖ ≤ u := by
      push_cast at hu
      linarith [norm_nonneg z]
    obtain ⟨ha,hb⟩ := ih hu'
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have heven : evenPart z (n+1) - 1 =
        (evenPart z n - 1) + z * (oddPart z n - (n:ℂ)*z) + (n:ℂ)*z^2 := by
      simp only [evenPart, oddPart, pow_succ]
      ring
    have hodd : oddPart z (n+1) - ((n+1:ℕ):ℂ)*z =
        (oddPart z n - (n:ℂ)*z) + z * (evenPart z n - 1) := by
      simp only [evenPart, oddPart, pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [heven, hodd]
    push_cast
    constructor
    · refine le_trans (norm_add_le _ _) (le_trans ?_ (even_rate hn' (norm_nonneg z) hq he hu'))
      refine add_le_add (le_trans (norm_add_le _ _) ?_) ?_
      · rw [norm_mul]
        exact add_le_add ha (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      · simp [norm_pow]
    · refine le_trans (norm_add_le _ _) (le_trans ?_ (odd_rate hn' (norm_nonneg z) hq))
      rw [norm_mul]
      exact add_le_add hb (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

/-- The odd part loses at most u² / (6 (1 - u²/20)) of its linear term. -/
theorem odd_lower_sharp (z : ℂ) (n : ℕ) (hn : 1 ≤ n) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hu : ((n : ℝ) - 1) * ‖z‖ ≤ u) :
    (n:ℝ)*‖z‖*(1-u^2/(6*(1-u^2/20))) ≤ ‖oddPart z n‖ := by
  let q := 1/(6*(1-u^2/20))
  have hp : 0 < 6*(1-u^2/20) := by nlinarith
  have hq : 0 ≤ q := div_nonneg zero_le_one hp.le
  have he : 1/6 + q/20*u^2 = q := by
    have heq : q * (6*(1-u^2/20)) = 1 := div_mul_cancel₀ 1 hp.ne'
    linarith only [heq]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := (powers z n hn hq he hu).2.trans (odd_compress hn' (norm_nonneg _) hq he hu)
  have hs := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hn') (norm_nonneg z)) hu 2
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ q*n*‖z‖ by positivity)
  have hd := norm_sub_norm_le ((n:ℂ)*z) (oddPart z n)
  rw [norm_sub_rev, norm_mul, Complex.norm_natCast] at hd
  rw [show u^2/(6*(1-u^2/20)) = q*u^2 by unfold q; ring]
  linarith only [hd,h,hm]

/-- The powered coherence gap of a pair c ± h. The parameter u may be any
upper bound for (n-1)‖h‖/‖c‖ in the unit interval. -/
theorem power_lower_sharp (c h : ℂ) (n : ℕ) (hn : 1 ≤ n) (hc : 0 < ‖c‖)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hrel : ((n : ℝ) - 1) * ‖h‖ ≤ u * ‖c‖) :
    (n:ℝ)*‖h‖*‖c‖^(n-1)*(1-u^2/(6*(1-u^2/20))) ≤ ‖(c+h)^n-(c-h)^n‖/2 := by
  have hz : ((n:ℝ)-1)*‖h/c‖ ≤ u := by
    rw [norm_div, ← mul_div_assoc, div_le_iff₀ hc]
    exact hrel
  have hbound := mul_le_mul_of_nonneg_left (odd_lower_sharp _ n hn u hu0 hu1 hz)
    (pow_nonneg hc.le n)
  have cn := norm_pos_iff.mp hc
  have hp : c^n * oddPart (h/c) n = ((c+h)^n-(c-h)^n)/2 := by
    rw [oddPart, ← mul_div_assoc, mul_sub, ← mul_pow, ← mul_pow]
    rw [show c*(1+h/c) = c+h by field_simp, show c*(1-h/c) = c-h by field_simp]
  have hpn := congrArg norm hp
  rw [norm_mul, norm_pow, norm_div, Complex.norm_ofNat] at hpn
  rw [hpn, norm_div] at hbound
  have pw : ‖c‖^n = ‖c‖^(n-1)*‖c‖ := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [pw] at hbound
  convert hbound using 1
  field_simp


end Phase
end

end Papers.quantum_learning_and_measurement
