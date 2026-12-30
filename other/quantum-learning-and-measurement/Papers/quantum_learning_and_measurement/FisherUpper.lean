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

public import Papers.quantum_learning_and_measurement.FisherAlignment
public import Papers.quantum_learning_and_measurement.FisherBlend
public import Papers.quantum_learning_and_measurement.FisherValues

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Information upper bound with arbitrary normalization defect
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable [Nonempty n] {M : ℕ} {Ω : Type} [Fintype Ω] {E : Ω → Mat (Fin M → n)} {r : ℝ}

omit [DecidableEq k] in
theorem upper_large (hm : 3 ≤ M) (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hr : 0 ≤ r) (hr' : ∀ F, tester V F → |rp F D| ≤ 2 * r)
    (hE : ∀ y, (E y).PosSemidef) (ht : normalized V (∑ y, E y)) :
    Real.sqrt (fisher E X D) ≤
      547/100 * max (Real.sqrt (M*jOne V X D)) (R V M X D) + 5*M*r := by
  classical
  obtain ⟨B,s,hD,hs,ha,hj⟩ := optimal_amplitude hv hX had
  obtain ⟨q,hq,Y,T,hy,hsig,hb⟩ := fisher_double (by omega : 0 < M) hv hx hX hD hr hr' hE ht
  have hm' : 3 ≤ (M:ℝ) := by exact_mod_cast hm
  have hp : 0 < (M:ℝ) := by linarith
  obtain ⟨Z,hc,hz,hi⟩ := recovered_phase hx hX hD hs ha (allowance_nonneg M hq)
    (allowance_small hm' hq) hy hsig hb
  have hroot : Real.sqrt (M*jOne V X D) = 2*Real.sqrt M*s := by
    rw [← hj,show (M:ℝ)*(4*s^2) = (2*Real.sqrt M*s)^2 by
      rw [mul_pow,mul_pow,Real.sq_sqrt hp.le];ring,Real.sqrt_sq (by positivity)]
  rw [hroot]
  exact blend_bound hp hq hr hs hi (recovered_score hp hq hv hx hc hz D)

omit [DecidableEq k] in
theorem upper_small (hm : M < 3) (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hr : 0 ≤ r) (hE : ∀ y, (E y).PosSemidef) (ht : normalized V (∑ y, E y)) :
    Real.sqrt (fisher E X D) ≤
      547/100 * max (Real.sqrt (M*jOne V X D)) (R V M X D) + 5*M*r := by
  have hj := jOne_nonneg hv hX had.choose_spec
  have hs : (M:ℝ) ≤ 2 := by exact_mod_cast (by omega : M ≤ 2)
  have hh : (M:ℝ)^2 ≤ 4*M := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hc := (fisher_crude hv hx hX had hE ht).trans (mul_le_mul_of_nonneg_right hh hj)
  have hp : Real.sqrt (fisher E X D) ≤ 2*Real.sqrt (M*jOne V X D) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (fisher_nonneg hx.1 hE D),mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [hc]
  linarith only [hp,le_max_left (Real.sqrt (M*jOne V X D)) (R V M X D),
    Real.sqrt_nonneg (M*jOne V X D),show 0 ≤ 5*(M:ℝ)*r by positivity]

omit [DecidableEq k] in
theorem upper_experiment (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hr : 0 ≤ r) (hr' : ∀ F, tester V F → |rp F D| ≤ 2 * r)
    (hE : ∀ y, (E y).PosSemidef) (ht : normalized V (∑ y, E y)) :
    Real.sqrt (fisher E X D) ≤
      547/100 * max (Real.sqrt (M*jOne V X D)) (R V M X D) + 5*M*r := by
  rcases lt_or_ge M 3 with hm|hm
  · exact upper_small hm hv hx hX had hr hE ht
  · exact upper_large hm hv hx hX had hr hr' hE ht

omit [DecidableEq k] in
theorem residual_upper (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hr : 0 ≤ r) (hr' : ∀ F, tester V F → |rp F D| ≤ 2 * r) (M : ℕ) :
    Real.sqrt (jAll V M X D) ≤
      547/100 * max (Real.sqrt (M*jOne V X D)) (R V M X D) + 5*M*r := by
  have hp : 0 ≤ max (Real.sqrt (M*jOne V X D)) (R V M X D) :=
    (Real.sqrt_nonneg _).trans (le_max_left _ _)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,jAll_le hv ?_⟩
  intro l G hg ht
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (upper_experiment hv hx hX had hr hr' hg ht) 2
  rwa [Real.sq_sqrt (fisher_nonneg hx.1 hg D)] at h

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
