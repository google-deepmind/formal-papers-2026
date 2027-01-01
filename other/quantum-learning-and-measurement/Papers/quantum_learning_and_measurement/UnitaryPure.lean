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

public import Papers.quantum_learning_and_measurement.UnitaryPureRead
public import Papers.quantum_learning_and_measurement.UnitaryPureGate
public import Papers.quantum_learning_and_measurement.UnitaryPureMoments
public import Papers.quantum_learning_and_measurement.UnitaryPureScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sufficiency of the unitary covariance program

The input, sensor and private register, final isometry and real readout
are all finite. The measurement law is evaluated on the actual sensor
at every parameter value. Each coordinate derivative is an ordinary
derivative of the corresponding finite expectation.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n : Type} [Fintype n] [DecidableEq n] {m p r : ℕ}
  {A : Option (Fin p) → Mat n} {ρ : Mat n}
  {G : Matrix (Fin r) (Fin p) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}
  {L : Matrix (Fin r) (Option (Fin p)) ℂ}

variable {q Ω : Type} [Fintype q] [Fintype Ω] {B : Matrix n q ℂ}
  {f : (Fin p → ℝ) → Mat n} {R : Matrix Ω (n × q) ℂ}

/-- Outcome law of the purified probe with terminal isometry R. -/
def pureLaw (m : ℕ) (f : (Fin p → ℝ) → Mat n) (B : Matrix n q ℂ)
    (R : Matrix Ω (n × q) ℂ) (θ : Fin p → ℝ) (y : Ω) : ℝ :=
  ‖act R (pureProbe m f B θ) y‖ ^ 2

omit [Fintype Ω] in
lemma pureLaw_nonneg (θ : Fin p → ℝ) (y : Ω) : 0 ≤ pureLaw m f B R θ y := sq_nonneg _

variable [DecidableEq q]

theorem Sensor.pureLaw_sum (hs : Sensor f A) (hb : B * Bᴴ = ρ)
    (ht : ρ.trace = 1) (hr : Rᴴ * R = 1) (θ : Fin p → ℝ) :
    ∑ y, pureLaw m f B R θ y = 1 := by
  unfold pureLaw
  rw [← EuclideanSpace.norm_sq_eq, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    act_isometric hr, inner_self_eq_norm_sq, hs.pureProbe_unit hb ht, one_pow]

theorem Feasible.pure_estimates (hf : Feasible m A G V ρ L) (hm : 0 < m)
    (hs : Sensor f A) {z : Fin r → Ket (n × q)} {Y : Fin r → Ω → ℝ}
    (hz : ∀ a b, ⟪z a, z b⟫_ℂ = (V a b : ℂ))
    (hl : ∀ a i, ⟪z a, pureKet B (A i)⟫_ℂ = L a i)
    (hr : Rᴴ * R = 1)
    (hy : ∀ a y, act R (z a) y = (Y a y : ℂ) * act R (pureKet B (A none)) y) :
    Estimates (pureLaw m f B R) Y G V := by
  constructor
  · intro a
    unfold pureLaw
    rw [hs.pureProbe_zero B, pure_weighted_mean (hy a), act_isometric hr, hl, hf.zero,
      Complex.zero_re]
  · intro a b
    unfold pureLaw
    rw [hs.pureProbe_zero B, pure_weighted_product (hy a) (hy b), act_isometric hr,
      hz, Complex.ofReal_re]
  · intro a i
    have h := pure_weighted_diff (z := act R (z a)) (u := Y a)
      (pure_act_diff R (hs.pureProbe_diff hm B i)) (fun y => by
        rw [Pi.single_zero, hs.pureProbe_zero B]
        exact hy a y)
    rw [act_isometric hr, inner_smul_right, hl, ← Complex.ofReal_natCast,
      Complex.re_ofReal_mul, ← mul_assoc, hf.gain] at h
    exact h

/-- Every feasible covariance and response are attained simultaneously by
a single fixed order measurement with positive nominal probabilities. -/
theorem Feasible.sufficient (hf : Feasible m A G V ρ L) (hm : 0 < m) (hs : Sensor f A) :
    ∃ (B : Matrix n (PureAux n r p) ℂ)
      (R : Matrix (PureOut (n × PureAux n r p)) (n × PureAux n r p) ℂ)
      (Y : Fin r → PureOut (n × PureAux n r p) → ℝ),
      B * Bᴴ = ρ ∧ ‖pureVec B‖ = 1 ∧ Rᴴ * R = 1 ∧
      (∀ θ y, 0 ≤ pureLaw m f B R θ y) ∧
      (∀ θ, ∑ y, pureLaw m f B R θ y = 1) ∧
      (∀ y, 0 < pureLaw m f B R 0 y) ∧
      Estimates (pureLaw m f B R) Y G V := by
  obtain ⟨B,z,hB,hz,hl⟩ := hf.pure_vectors
  have hn := pureKet_unit hB hf.rho_trace hs.nominal_unitary
  obtain ⟨R,Y,hr,hnz,hy⟩ := pure_readout hn
    (fun a => (hl a none).trans (hf.zero a)) hz
  refine ⟨B,R,Y,hB,pureVec_unit hB hf.rho_trace,hr,pureLaw_nonneg,
    hs.pureLaw_sum hB hf.rho_trace hr,?_,hf.pure_estimates hm hs hz hl hr hy⟩
  intro y
  rw [pureLaw, hs.pureProbe_zero B]
  exact pow_pos (norm_pos_iff.mpr (hnz y)) _


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
