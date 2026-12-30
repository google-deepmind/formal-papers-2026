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

public import Papers.quantum_learning_and_measurement.PhaseParityFisher
public import Papers.quantum_learning_and_measurement.PhaseParityProtocols

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical readout and two attained metrology designs

The optimizing parity block is implemented without dilution for the
metrology problem. The other finite design is the repeated regularized
one-copy optimizer. Both information values use the same tensor tangent.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

open Metrology

variable {n k : Type*} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
variable {X D : Mat n} {m : ℕ} {H K : Mat (Fin m → n)}

lemma joint.bit_total (hj : joint V H K) (hx : proc V X) :
    rp H (copies m X) + rp K (copies m X) = 1 := by
  rw [rp, rp, ← Complex.add_re, ← trace_add, ← add_mul, hj.2.2.copies hx, Complex.one_re]

variable [Fintype k] [Nonempty n] {U : Matrix n k ℂ}

/-- Two specific finite outcome experiments with a common quantitative bound.
The independent design is a regularized one-copy optimum. The parity design
uses an actual optimizer of the two auxiliary semidefinite constraints. -/
theorem attained_fisher_designs (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (had : ∃ W, D = W * Uᴴ + U * Wᴴ)
    (hz : ∀ F, tester V F → rp F D = 0) (hm : 1 ≤ m) :
    ∃ (G : n → Mat n) (Z : Mat n) (t₁ t₂ : ℝ) (u : ℂ) (H K : Mat (Fin m → n)),
      (∀ i, (G i).PosSemidef) ∧ tester V (∑ i, G i) ∧ testerFloor n ≤ ∑ i, G i ∧
      oneFisher G X D = jStar V X D ∧
      (∀ y, (independent m G y).PosSemidef) ∧ normalized V (∑ y, independent m G y) ∧
      fisher (independent m G) X D = m * jStar V X D ∧
      499/500 * (m * jOne V X D) ≤ fisher (independent m G) X D ∧
      cubicSDP V m X D Z t₁ t₂ ∧ (∀ W a b, cubicSDP V m X D W a b → b ≤ t₂) ∧
      rScore m X D Z = R V m X D ∧ u * conj u = 1 ∧ joint V H K ∧
      (∀ Y, proc V Y → rp H (copies m Y) = (1 + (u * (Y*Z).trace^m).re)/2) ∧
      (R V m X D)^2 ≤ fisher (bitEffects H K) X D ∧
      499/500 * max (m * jOne V X D) ((R V m X D)^2) ≤
        max (fisher (independent m G) X D) (fisher (bitEffects H K) X D) ∧
      max (fisher (independent m G) X D) (fisher (bitEffects H K) X D) ≤ jAll V m X D := by
  obtain ⟨G,hG,ht,hfloor,hstar,hall⟩ := regular_product hv hx hX had hz
  obtain ⟨hi,hn,he,hlo⟩ := hall m
  obtain ⟨Z,t₁,t₂,u,H,K,hs,hmax,_,hval,hu,hj,hp,_,hfi,hup⟩ :=
    R_fisher_experiment hv hx hX had hm
  refine ⟨G,Z,t₁,t₂,u,H,K,hG,ht,hfloor,hstar,hi,hn,he,hlo,hs,hmax,hval,hu,hj,hp,hfi,
    ?_,max_le (fisher_le_jAll hv hx hX had hi hn) hup⟩
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  exact max_le_max hlo ((mul_le_of_le_one_left (sq_nonneg _) (by norm_num)).trans hfi)

/-- The coefficient 547/100 leaves enough slack for the regularized design.
Here j is the upper quantity, a is the ideal benchmark and b is attained. -/
lemma design_constant {j a b : ℝ} (ha : 0 ≤ a) (hu : j ≤ (547 / 100) ^ 2 * a)
    (hl : 499 / 500 * a ≤ b) : j ≤ 30 * b := by
  linarith only [ha,hu,hl]

open QuantumLearning.CombFactor

/-- The actual one-qubit and GHZ acceptance probabilities agree with
the effect in the tensor-information bound for every valid circuit. -/
theorem R_physical_fisher {P : List Port} {X D : Sq P ℂ} {B : Matrix (history P) k ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hx : proc (portSpace P) X)
    (hX : X = B * Bᴴ) (had : ∃ W, D = W * Bᴴ + B * Wᴴ) (hm : 1 ≤ m) :
    ∃ (Z : Sq P ℂ) (a d : Arm P) (u : ℂ) (H K : Mat (Fin m → history P)),
      cross (portSpace P) Z ∧ scaledLoss m X Z ≤ 1/2 ∧
      rScore m X D Z = R (portSpace P) m X D ∧
      a.wiresᴴ * d.wires = (outputDim P : ℂ) • Z ∧ u * conj u = 1 ∧
      (∀ i, axes hm u i * conj (axes hm u i) = 1) ∧ joint (portSpace P) H K ∧
      R (portSpace P) m X D ^ 2 ≤ fisher (bitEffects H K) X D ∧
      fisher (bitEffects H K) X D ≤ jAll (portSpace P) m X D ∧
      ∀ (c : Circuit P) (z : ℂ), c.ValidAt z →
        circuitAccept a d u m c z = rp H (copies m (c.scaled z)) ∧
        parallelAccept a d u hm c z = rp H (copies m (c.scaled z)) ∧
        1 - parallelAccept a d u hm c z = rp K (copies m (c.scaled z)) := by
  let _ := history_nonempty P ha ho
  obtain ⟨Z,_,_,u,H,K,h,_,_,he,hu,hj,hp,_,hfi,hup⟩ :=
    R_fisher_experiment (portSpace_traceless P) hx hX had hm
  obtain ⟨a,d,hwire⟩ := arms_realized ha ho h.1
  refine ⟨Z,a,d,u,H,K,h.1,h.2.1,he,hwire,hu,axes_unit hm hu,hj,hfi,hup,fun c z hc => ?_⟩
  have hcx := c.physical z hc
  have hp' : circuitAccept a d u m c z = rp H (copies m (c.scaled z)) :=
    (circuitAccept_eq hwire hc m u).trans (hp _ hcx).symm
  have hpar := (protocols_equal a d u hm hc).trans hp'
  exact ⟨hp',hpar,by linarith only [hpar,hj.bit_total hcx]⟩


end Phase
end

end Papers.quantum_learning_and_measurement
