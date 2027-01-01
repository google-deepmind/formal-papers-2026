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

public import Papers.quantum_learning_and_measurement.GatePairProducts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Weighted archive states and their classical counterparts

The mass includes priors. Erasing the state leaves the likelihoods
unchanged and maximizes the overlap at those likelihoods.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Gram

variable {G H P Q : Gram}

/-- `mass` is given by `G.a + G.b`. -/
def mass (G : Gram) := G.a + G.b

theorem mass_nonneg (G : Gram) : 0 ≤ G.mass := add_nonneg G.ha G.hb

theorem twice_le (G : Gram) : 2*G.c ≤ G.mass := by
  unfold mass
  nlinarith [G.ha,G.hb,G.bound,sq_nonneg (G.a-G.b)]

theorem mass_zero (h : G.mass = 0) : G = 0 :=
  zero_of_diag (by unfold mass at h; linarith [G.ha,G.hb])
    (by unfold mass at h; linarith [G.ha,G.hb])

theorem Covers.mass_eq (h : G.Covers H) : G.mass = H.mass :=
  congrArg₂ (· + ·) h.left h.right

theorem Covers.schur (h : G.Covers H) (hp : P.Covers Q) : (G.schur P).Covers (H.schur Q) :=
  ⟨congrArg₂ (· * ·) h.left hp.left,congrArg₂ (· * ·) h.right hp.right,
    mul_le_mul h.cross hp.cross P.hc H.hc⟩

theorem schur_zero (G : Gram) : G.schur 0 = 0 := zero_of_diag (mul_zero _) (mul_zero _)

theorem zero_schur (G : Gram) : (0 : Gram).schur G = 0 := zero_of_diag (zero_mul _) (zero_mul _)

/-- `scale` has type `Gram` in weighted archive states and their classical counterparts. -/
def scale (G : Gram) (x : ℝ) (h : 0 ≤ x) : Gram :=
  ⟨x*G.a,x*G.b,x*G.c,mul_nonneg h G.ha,mul_nonneg h G.hb,mul_nonneg h G.hc,by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left G.bound (sq_nonneg x)).trans_eq (by ring)⟩

theorem scale_zero (G : Gram) : G.scale 0 le_rfl = 0 :=
  zero_of_diag (zero_mul _) (zero_mul _)

theorem scale_schur (G H : Gram) {x : ℝ} (h : 0 ≤ x) :
    (G.scale x h).schur H = (G.schur H).scale x h :=
  Gram.ext (mul_assoc ..) (mul_assoc ..) (mul_assoc ..)

theorem scale_mass (G : Gram) {x : ℝ} (h : 0 ≤ x) :
    (G.scale x h).mass = x*G.mass := (mul_add ..).symm

/-- `erase` is given by `⟨G.a,G.b,Real.sqrt (G.a*G.b),G.ha,G.hb,Real.sqrt_nonneg _, (Real.sq_sqrt
(mul_nonneg G.ha G.hb)).le⟩`. -/
def erase (G : Gram) : Gram :=
  ⟨G.a,G.b,Real.sqrt (G.a*G.b),G.ha,G.hb,Real.sqrt_nonneg _,
    (Real.sq_sqrt (mul_nonneg G.ha G.hb)).le⟩

/-- True means the qubit remains isolated during the next block. -/
def keep (G : Gram) (archive : Bool) : Gram := if archive then G else G.erase

theorem keep_a (G : Gram) (b : Bool) : (G.keep b).a = G.a := by cases b <;> rfl
theorem keep_b (G : Gram) (b : Bool) : (G.keep b).b = G.b := by cases b <;> rfl

theorem to_keep (G : Gram) (b : Bool) : G.Covers (G.keep b) := by
  cases b
  · exact ⟨rfl,rfl,(Real.le_sqrt G.hc (mul_nonneg G.ha G.hb)).mpr G.bound⟩
  · exact .refl _

theorem Covers.keep (h : G.Covers H) (b : Bool) : (G.keep b).Covers (H.keep b) := by
  cases b
  · exact ⟨h.left,h.right,(congrArg Real.sqrt (congrArg₂ (· * ·) h.left h.right)).le⟩
  · exact h

theorem keep_zero (b : Bool) : (0 : Gram).keep b = 0 :=
  zero_of_diag (keep_a _ _) (keep_b _ _)

theorem keep_scale (G : Gram) (b : Bool) {x : ℝ} (h : 0 ≤ x) :
    (G.scale x h).keep b = (G.keep b).scale x h := by
  cases b
  · refine Gram.ext rfl rfl ?_
    change Real.sqrt (x*G.a*(x*G.b)) = x * Real.sqrt (G.a*G.b)
    rw [show x*G.a*(x*G.b) = x^2*(G.a*G.b) by ring,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq h]
  · rfl

theorem keep_rank_one (b : Bool) (h : G.c ^ 2 = G.a * G.b) : G.keep b = G := by
  cases b
  · exact Gram.ext rfl rfl ((congrArg Real.sqrt h.symm).trans (Real.sqrt_sq G.hc))
  · rfl

theorem erase_common (G : Gram) :
    G.erase.Realizes (labels (qubit (Real.sqrt G.a) 0) (qubit (Real.sqrt G.b) 0)) := by
  apply realizes_of_inner <;>
    simp only [labels,erase,ite_true,Bool.false_eq_true,ite_false,qubit_inner,Complex.conj_ofReal,
      map_zero,mul_zero,add_zero,← Complex.ofReal_mul,Real.mul_self_sqrt G.ha,
      Real.mul_self_sqrt G.hb,Real.sqrt_mul G.ha]

end Gram

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
