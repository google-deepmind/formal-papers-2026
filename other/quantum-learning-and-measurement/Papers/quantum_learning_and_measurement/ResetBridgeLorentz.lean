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

public import Papers.quantum_learning_and_measurement.ResetBridgeMarker

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Scalar form of the two eigenvalues in the quadratic comparison

The Gram determinant of three vectors gives the required trace bound
without choosing a diagonalizing frame.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P Q : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


/-- `pairing` is given by `G.mass*P.mass-G.link*P.link-G.bias*P.bias`. -/
def pairing (G P : Gram) := G.mass*P.mass-G.link*P.link-G.bias*P.bias
/-- `radius` is given by `Real.sqrt (pairing G P^2 - G.gap^2*P.gap^2)`. -/
def radius (G P : Gram) := Real.sqrt (pairing G P^2 - G.gap^2*P.gap^2)

lemma pair_positive (G P : Gram) : G.gap*P.gap ≤ pairing G P := by
  have h := Face.three_coordinates G.mass_nonneg P.mass_nonneg
    (show G.link^2+G.bias^2+G.gap^2 ≤ G.mass^2 by linarith only [G.gap_sq])
    (show P.link^2+P.bias^2+P.gap^2 ≤ P.mass^2 by linarith only [P.gap_sq])
  unfold pairing
  linarith only [h]

lemma radius_sq (G P : Gram) :
    radius G P^2 = pairing G P^2-G.gap^2*P.gap^2 := by
  rw [radius,Real.sq_sqrt]
  rw [← mul_pow]
  exact sub_nonneg.mpr (pow_le_pow_left₀
    (mul_nonneg G.gap_nonneg P.gap_nonneg) (pair_positive G P) _)

lemma radius_le (G P : Gram) : radius G P ≤ pairing G P := by
  have h := (mul_nonneg G.gap_nonneg P.gap_nonneg).trans (pair_positive G P)
  exact le_of_sq_le_sq ((radius_sq _ _).trans_le (sub_le_self _ (by positivity))) h

lemma radius_split (h : G.Split P Q) :
    pairing G P+pairing G Q = G.gap^2 ∧ radius G P = radius G Q := by
  obtain ⟨hm,hd,hx⟩ := Gram.split_iff.mp h
  constructor
  · rw [G.gap_sq,pairing,pairing,hm,hd,hx]
    ring
  · unfold radius
    congr 1
    rw [G.gap_sq,P.gap_sq,Q.gap_sq,pairing,pairing,hm,hd,hx]
    ring

/-- `spreadSq` is given by `f.fee G ^ 2 + (f.B^2+f.E^2-f.A^2)*G.gap^2`. -/
def spreadSq (f : Face) (G : Gram) :=
  f.fee G ^ 2 + (f.B^2+f.E^2-f.A^2)*G.gap^2

lemma determinant (f : Face) (G P : Gram) :
    spreadSq f G * (radius G P)^2 -
      (G.gap^2*f.fee P - f.fee G*pairing G P)^2 =
    G.gap^2 * (f.A*(G.link*P.bias-G.bias*P.link) -
      f.B*(G.mass*P.bias-G.bias*P.mass)+f.E*(G.mass*P.link-G.link*P.mass))^2 := by
  rw [radius_sq,spreadSq,G.gap_sq,P.gap_sq,pairing,Face.fee,Face.fee,Face.amount,Face.amount]
  ring

lemma trace_bound {f : Face} {s : ℝ} (hs : 0 ≤ s) (h : spreadSq f G ≤ s ^ 2) (P : Gram) :
    G.gap^2*f.fee P ≤ f.fee G*pairing G P + s*radius G P := by
  rw [← sub_le_iff_le_add']
  apply le_of_sq_le_sq _ (mul_nonneg hs (Real.sqrt_nonneg _))
  rw [mul_pow]
  have hd := determinant f G P
  exact (sub_nonneg.mp (le_trans (by positivity) hd.symm.le)).trans
    (mul_le_mul_of_nonneg_right h (sq_nonneg _))

end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
