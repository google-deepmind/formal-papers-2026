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

public import Papers.quantum_learning_and_measurement.WordSpectralUniversal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Homogeneous amplitudes normalized on identical unitary inputs
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
    QuantumLearning.GatePair Real

variable {m : ℕ} {n q d : Type} [Fintype n] [DecidableEq n] [Fintype q] [Fintype d]
  {U V : Mat n} {A : Matrix q (Slots m n) ℂ}

/-- `homogeneous` is given by `WithLp.toLp 2 (A *ᵥ productKet m U)`. -/
def homogeneous (A : Matrix q (Slots m n) ℂ) (U : Mat n) : Ket q :=
  WithLp.toLp 2 (A *ᵥ productKet m U)

/-- `OnUnits` is given by `∀ X : Mat n, Xᴴ*X = 1 → ‖homogeneous A X‖ = 1`. -/
def OnUnits (A : Matrix q (Slots m n) ℂ) :=
  ∀ X : Mat n, Xᴴ*X = 1 → ‖homogeneous A X‖ = 1

omit [DecidableEq n] [Fintype q] in
lemma homo_phase (z : ℂ) :
    homogeneous A (z • V) = z^m • homogeneous A V := by
  have ht : productKet m (z • V) = z^m • productKet m V := by
    funext s
    simp [productKet,choiKet,Finset.prod_mul_distrib]
  ext i
  simp only [homogeneous,WithLp.ofLp_toLp,ht,Matrix.mulVec_smul,Pi.smul_apply,
    PiLp.smul_apply]

omit [DecidableEq n] in
theorem homo_band {f : ℝ → Mat n} {b : ℝ} (h : ∀ j k, Band b (fun t => f t j k)) :
    Band (m*b) (fun t => homogeneous A (f t)) := by
  apply ket_band
  intro j
  have ht (s : Slots m n) : Band (m*b) (fun t => productKet m (f t) s) := by
    have hk := prod_band (a:=fun _ : Fin m => b) (h:=fun i t => choiKet (f t) (s i))
      (fun i => h (s i).1 (s i).2) Finset.univ
    simpa only [productKet,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hk
  exact sum_band (g:=fun s t => A j s * productKet m (f t) s)
    (fun s => (ht s).const_mul _)

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
