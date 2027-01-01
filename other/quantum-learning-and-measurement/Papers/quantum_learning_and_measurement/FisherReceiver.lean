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

public import Papers.quantum_learning_and_measurement.FisherThirty

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realization of a regular finite experiment by a causal tester and a POVM
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable {Ω : Type} [Fintype Ω]

/-- Factor a full-rank tester total through its specified square realization. -/
theorem factor_povm {Y : Ω → Mat n} {L : Mat n}
    (hy : ∀ j, (Y j).PosSemidef) (ht : (∑ j, Y j).PosDef) (hl : Lᴴ * L = ∑ j, Y j) :
    ∃ E : Ω → Mat n, (∀ j, (E j).PosSemidef) ∧ (∑ j, E j) = 1 ∧
      ∀ j, Lᴴ*E j*L = Y j := by
  have hu : IsUnit L.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_right (x := Lᴴ) (hl.symm ▸ ht.isUnit)
  let E := fun j => L⁻¹ᴴ * Y j * L⁻¹
  refine ⟨E,fun j => (hy j).conjTranspose_mul_mul_same L⁻¹,?_,?_⟩
  · unfold E
    rw [← Matrix.sum_mul,← Matrix.mul_sum,← hl,← Matrix.mul_assoc,← conjTranspose_mul,
      Matrix.mul_nonsing_inv L hu,conjTranspose_one,Matrix.one_mul,Matrix.mul_nonsing_inv L hu]
  intro j
  unfold E
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,Matrix.nonsing_inv_mul L hu,
    conjTranspose_one,Matrix.one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul L hu,Matrix.mul_one]

open QuantumLearning.CombFactor

variable {P : List Port}

/-- `observed` is given by `(trace ((T.run c z)ᴴ*E*T.run c z)).re`. -/
def observed (T : Tester P (history P)) (E : Sq P ℂ) (c : Circuit P) (z : ℂ) : ℝ :=
  (trace ((T.run c z)ᴴ*E*T.run c z)).re

theorem observed_eq {T : Tester P (history P)} {E G : Sq P ℂ}
    (he : T.wiresᴴ * E * T.wires = (outputDim P : ℂ) • G) (c : Circuit P) (z : ℂ) :
    observed T E c z = rp G (c.scaled z) := by
  rw [observed,Tester.run_eq,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ _ E,
    Matrix.mul_assoc _ _ T.wires,he,rp,Circuit.scaled,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,trace_smul,trace_smul,← Matrix.mul_assoc G,trace_mul_cycle,
    trace_mul_cycle (c.amplitude z) _ G]

theorem regular_receiver {G : Ω → Sq P ℂ} (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hg : ∀ j, (G j).PosSemidef) (hf : tester (portSpace P) (∑ j, G j))
    (hfloor : testerFloor (history P) ≤ ∑ j, G j) :
    ∃ (T : Tester P (history P)) (E : Ω → Sq P ℂ),
      (∀ j, (E j).PosSemidef) ∧ (∑ j, E j) = 1 ∧
      ∀ j c z, observed T (E j) c z = rp (G j) (c.scaled z) := by
  let _ := history_nonempty P ha ho
  obtain ⟨T,ht⟩ := portTester_realized ha ho hf
  let Y := fun j => (outputDim P : ℂ) • G j
  have hs : ∑ j, Y j = (outputDim P : ℂ) • ∑ j, G j := by rw [Finset.smul_sum]
  have hy : ∀ j, (Y j).PosSemidef := fun j => (hg j).smul (by positivity)
  have hp : (∑ j, Y j).PosDef := by
    rw [hs]
    exact (regular_posDef (V := portSpace P) ⟨hf,hfloor⟩).smul (by positivity)
  obtain ⟨E,he,h1,hw⟩ := factor_povm (L := T.wires) hy hp (ht.trans hs.symm)
  exact ⟨T,E,he,h1,fun j => observed_eq (hw j)⟩

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
