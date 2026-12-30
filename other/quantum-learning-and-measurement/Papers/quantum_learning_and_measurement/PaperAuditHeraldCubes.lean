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

public import Papers.quantum_learning_and_measurement.GateTetraOptimal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integer identities for one and three traversals of the unknown gate
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `base3` is given by
`!![12890169,-11597400,115637400;115637400,12890169,-11597400;-11597400,115637400,12890169]`. -/
def base3 : Matrix D D ℤ :=
  !![12890169,-11597400,115637400;115637400,12890169,-11597400;-11597400,115637400,12890169]

/-- `raw3` is given by `signs g i * signs g j * base3 i j`. -/
def raw3 (g : Label) (i j : D) : ℤ := signs g i * signs g j * base3 i j

lemma cube_raw : ∀ g : Label, ∀ i j : D,
    ∑ k : D, (∑ l : D, raw g i l * raw g l k) * raw g k j = raw3 g i j := by
  decide +kernel

lemma cube (g : Label) (i j : D) :
    (gate g * gate g * gate g) i j = (raw3 g i j : ℂ)/489^3 := by
  have hh := congrArg (fun z : ℤ => (z:ℂ)) (cube_raw g i j)
  push_cast at hh
  simp only [Matrix.mul_apply,gate,Matrix.of_apply,div_mul_div_comm,
    ← Finset.sum_div]
  simp only [Fin.sum_univ_three] at hh ⊢
  linear_combination hh / 489^3

lemma first_norm : ∀ g k : Label, ∑ i : Port, raw g i.1 i.2 * raw k i.1 i.2 =
    if g = k then 717363 else 483379 := by decide +kernel

lemma third_norm : ∀ g k : Label, ∑ i : Port, raw3 g i.1 i.2 * raw3 k i.1 i.2 =
    if g = k then 41017993267105683 else -13008038594974317 := by decide +kernel

lemma mixed_norm : ∀ g k : Label, ∑ i : Port, raw g i.1 i.2 * raw3 k i.1 i.2 =
    if g = k then 90549144675 else -8269760925 := by decide +kernel

lemma mixed_cancel (g k : Label) :
    ∑ i : Port, raw3 g i.1 i.2 * raw k i.1 i.2 =
    ∑ i : Port, raw g i.1 i.2 * raw3 k i.1 i.2 := by
  simp_rw [mul_comm (raw3 _ _ _)]
  rw [mixed_norm,mixed_norm]
  by_cases h : g = k
  · subst k; rfl
  rw [ite_eq_right (Ne.symm h),ite_eq_right h]

end QuantumLearning.GateTetra.Herald
end

end Papers.quantum_learning_and_measurement
