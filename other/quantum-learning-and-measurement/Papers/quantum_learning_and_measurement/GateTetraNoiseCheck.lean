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

public import Papers.quantum_learning_and_measurement.GateTetraDigits

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two rational powers in the bounds under faults
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

private lemma finishNoiseCheck {x l u : ℝ} {n : ℕ} (h : covers x n l u) (r s : ℝ) (hl : r < l) (hu
    : u < s) :
    r < x^n ∧ x^n < s := ⟨hl.trans_le h.2.1,h.2.2.trans_lt hu⟩

theorem noise_cap : 0.46 < (0.99992254:ℝ)^10000 ∧ (0.99992254:ℝ)^10000 < 0.465 := by
  have z1 := covers_first 0.99992254 (by norm_num)
  have z2 : covers 0.99992254 2 0.99984508600005 0.99984508600006 :=
    covers_mul z1 z1 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z4 : covers 0.99992254 4 0.99969019599844 0.99969019599847 :=
    covers_mul z2 z2 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z3 : covers 0.99992254 3 0.99976763799968 0.99976763799970 :=
    covers_mul z1 z2 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z5 : covers 0.99992254 5 0.99961275999585 0.99961275999589 :=
    covers_mul z2 z3 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z9 : covers 0.99992254 9 0.99930307596279 0.99930307596287 :=
    covers_mul z4 z5 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z10 : covers 0.99992254 10 0.99922566994652 0.99922566994661 :=
    covers_mul z5 z5 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z19 : covers 0.99992254 19 0.99852928555853 0.99852928555871 :=
    covers_mul z9 z10 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z20 : covers 0.99992254 20 0.99845193948007 0.99845193948026 :=
    covers_mul z10 z10 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z39 : covers 0.99992254 39 0.99698350179356 0.99698350179394 :=
    covers_mul z19 z20 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z78 : covers 0.99992254 78 0.99397610284854 0.99397610284931 :=
    covers_mul z39 z39 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z156 : covers 0.99992254 156 0.98798849303397 0.98798849303551 :=
    covers_mul z78 z78 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z312 : covers 0.99992254 312 0.97612126236753 0.97612126237058 :=
    covers_mul z156 z156 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z40 : covers 0.99992254 40 0.99690627545151 0.99690627545190 :=
    covers_mul z20 z20 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z79 : covers 0.99992254 79 0.99389910945962 0.99389910946039 :=
    covers_mul z39 z40 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z157 : covers 0.99992254 157 0.98791196344530 0.98791196344684 :=
    covers_mul z78 z79 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z313 : covers 0.99992254 313 0.97604565201455 0.97604565201760 :=
    covers_mul z156 z157 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z625 : covers 0.99992254 625 0.95273891397278 0.95273891397874 :=
    covers_mul z312 z313 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z1250 : covers 0.99992254 1250 0.90771143819803 0.90771143820939 :=
    covers_mul z625 z625 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z2500 : covers 0.99992254 2500 0.82394005503553 0.82394005505616 :=
    covers_mul z1250 z1250 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z5000 : covers 0.99992254 5000 0.67887721429195 0.67887721432595 :=
    covers_mul z2500 z2500 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z10000 : covers 0.99992254 10000 0.46087427208479 0.46087427213097 :=
    covers_mul z5000 z5000 _ _ (by norm_num) (by norm_num) (by norm_num)
  exact finishNoiseCheck z10000 0.46 0.465 (by norm_num) (by norm_num)

theorem noise_floor : 1.10 < (1.00001:ℝ)^10000 ∧ (1.00001:ℝ)^10000 < 1.12 := by
  have z1 := covers_first 1.00001 (by norm_num)
  have z2 : covers 1.00001 2 1.00002000010000 1.00002000010000 :=
    covers_mul z1 z1 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z4 : covers 1.00001 4 1.00004000060000 1.00004000060001 :=
    covers_mul z2 z2 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z3 : covers 1.00001 3 1.00003000030000 1.00003000030001 :=
    covers_mul z1 z2 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z5 : covers 1.00001 5 1.00005000100000 1.00005000100002 :=
    covers_mul z2 z3 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z9 : covers 1.00001 9 1.00009000360007 1.00009000360011 :=
    covers_mul z4 z5 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z10 : covers 1.00001 10 1.00010000450010 1.00010000450015 :=
    covers_mul z5 z5 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z19 : covers 1.00001 19 1.00019001710093 1.00019001710103 :=
    covers_mul z9 z10 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z20 : covers 1.00001 20 1.00020001900110 1.00020001900121 :=
    covers_mul z10 z10 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z39 : covers 1.00001 39 1.00039007410906 1.00039007410928 :=
    covers_mul z19 z20 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z78 : covers 1.00001 78 1.00078030037593 1.00078030037638 :=
    covers_mul z39 z39 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z156 : covers 1.00001 156 1.00156120962053 1.00156120962144 :=
    covers_mul z78 z78 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z312 : covers 1.00001 312 1.00312485661653 1.00312485661837 :=
    covers_mul z156 z156 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z40 : covers 1.00001 40 1.00040007800980 1.00040007801003 :=
    covers_mul z20 z20 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z79 : covers 1.00001 79 1.00079030817893 1.00079030817939 :=
    covers_mul z39 z40 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z157 : covers 1.00001 157 1.00157122523262 1.00157122523354 :=
    covers_mul z78 z79 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z313 : covers 1.00001 313 1.00313488786509 1.00313488786694 :=
    covers_mul z156 z157 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z625 : covers 1.00001 625 1.00626954055670 1.00626954056041 :=
    covers_mul z312 z313 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z1250 : covers 1.00001 1250 1.01257838825219 1.01257838825966 :=
    covers_mul z625 z625 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z2500 : covers 1.00001 2500 1.02531499235540 1.02531499237054 :=
    covers_mul z1250 z1250 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z5000 : covers 1.00001 5000 1.05127083354875 1.05127083357981 :=
    covers_mul z2500 z2500 _ _ (by norm_num) (by norm_num) (by norm_num)
  have z10000 : covers 1.00001 10000 1.10517036547028 1.10517036553559 :=
    covers_mul z5000 z5000 _ _ (by norm_num) (by norm_num) (by norm_num)
  exact finishNoiseCheck z10000 1.10 1.12 (by norm_num) (by norm_num)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
