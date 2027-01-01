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

public import Papers.quantum_learning_and_measurement.ParityGateMarginals

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The deterministic marginals of the sharp parity bound
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

lemma cost_first (i j : D) :
    (∑ r : D, earlier (r,i) (r,j)) = (1:G) i j * (b:ℂ) := by
  obtain ⟨xx,yy,zz,_⟩ := gate_products
  obtain ⟨xs,ys,zs⟩ := gate_stars
  simp only [earlier,pureChoi,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
    ← Finset.mul_sum,Finset.sum_add_distrib,first_cross,xs,ys,zs,xx,yy,Matrix.neg_mul,
    zz,neg_neg,Matrix.conjTranspose_one,Matrix.one_mul,one_swap i j,b,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_add]
  ring

lemma cost_second (u v : Port) (i j : D) :
    (∑ r : D, upper (u,(r,i)) (v,(r,j))) = (1:G) i j * earlier u v := by
  obtain ⟨xx,yy,zz,xy,yx,_⟩ := gate_products
  obtain ⟨xs,ys,zs⟩ := gate_stars
  rw [upper,raysP,raysM,add_outer,sub_outer,earlier]
  simp only [xi,ix,yz,zy,pureChoi,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    smul_eq_mul,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,next_cross,
    xs,ys,zs,xx,yy,xy,yx,Matrix.neg_mul,zz,neg_neg,Matrix.conjTranspose_one,Matrix.one_mul,
    Matrix.mul_one,Matrix.neg_apply,one_swap i j]
  ring

theorem upper_trace : preceding (b:ℂ) upper earlier := ⟨cost_first,cost_second⟩

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
