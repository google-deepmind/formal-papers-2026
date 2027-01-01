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

public import Papers.quantum_learning_and_measurement.ReceiverSkyLeafSquares

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A classical transcript has a product probability and a common majorant
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- `fringeTerm` is given by `1+(u*z).re`. -/
def fringeTerm (u z : ℂ) := 1+(u*z).re
/-- `likelihood` is given by `fringeTerm u z*fringeTerm v z*fringeTerm w z`. -/
def likelihood (u v w z : ℂ) := fringeTerm u z*fringeTerm v z*fringeTerm w z
/-- `charged` is given by `1+2*(P 1+P (-1))+(P Complex.I+P (-Complex.I))`. -/
def charged (P : ℂ → ℝ) :=
  1+2*(P 1+P (-1))+(P Complex.I+P (-Complex.I))

/-- `tripleMark` is given by `2*(u.re+v.re+w.re)+u.re*v.re*w.re+u.re*v.im*w.im+
u.im*v.re*w.im+u.im*v.im*w.re`. -/
def tripleMark (u v w : ℂ) :=
  2*(u.re+v.re+w.re)+u.re*v.re*w.re+u.re*v.im*w.im+
    u.im*v.re*w.im+u.im*v.im*w.re

theorem charged_eval (u v w : ℂ) :
    charged (likelihood u v w) =
     7+4*(u.re*v.re+u.re*w.re+v.re*w.re)+2*(u.im*v.im+u.im*w.im+v.im*w.im) := by
  simp [charged,likelihood,fringeTerm]
  ring

theorem leaf_weight {u v w : ℂ} (h : ‖u‖ = 1) (j : ‖v‖ = 1) (k : ‖w‖ = 1) :
    leafWeight (u+v+w) (pairSum u v w) (u*v*w) = 4*charged (likelihood u v w) := by
  have hz : ‖u*v*w‖ = 1 := by rw [norm_mul,norm_mul,h,j,k,one_mul,one_mul]
  have hc : ‖pairSum u v w‖ = ‖u+v+w‖ := by
    rw [← unit_reverse h j k,norm_mul,hz,one_mul,Complex.norm_conj]
  rw [leafWeight,hz,unit_reverse h j k,hc,charged_eval]
  have aux (x : ℂ) (hx : ‖x‖=1) : x.re*x.re+x.im*x.im=1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hx,one_pow]
  simp only [pairSum,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.mul_re,
    Complex.add_im]
  linear_combination 6*aux u h+6*aux v j+6*aux w k

theorem leaf_cross {u v w : ℂ} (h : ‖u‖ = 1) (j : ‖v‖ = 1) (k : ‖w‖ = 1) :
    leafCross (u+v+w) (pairSum u v w) (u*v*w) = 2*tripleMark u v w := by
  have aux (x : ℂ) (hx : ‖x‖=1) : x*conj x = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,hx];norm_num
  have ht : u*v*w*conj (pairSum u v w) = u+v+w := by
    simp only [pairSum,map_add,map_mul]
    linear_combination (w* (v*conj v)+v*(w*conj w))*aux u h+
      (w+u*(w*conj w))*aux v j+(v+u)*aux w k
  have he : pairSum u v w*conj (u+v+w) =
      2*(u+v+w)+(u*v*conj w+u*w*conj v+v*w*conj u) := by
    simp only [pairSum,map_add]
    linear_combination (v+w)*aux u h+(u+w)*aux v j+(u+v)*aux w k
  rw [leafCross,ht,he]
  simp only [tripleMark,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.conj_re,Complex.conj_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
