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

public import Papers.quantum_learning_and_measurement.StopBridgeOpStack

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

variable {B : r → Matrix (b × e) (Slots m n × a) ℂ} {i : r}

omit [DecidableEq h] [Fintype a] in
omit [DecidableEq r] in
theorem other_rows_zero {Z : r → Matrix h a ℂ}
    (hs : ∑ j, (Z j)ᴴ * Z j = 1) (he : (Z i)ᴴ * Z i = 1)
    (j : r) (hj : j ≠ i) : Z j = 0 := by
  classical
  have ht : ∑ j ∈ univ.erase i, (Z j)ᴴ * Z j = 0 := by
    rw [sum_erase_eq_sub (mem_univ i),hs,he,sub_self]
  have hh := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    (Matrix.posSemidef_conjTranspose_mul_self (Z j)).nonneg)).mp ht
  exact Matrix.conjTranspose_mul_self_eq_zero.mp (hh j (mem_erase.mpr ⟨hj,mem_univ _⟩))

omit [DecidableEq b] [DecidableEq e] in
omit [DecidableEq r] in
theorem Normal.null_others (hb : Normal B) (hf : Sensor f A)
    (hn : Nᴴ * N = 1) (h0 : channelOutput (B i) (f 0) = N)
    (j : r) (hj : j ≠ i) : channelOutput (B j) (f 0) = 0 := by
  classical
  have hs := hb.stacked.output (hf.unitary 0)
  rw [stack_output,stack_gram] at hs
  exact other_rows_zero (i:=i) hs (by rw [h0,hn]) j hj

omit [DecidableEq e] [DecidableEq b] [DecidableEq a] [Fintype b] in
theorem zero_cross (Y : Matrix (b × e) a ℂ) :
    cross 0 Y = 0 ∧ cross Y 0 = 0 := by
  constructor <;> ext X i j <;> simp [cross_apply]

omit [DecidableEq e] in
omit [DecidableEq b] [DecidableEq r] in
theorem Normal.performs (hb : Normal B) (hf : Sensor f A) (hm : 0 < m)
    (hn : Nᴴ * N = 1) (h0 : channelOutput (B i) (f 0) = N)
    (hd : ∀ u X, HasDerivAt (fun x : ℝ => returned (B i) (f (Pi.single u x)) X) (D u X) 0) :
    Performs (stack B) f N D := by
  classical
  have hz := hb.null_others hf hn h0
  refine ⟨hb.stacked,?_,?_⟩
  · rw [stack_returned,sum_eq_single i _ (by simp),returned,h0]
    intro j _ hj
    rw [returned,hz j hj,(zero_cross _).1]
  intro u X
  have hi (j) := change_derivative (transfer_derivative (B j) hm hf u) X
  have he := HasDerivAt.fun_sum (u:=univ) (fun j _ => hi j)
  simp only [stack_returned,LinearMap.sum_apply]
  refine he.congr_deriv ?_
  rw [sum_eq_single i _ (by simp)]
  · exact (hi i).unique (hd u X)
  intro j _ hj
  rw [Pi.single_zero,hz j hj,changeMap,(zero_cross _).1,(zero_cross _).2]
  simp

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
