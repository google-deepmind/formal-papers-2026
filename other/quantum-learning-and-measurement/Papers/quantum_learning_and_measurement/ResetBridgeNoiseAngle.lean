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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Resolving the coherence bound at two angles
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Angle
open Finset Real

variable {ι : Type} [DecidableEq ι] {i j : ι} {a b : ι → ℝ} {S : Finset ι}


/-- `retained` is given by `∏ i ∈ S, cos (a i)`. -/
def retained (S : Finset ι) (a : ι → ℝ) := ∏ i ∈ S, cos (a i)
/-- `gain` is given by `∑ i ∈ S, sin (a i) * retained (S.erase i) a`. -/
def gain (S : Finset ι) (a : ι → ℝ) :=
  ∑ i ∈ S, sin (a i) * retained (S.erase i) a
/-- `squareSum` is given by `∑ i ∈ S, a i ^ 2`. -/
def squareSum (S : Finset ι) (a : ι → ℝ) := ∑ i ∈ S, a i ^ 2
/-- `region` is given by `{a : ι → ℝ | ∀ i, a i ∈ Set.Icc 0 (arccos v)}`. -/
def region (ι : Type) (v : ℝ) := {a : ι → ℝ | ∀ i, a i ∈ Set.Icc 0 (arccos v)}

omit [DecidableEq ι] in
lemma cos_nonneg (hv : 0 ≤ v) (h : a ∈ region ι v) (i : ι) : 0 ≤ cos (a i) :=
  cos_nonneg_of_mem_Icc ⟨by linarith only [(h i).1,Real.pi_pos],
    (h i).2.trans (arccos_le_pi_div_two.mpr hv)⟩

omit [DecidableEq ι] in
lemma sin_nonneg (h : a ∈ region ι v) (i : ι) : 0 ≤ sin (a i) :=
  sin_nonneg_of_nonneg_of_le_pi (h i).1 ((h i).2.trans (arccos_le_pi _))

lemma gain_nonneg (hv : 0 ≤ v) (h : a ∈ region ι v) (S : Finset ι) :
    0 ≤ gain S a := sum_nonneg fun i _ =>
  mul_nonneg (sin_nonneg h i) (prod_nonneg fun j _ => cos_nonneg hv h j)

theorem gain_insert (hi : i ∉ S) (a : ι → ℝ) :
    gain (insert i S) a = sin (a i)*retained S a + cos (a i)*gain S a := by
  rw [gain,gain,sum_insert hi,erase_insert hi,mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hn : i ≠ j := fun he => hi (he.symm ▸ hj)
  have he : i ∉ S.erase j := fun hu => hi (mem_of_mem_erase hu)
  rw [erase_insert_of_ne hn,retained,prod_insert he,retained,mul_left_comm]

theorem pair (hi : i ∉ S) (hj : j ∉ S) (hn : i ≠ j) (a : ι → ℝ) :
    gain (insert i (insert j S)) a =
      sin (a i+a j)*retained S a + cos (a i)*cos (a j)*gain S a := by
  rw [gain_insert (show i ∉ insert j S by simp [hn,hi]),gain_insert hj,retained,
    prod_insert hj,sin_add,retained]
  ring

omit [DecidableEq ι] in
lemma retained_congr (h : ∀ i ∈ S, a i = b i) : retained S a = retained S b :=
  prod_congr rfl fun i hi => congrArg cos (h i hi)

lemma gain_congr (h : ∀ i ∈ S, a i = b i) : gain S a = gain S b := by
  refine sum_congr rfl fun i hi => ?_
  rw [h i hi,retained_congr (a:=a) (b:=b) (S:=S.erase i) (fun j hj => h j (mem_of_mem_erase hj))]

theorem midpoint (x y : ℝ) : cos x*cos y ≤ cos ((x+y)/2)*cos ((x+y)/2) := by
  have h := cos_two_mul ((x+y)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_add] at h
  have he := cos_le_one (x-y)
  rw [cos_sub] at he
  linarith only [h,he]

end Angle
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
