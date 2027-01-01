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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitSufficient

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}


/-- `Mass` is given by `(∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1`. -/
def Mass (f : Ω → ℝ) : Prop := (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1

/-- `aff` is given by `∑ i, √(f i) * √(g i)`. -/
def aff (f g : Ω → ℝ) := ∑ i, √(f i) * √(g i)

/-- `Hsq` is given by `∑ i, (√(f i) - √(g i))^2`. -/
def Hsq (f g : Ω → ℝ) := ∑ i, (√(f i) - √(g i))^2

/-- `bit` is given by `if i then p else 1-p`. -/
def bit (p : ℝ) (i : Bool) := if i then p else 1-p

lemma bit_mass (hp : p ∈ Set.Icc (0 : ℝ) 1) : Mass (bit p) := by
  refine ⟨fun i => ?_, by simp [bit]⟩
  cases i
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

variable {f g : Ω → ℝ}

lemma aff_nonneg (f g : Ω → ℝ) : 0 ≤ aff f g := Finset.sum_nonneg fun _ _ => by positivity

lemma root_cs (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    aff f g ≤ √(∑ i, f i) * √(∑ i, g i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(f i)) (fun i => √(g i))
  rw [← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => hf i))]
  apply Real.le_sqrt_of_sq_le
  simpa only [Real.sq_sqrt (hf _),Real.sq_sqrt (hg _)] using! h

lemma Mass.aff_le (hf : Mass f) (hg : Mass g) : aff f g ≤ 1 :=
  (root_cs hf.1 hg.1).trans_eq (by rw [hf.2,hg.2,Real.sqrt_one,one_mul])

lemma root_sq (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (√p - √q)^2 = (p+q) - 2*(√p*√q) := by
  nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hq]

lemma Mass.Hsq_eq (hf : Mass f) (hg : Mass g) : Hsq f g = 2 - 2 * aff f g := by
  simp only [Hsq,root_sq (hf.1 _) (hg.1 _),Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,hf.2,hg.2,aff]
  ring

lemma root_gap (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2 * (√p * √q) ≤ p + q := by
  linarith only [root_sq hp hq,sq_nonneg (√p - √q)]

lemma event_gap (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (p-q)^2 ≤ 4 * Hsq (bit p) (bit q) := by
  have he : (√p - √q)*(√p + √q) = p-q := by
    nlinarith only [Real.sq_sqrt hp.1,Real.sq_sqrt hq.1]
  have ha : √p + √q ≤ 2 := by
    linarith only [Real.sqrt_le_one.mpr hp.2,Real.sqrt_le_one.mpr hq.2]
  rw [← he,mul_pow,Hsq,Fintype.sum_bool]
  simp only [bit, Bool.false_eq_true, ↓reduceIte]
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2)
    (sq_nonneg (√p-√q)),sq_nonneg (√(1-p)-√(1-q))]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
