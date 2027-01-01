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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructCut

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

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}


/-- `affinity` is given by `aff (bit p) (bit q)`. -/
def affinity (p q : ℝ) := aff (bit p) (bit q)
/-- `middle` is given by `√p * √q / affinity p q`. -/
def middle (p q : ℝ) := √p * √q / affinity p q

lemma affinity_eq (p q : ℝ) : affinity p q = √p * √q + √(1-p)*√(1-q) := by
  rw [affinity, aff, Fintype.sum_bool]
  rfl

lemma affinity_pos (hp : 0 < p) (hq : 0 < q) : 0 < affinity p q := by
  rw [affinity_eq]
  positivity

lemma middle_mem (hp : 0 < p) (hq : 0 < q) : middle p q ∈ Set.Icc (0:ℝ) 1 := by
  have h := affinity_pos hp hq
  refine ⟨div_nonneg (by positivity) h.le, (div_le_one h).mpr ?_⟩
  rw [affinity_eq]
  exact le_add_of_nonneg_right (by positivity)

lemma middle_identity (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    affinity p q * ((1 - middle p q)*a + middle p q*b) =
    √(1-p)*√(1-q)*a + √p*√q*b := by
  have hm : affinity p q * middle p q = √p*√q := mul_div_cancel₀ _ (affinity_pos hp hq).ne'
  rw [mul_add,← mul_assoc, ← mul_assoc _ _ b, hm, mul_sub, mul_one, hm,
    affinity_eq,add_sub_cancel_left]

lemma binary_geometric {x y z w : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    √(1-p)*√(1-q)*(√x * √y) + √p*√q*(√z*√w) ≤
      √((1-p)*x + p*z) * √((1-q)*y + q*w) := by
  let f := fun i : Bool => if i then (1-p)*x else p*z
  let g := fun i : Bool => if i then (1-q)*y else q*w
  have hf (i) : 0 ≤ f i := by
    cases i
    · exact mul_nonneg hp.1 hz
    · exact mul_nonneg (sub_nonneg.mpr hp.2) hx
  have hg (i) : 0 ≤ g i := by
    cases i
    · exact mul_nonneg hq.1 hw
    · exact mul_nonneg (sub_nonneg.mpr hq.2) hy
  have h := root_cs hf hg
  simp only [aff,Fintype.sum_bool,f,g,↓reduceIte,Bool.false_eq_true,
    Real.sqrt_mul hp.1,Real.sqrt_mul hq.1,Real.sqrt_mul (sub_nonneg.mpr hp.2),
    Real.sqrt_mul (sub_nonneg.mpr hq.2)] at h
  exact (le_of_eq (by ring)).trans h

/-- `overlay` is given by `fun i => if i.val < j then A else T i`. -/
def overlay (j : ℕ) (A : Mat n) (T : Batch n k) : Batch n k :=
  fun i => if i.val < j then A else T i

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma overlay_step (j : Fin k) (A B : Mat n) (T : Batch n k) :
    overlay j.val A (Function.update T j B) = Function.update (overlay j.val A T) j B := by
  ext i
  by_cases he : i = j
  · subst i; simp [overlay]
  simp only [overlay,Function.update_of_ne he]

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma overlay_succ (j : Fin k) (A : Mat n) (T : Batch n k) :
    overlay (j.val+1) A T = Function.update (overlay j.val A T) j A := by
  funext i
  by_cases he : i = j
  · subst i; simp [overlay]
  rw [Function.update_of_ne he]
  simp only [overlay,show (i.val < j.val + 1) = (i.val < j.val) from propext (by omega)]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
