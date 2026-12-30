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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructGain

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
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]
variable {f g : Word k → ℝ} {a₀ : Fin k → ℝ}

lemma exp_tail (hs : 0 ≤ s) (hh : s ≤ 1 / 128) :
    Real.exp s - 1 - s ≤ s / 64 := by
  have h := Real.exp_bound_div_one_sub_of_interval hs (by linarith)
  have h1 : (1:ℝ) / (1-s) ≤ 1 + s + s/64 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-s)]
    nlinarith only [hs,mul_le_mul_of_nonneg_right hh hs]
  linarith only [h,h1]

lemma gain_scalar (hs : 0 ≤ s) (hh : s ≤ 1 / 128) :
    √s / 5 ≤ (√(s/3) - √(Real.exp s - 1 - s)) / 2 := by
  have h1 : √(Real.exp s - 1 - s) ≤ √s / 8 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,Real.sq_sqrt hs]
    linarith only [exp_tail hs hh]
  have h2 : 9/16 * √s ≤ √(s/3) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt hs]
    linarith only [hs]
  linarith only [h1,h2,Real.sqrt_nonneg s]

theorem gain_small (h : energy a₀ ≤ 1 / 128) : √(energy a₀) / 5 ≤ gain a₀ :=
  (gain_scalar (energy_nonneg a₀) h).trans (gain_lower a₀)

omit [Nonempty n] in
theorem gain_bound {d : ℕ → ℝ}
    (h : ∀ m ∈ l, Paired V X Y m (1 / 2) ((1 + d m) / 2)) (hl : l ∈ L)
    (hx : proc V X) (hy : proc V Y) :
    gain (d ∘ l.get) ≤ distance V L X Y := by
  rw [← gain_identity]
  refine (le_abs_self _).trans ?_
  exact trial_bound (p₀ := fun _ => 1/2) (p₁ := fun m => (1+d m)/2) h hl hx hy
    (detect_unit (d ∘ l.get))

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
