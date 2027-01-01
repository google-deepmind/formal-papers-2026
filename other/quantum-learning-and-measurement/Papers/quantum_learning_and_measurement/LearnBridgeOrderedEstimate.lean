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

public import Papers.quantum_learning_and_measurement.LearnBridgeAmplitude
public import Papers.quantum_learning_and_measurement.LearnBridgeOrder
public import Papers.quantum_learning_and_measurement.LearnBridgeWindow

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The global moment estimate on ordered subsets of a Lebesgue cube
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh ProductTest

/-- Abbreviation for `Fin n → ℝ`. -/
abbrev Times (n : ℕ) := Fin n → ℝ
/-- Abbreviation for `Ops (fun _ : Fin n => ℝ) E`. -/
abbrev TimeOps (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Ops (fun _ : Fin n => ℝ) E

variable {n k : ℕ} {T a δ D : ℝ} {R : Relations n}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : TimeOps n E} {B : TimeOps n F} {v w : E} {v' w' : F}

/-- `overTime` is given by `∫ x in timeCube T n, restricted R (fun t => ‖H t‖) x`. -/
def overTime (T : ℝ) (R : Relations n) (H : Times n → ℂ) :=
  ∫ x in timeCube T n, restricted R (fun t => ‖H t‖) x

/-- `WindowData` is given by `∀ (j : ℕ) (r : Cells n (2^j)), Function.Injective r → Ordered R r →
Probed (distribution T r) H (step T (2^j)) D δ`. -/
def WindowData (T D δ : ℝ) (R : Relations n) (H : Times n → ℂ) :=
  ∀ (j : ℕ) (r : Cells n (2^j)), Function.Injective r → Ordered R r →
    Probed (distribution T r) H (step T (2^j)) D δ

theorem ordered_estimate (hn : 1 ≤ n) (ha : 0 < a) (hT : 0 < T)
    (hA : Limited A a) (hm : StrongOps A) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hB : Limited B a) (hm' : StrongOps B) (hv' : ‖v'‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (ho : WindowData T D δ R (fun x => amp A v w x - amp B v' w' x))
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hk₁ : 0 < k) (hk : 2 * Real.exp (2 * D) / 2 ^ k ≤ δ) :
    overTime T R (fun x => amp A v w x - amp B v' w' x) ≤
      (1+2*(n.choose 2 : ℝ)*k) *
        (localConstant n * a^(n-1) * k * δ^(1/(n : ℝ))) * T^(n-1) +
      (n.choose 2 : ℝ) * (2*a^n) * T^n / 2^k := by
  have hc := localConstant_pos n
  have hi := ((amp_measurable ha hA hm v w).sub (amp_measurable ha hB hm' v' w')).norm
  have hu := difference_size ha.le hA hv hw hB hv' hw'
  refine dyadic_bound hn hT (by positivity) (restricted_measurable R hi)
    (restricted_nonneg R (fun _ => norm_nonneg _)) (restricted_le R hu (by positivity)) ?_ k
  intro j r hr
  have hmj : 0 < 2^j := by positivity
  have hs := step_pos hT hmj
  apply restrict_mass hT hr (by positivity)
  intro hR
  have : ∀ i, IsProbabilityMeasure (distribution T r i) := distribution_prob hT hmj r
  rw [mass, box_integral hT hmj]
  exact window hn ha hA hm hv hw hB hm' hv' hw' (ho _ _ hr hR) hs hD hδ hk₁ hk


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
