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

public import Papers.quantum_learning_and_measurement.LearnBridgeOrderedEstimate
public import Papers.quantum_learning_and_measurement.LearnBridgeRateLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Quantitative prediction of ordered moments from analytic probe data
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh ProductTest

variable {n k : ℕ} {T a δ D : ℝ} {R : Relations n}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : TimeOps n E} {B : TimeOps n F} {v w : E} {v' w' : F}

theorem WindowData.mono {ε : ℝ} {H : Times n → ℂ}
    (ho : WindowData T D δ R H) (hδε : δ ≤ ε) : WindowData T D ε R H := by
  intro j r hr he g hg
  obtain ⟨p, hp, hh⟩ := ho j r hr he g hg
  refine ⟨p, ⟨hp.1, ?_⟩, hh⟩
  intro x hx
  have h := mul_le_mul_of_nonneg_left hδε zero_le_two
  exact ⟨(hp.2 x hx).1.trans h, (hp.2 x hx).2.trans h⟩

theorem overTime_nonneg (T : ℝ) (R : Relations n) (H : Times n → ℂ) :
    0 ≤ overTime T R H := integral_nonneg (restricted_nonneg R (fun _ => norm_nonneg _))

theorem overTime_eq (T : ℝ) (R : Relations n) (H : Times n → ℂ) :
    overTime T R H = ∫ x in timeCube T n ∩ allowed R, ‖H x‖ := by
  rw [overTime, restricted, integral_indicator (allowed_measurable _),
    Measure.restrict_restrict (allowed_measurable _), Set.inter_comm]

theorem ordered_rate (hn : 1 ≤ n) (ha : 0 < a) (hT : 0 < T)
    (hA : Limited A a) (hm : StrongOps A) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hB : Limited B a) (hm' : StrongOps B) (hv' : ‖v'‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (ho : WindowData T D δ R (fun x => amp A v w x - amp B v' w' x))
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    overTime T R (fun x => amp A v w x - amp B v' w' x) ≤
      price a T D ^ n * L δ ^ 2 * δ^(1/(n : ℝ)) := by
  have hu (ε : ℝ) (h : δ ≤ ε) (hε : 0 < ε) (hε' : ε ≤ 1) :
      overTime T R (fun x => amp A v w x - amp B v' w' x) ≤
        price a T D ^ n * L ε ^ 2 * ε^(1/(n : ℝ)) := by
    obtain ⟨k,hk₁,hk₂,hk₃,hk₄⟩ := cutoff hD hε hε'
    exact (ordered_estimate hn ha hT hA hm hv hw hB hm' hv' hw' (ho.mono h)
      hD hε.le hk₁ hk₃).trans (combined ha.le hT.le hε hε' hn hk₁ hk₂ hk₄)
  rcases hδ.eq_or_lt with he | h
  · subst δ
    have hh := rate_force_zero (price a T D) hn
      (overTime_nonneg T R (fun x => amp A v w x - amp B v' w' x))
      (fun ε hε hε' => hu ε hε.le hε hε')
    rw [hh, Real.zero_rpow (by positivity : 1/(n : ℝ) ≠ 0), mul_zero]
  exact hu _ le_rfl h hδ'


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
