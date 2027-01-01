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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqMoments
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every fixed coherent response is Cauchy on this same subsequence
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh

universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

open scoped Classical in
theorem add {I : Type*} (s : Finset I) (f : ℕ → I → ℂ)
    (hf : ∀ i, CauchySeq (fun n => f n i)) :
    CauchySeq (fun n => ∑ i ∈ s, f n i) := by
  choose g hg using fun i => cauchySeq_tendsto_of_complete (hf i)
  exact (tendsto_finsetSum (f := fun i n => f n i) s (fun i _ => hg i)).cauchySeq

open scoped Classical in
theorem total (f : ℕ → ℕ → ℂ) (hf : ∀ i, CauchySeq (fun n => f n i))
    (g : ℕ → ℝ) (hg : Summable g) (h : ∀ n i, ‖f n i‖ ≤ g i) :
    CauchySeq (fun n => ∑' i, f n i) := by
  choose a ha using fun i => cauchySeq_tendsto_of_complete (hf i)
  exact (tendsto_tsum_of_dominated_convergence (f := f) hg ha (Eventually.of_forall h)).cauchySeq

open scoped Classical in
theorem Moments.layer (hm : Moments T M z) (W : Weight) (k : ℕ) :
    CauchySeq (fun n => W.layer T (M (z n)).bath k) := by
  refine add _ _ fun q => add _ _ fun K => add _ _ fun J => ?_
  refine hm q (k-q) K J (W.eval K J) ?_
  have hi : IntegrableOn (fun _ => (1:ℝ)) (simplex T q ×ˢ simplex T (k-q)) volume :=
    integrableOn_const (double_finite _ _ _)
  exact hi.mono' (W.measurable K J).aestronglyMeasurable
    (Eventually.of_forall (W.bounded K J))

open scoped Classical in
theorem Moments.response (hm : Moments T M z) (ha : 0 < a) (ht : 0 ≤ T) (W : Weight) :
    CauchySeq (fun n => W.response T (M (z n)).bath) :=
  total _ (hm.layer W) _ (majorant_sum 1 (6*a*T)).summable (fun _ => W.layer_bound ha ht _)

open scoped Classical in
theorem Moments.trial (hm : Moments T M z) (ha : 0 < a) (ht : 0 ≤ T) (S : Trial) :
    CauchySeq (fun n => S.read T (M (z n)).bath) := by
  have h := hm.response ha ht S.setting.weight
  simp_rw [← S.setting.born_response ha ht] at h
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete h
  exact (Complex.continuous_re.continuousAt.tendsto.comp hc).cauchySeq


end Subsequence
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
