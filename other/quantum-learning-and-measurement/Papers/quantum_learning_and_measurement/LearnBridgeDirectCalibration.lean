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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectTesting
public import Papers.quantum_learning_and_measurement.LearnBridgeIdealMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The direct observation obstruction for the full operational calibration problem
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info.Direct

open Lines Bands Spectrum Wick
open Wick.Readout

variable {ι : Type} [Fintype ι] {M s g G a b : ℝ}

open Operational Calibration
variable {b₀ K ε p : ℝ} {r N : ℕ} {B : BinaryDevice}

namespace DCWindow
variable (h : DCWindow M b₀ K ε)
include h

open scoped Classical in
theorem ideal (i : ι) (hs : 0 < s) (hg : 0 < g) (hG : g ≤ G)
    (hK : dcScale M g < K) (hp : 1 / 2 < p) (hf : Ideal ι M s G ε p r N) :
    dcSample b₀ K p / ε^2 ≤ N := by
  have hc : Continuous (fun q : ℝ => dcSample b₀ K q / ε^2) := by
    unfold dcSample
    fun_prop
  refine le_of_tendsto (hc.continuousWithinAt (s := Set.Iio p) (x := p)).tendsto ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hp)] with q hq hq'
  simpa only [access,mul_one] using h.restricted hs hg hG hK hq' (hf.restrict i hq)

open scoped Classical in
theorem noisy_bound (i : ι) (hs : 0 < s) (hg : 0 < g) (hG : g ≤ G)
    (hK : dcScale M g < K) (hp : 1 / 2 < p)
    (hf : Accurate (noisy ι M s G B) G ε p r N) :
    dcSample b₀ K p / ε^2 ≤ N * B.κ :=
  h.restricted hs hg hG hK hp (hf.restrict i)

end DCWindow

open scoped Classical in
theorem dc_rate (i : ι) (hb : 0 < b₀) (hm : b₀ < M) (hs : 0 < s)
    (hg : 0 < g) (hG : g ≤ G) (hK : dcScale M g < K) (hp : 1 / 2 < p) :
    0 < dcSample b₀ K p ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ r N,
      (Ideal ι M s G ε p r N → dcSample b₀ K p / ε^2 ≤ N) ∧
      (∀ B, Accurate (noisy ι M s G B) G ε p r N → dcSample b₀ K p / ε^2 ≤ N * B.κ) := by
  have hk := (dcScale_pos M hg).trans hK
  refine ⟨dcSample_pos hb hk hp,?_⟩
  filter_upwards [dc_window hb hm hk] with ε h r N
  exact ⟨h.ideal i hs hg hG hK hp,fun _ => h.noisy_bound i hs hg hG hK hp⟩

open scoped Classical in
theorem dc_lower_bound (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ r N,
      (Ideal ι M s G ε p r N → c / ε^2 ≤ N) ∧
      (∀ B, Accurate (noisy ι M s G B) G ε p r N → c / ε^2 ≤ N * B.κ) :=
  ⟨_,dc_rate (Classical.arbitrary ι) (half_pos hm) (half_lt_self hm) hs hg le_rfl
    (lt_add_one (dcScale M G)) hp⟩


end QuantumLearning.Stationary.Info.Direct
end

end Papers.quantum_learning_and_measurement
