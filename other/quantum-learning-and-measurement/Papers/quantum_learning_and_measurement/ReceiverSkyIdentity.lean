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

public import Papers.quantum_learning_and_measurement.ReceiverSkyReversal
public import Papers.quantum_learning_and_measurement.ReceiverSkyResidual
public import Papers.quantum_learning_and_measurement.ReceiverSkySeparate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Which pairs cross determines the field even when their number does not
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Tidal.Flow MeasureTheory

lemma same_ceiling (last p q : ℝ) : (runAt last p).ξ = (runAt last q).ξ := by
  rw [Uniform.Run.ξ,Uniform.Run.ξ,same_span last p q,same_size last p q]

theorem separate_fields {last p q : ℝ} (h : record (middleAt last p) ≠ record (middleAt last q)) :
    (∀ z : ℂ, z ≠ 0 → (runAt last p).endpoint z ≠ (runAt last q).endpoint z) ∧
    ∀ r : ℝ, 0 < r → 0 < volume ((runAt last p).meets r \ (runAt last q).meets r) := by
  let P := runAt last p
  let Q := runAt last q
  let W := runAt last (gapPhase p q)
  have hg := gap_positive (e:=last-finish) (p:=p) (q:=q) h
  have hu := gap_small p q
  have hl := strong_axis last (gapPhase p q)
  have he := detailed_difference last p q
  have hQ : Q.ξ = W.ξ := same_ceiling last q (gapPhase p q)
  exact ⟨fun _ hz => phase_moves_endpoint (P:=P) (Q:=Q) (W:=W) hg hl he hz,
    fun _ hr => labelled_difference (P:=P) (Q:=Q) (W:=W) hg hu hl he hQ hr⟩

theorem endpoint_equivalent (last p q : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (runAt last p).endpoint z = (runAt last q).endpoint z ↔
      record (middleAt last p) = record (middleAt last q) := by
  constructor
  · intro he
    exact of_not_not fun h => (separate_fields (last:=last) (p:=p) (q:=q) h).1 z hz he
  intro he
  let P := runAt last p
  let Q := runAt last q
  obtain ⟨hx,h0,hv⟩ := P.motion z
  have hE : P.E = Q.E := record_imp_wave (e:=last-finish) (p:=p) (p':=q) he
  have ht : P.T = Q.T := same_span last p q
  rw [hE,ht] at hx
  change P.endpoint z = Q.endpoint z
  rw [Uniform.Run.endpoint,ht]
  exact Q.agrees hx h0 hv Q.last_time

theorem crossing_difference {b r : ℝ} (hb : smallKick b) (hr : 0 < r)
    {last p q : ℝ} (h : record (middleAt last p) ≠ record (middleAt last q)) :
    0 < volume (crossed ((runAt last p).meets r) b \ crossed ((runAt last q).meets r) b) := by
  rw [crossing_record _ hb,crossing_record _ hb]
  exact (separate_fields (last:=last) (p:=p) (q:=q) h).2 r hr

theorem crossing_identifies {b r : ℝ} (hb : smallKick b) (hr : 0 < r)
    {last p q : ℝ}
    (he : volume (crossed ((runAt last p).meets r) b \
      crossed ((runAt last q).meets r) b) = 0) :
    record (middleAt last p) = record (middleAt last q) ∧
    ∀ d t, pattern (last-finish) p d t = pattern (last-finish) q d t := by
  have h : record (middleAt last p) = record (middleAt last q) := by
    by_contra h
    exact (crossing_difference hb hr (last:=last) (p:=p) (q:=q) h).ne' he
  exact ⟨h,fun d t => all_directions (last-finish) d p q h t⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
