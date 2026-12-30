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

public import Papers.quantum_learning_and_measurement.ReceiverSkyShares
public import Papers.quantum_learning_and_measurement.ReceiverSkyReversal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The record delivered by captured pairs, with and without initial positions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory

/-- `events` is given by `crossed ((Uniform.experiment last (if i then p else p+π/2)).meets r) b`.
-/
def events (last p r b : ℝ) (i : Bool) : Set ℂ :=
  crossed ((Uniform.experiment last (if i then p else p+π/2)).meets r) b

/-- Keep the incoming starting label only when it rules out the other source.
Both alternatives share the same distribution on the intersection. -/
def eventRecord (r : ℝ) (S : Bool → Set ℂ) (incoming : Bool) (i : Bool) :=
  let w := Grain.fraction r (S i \ S (!i))
  let v := Grain.fraction r (S i)
  symbol (if incoming then w/v else w) i

/-- `crossingOnly` in the record delivered by captured pairs, with and without initial positions.
-/
def crossingOnly (r : ℝ) (S : Bool → Set ℂ) (i j : Bool) :=
  let v := Grain.fraction r (S i)
  if j then v else 1-v

lemma counts_same {S : Bool → Set ℂ} {r v : ℝ}
    (h : ∀ i, Grain.fraction r (S i) = v) :
    crossingOnly r S true = crossingOnly r S false := by
  funext i
  rw [crossingOnly,crossingOnly,h,h]

theorem no_information {A : Type*} [Fintype A] (q : A → ℝ) : bitInfo q q = 0 := by
  simp only [bitInfo,blank,add_zero,Finset.sum_const_zero,zero_div]

theorem no_count_bits {S : Bool → Set ℂ} {r v : ℝ}
    (h : ∀ i, Grain.fraction r (S i) = v) (n : ℕ) :
    bitInfo (fun xs : Fin n → Bool => ∏ k, crossingOnly r S true (xs k))
      (fun xs : Fin n → Bool => ∏ k, crossingOnly r S false (xs k)) = 0 := by
  rw [counts_same h]
  exact no_information _

lemma same_overlap {S : Bool → Set ℂ} {r : ℝ} (u : Set ℂ) :
    Grain.fraction r ((S true ∩ S false) ∩ u) =
    Grain.fraction r ((S false ∩ S true) ∩ u) := by rw [Set.inter_comm (S true)]

lemma event_law {S : Bool → Set ℂ} {r v w : ℝ}
    (h : ∀ i, Grain.fraction r (S i) = v)
    (g : ∀ i, Grain.fraction r (S i \ S (!i)) = w)
    (incoming : Bool) :
    eventRecord r S incoming = symbol (if incoming then w/v else w) := by
  funext i
  simp only [eventRecord,h,g]
end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
