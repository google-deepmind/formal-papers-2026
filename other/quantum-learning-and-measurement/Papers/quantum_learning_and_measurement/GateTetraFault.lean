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

public import Papers.quantum_learning_and_measurement.GateTetraRetrieval

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Known or unknown faults in the two independent calls
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker



open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

variable {X : Label → Mat Space} {s : ℝ} {n : ℕ}

/-- `channelFault` is given by `0 ≤ s ∧ s ≤ 1 ∧ ∀ j, single (X j) ∧ s • guess j ≤ X j`. -/
def channelFault (X : Label → Mat Space) (s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1 ∧ ∀ j, single (X j) ∧ s • guess j ≤ X j

lemma original (g : Label) : single (guess g) :=
  ⟨_,_,unitary_channel _ (gate_valid g),unitary_channel _ (gate_valid g),rfl⟩

lemma clean : channelFault guess 1 := by
  exact ⟨zero_le_one,le_rfl,fun j => ⟨original j,by simp⟩⟩

lemma fault_pos (h : channelFault X s) (j : Label) : (X j).PosSemidef :=
  (single_memory (h.2.2 j).1).1

/-- `rate` is given by `1 - s*(1-optimum)`. -/
def rate (s : ℝ) := 1 - s*(1-optimum)

lemma rate_pos (h : channelFault X s) : 0 < rate s := by
  unfold rate
  have hh : 0 < 1-optimum := by linarith [error_bounds.1]
  nlinarith only [h.2.1,hh,optimum_pos]

/-- `charge` is given by `X.PosSemidef ∧ ∀ H, Ordered H → rp H X = q`. -/
def charge (X : Mat Space) (q : ℝ) := X.PosSemidef ∧ ∀ H, Ordered H → rp H X = q

lemma label_price {H : Mat Space} (_h : Ordered H) (A : Label → Mat Space) (a : ℝ)
    (ha : ∀ j, rp H (A j) = a) : rp H (∑ j, A j) = 4 * a := by
  have hh : rp H (∑ j, A j) = ∑ j, rp H (A j) := by
    simp only [rp,Matrix.mul_sum,trace_sum,Complex.re_sum]
  rw [hh]
  simp [ha,Label]

/-- `funded` is given by `s • ((4*optimum) • offer) + ∑ j, (X j - s • guess j)`. -/
def funded (X : Label → Mat Space) (s : ℝ) : Mat Space :=
  s • ((4*optimum) • offer) + ∑ j, (X j - s • guess j)

lemma funded_bound (h : channelFault X s) (j : Label) : X j ≤ funded X s := by
  have hx := Matrix.le_iff.mpr (guess_bound j)
  have hz := (Matrix.le_iff.mp hx).smul h.1
  rw [smul_sub] at hz
  have hle := Matrix.le_iff.mpr hz
  have he : (X j - s • guess j) ≤ ∑ g, (X g - s • guess g) :=
    Finset.single_le_sum (f:=fun g => X g - s • guess g)
      (fun g _ => sub_nonneg.mpr (h.2.2 g).2) (Finset.mem_univ j)
  have hu := add_le_add hle he
  rwa [add_sub_cancel] at hu

lemma funded_price (h : channelFault X s) : charge (funded X s) (4 * rate s) := by
  refine ⟨Matrix.nonneg_iff_posSemidef.mp ((fault_pos h 0).nonneg.trans (funded_bound h 0)),?_⟩
  intro H hH
  have he (j : Label) : rp H (X j - s • guess j) = 1 - s := by
    rw [rp_sub,rp_smul,(single_memory (h.2.2 j).1).2 H hH,
      (single_memory (original j)).2 H hH,mul_one]
  rw [funded,rp_add,rp_smul,rp_smul,offer_price hH,label_price hH _ _ he,rate]
  ring

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
