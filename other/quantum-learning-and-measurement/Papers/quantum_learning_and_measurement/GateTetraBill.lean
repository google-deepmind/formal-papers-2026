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

public import Papers.quantum_learning_and_measurement.GateTetraExpected

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two bounds on the generating function for label errors
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

variable {n : ℕ} {X : Label → Mat Space} {s t : ℝ}

/-- `envelope` is given by `t • (∑ k, X k) + (1-t) • funded X s`. -/
def envelope (X : Label → Mat Space) (s t : ℝ) :=
  t • (∑ k, X k) + (1-t) • funded X s

lemma envelope_bound (h : channelFault X s) (ht : t ≤ 1) (g : Label) :
    weightedCalls X t g ≤ envelope X s t := by
  have hz := (Matrix.le_iff.mp (funded_bound h g)).smul (sub_nonneg.mpr ht)
  rw [smul_sub] at hz
  rw [weighted_decompose,envelope]
  exact add_le_add_right (Matrix.le_iff.mpr hz) _

lemma envelope_price (h : channelFault X s) (h0 : 0 ≤ t) (ht : t ≤ 1) :
    charge (envelope X s t) (4 * (t + (1-t) * rate s)) := by
  refine ⟨Matrix.nonneg_iff_posSemidef.mp
     ((weighted_psd h h0 0).nonneg.trans (envelope_bound h ht 0)),?_⟩
  intro H hH
  have hx (j : Label) : rp H (X j) = 1 := (single_memory (h.2.2 j).1).2 _ hH
  rw [envelope,rp_add,rp_smul,rp_smul,(funded_price h).2 H hH,label_price hH _ _ hx]
  ring

theorem cost_moment (h : channelFault X s) {E : Panel n} (he : admissibleOn memory E)
    (h0 : 0 < t) (ht : t ≤ 1) :
    expected X E (fun d => t^d) ≤ (t + (1-t) * rate s)^n := by
  rw [expected_power]
  exact weighted_upper he (weighted_psd h h0.le)
    (add_pos_of_pos_of_nonneg h0 (mul_nonneg (sub_nonneg.mpr ht) (rate_pos h).le))
    (envelope_price h h0.le ht) (envelope_bound h ht)

lemma repeat_weight {A : Label → Mat Space} (hp : ∀ j, (A j).PosSemidef)
    (h : channelFault X s) (ht : 0 ≤ t) :
    expected X (built A : Panel n) (fun d => t^d) =
      ((∑ j, rp (A j) (weightedCalls X t j)) / 4)^n := by
  rw [expected_power]
  have he (g : Answers n) : rp (built A g) (built (weightedCalls X t) g) =
      ∏ i, rp (A (g i)) (weightedCalls X t (g i)) := by
    rw [rp,built,built,Stream.tensor_pair]
    have hh (i : Fin n) : (A (g i) * weightedCalls X t (g i)).trace =
        (rp (A (g i)) (weightedCalls X t (g i)) : ℂ) :=
      (trace_re_eq (hp _) (weighted_psd h ht _)).symm
    simp only [hh,← Complex.ofReal_prod,Complex.ofReal_re]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Label)
      (fun _ j => rp (A j) (weightedCalls X t j)),Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,div_pow]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
