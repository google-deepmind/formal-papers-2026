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

public import Papers.quantum_learning_and_measurement.ReceiverSkyErrorSaving

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite records of actual phase experiments
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- A pure input including the fresh reference splits into x and y on the two
eigenspaces of the gate. Each linear outcome map may include a dilation and a
discarded register. Only the outcome is carried forward to the next node. -/
inductive readoutTree : ℕ → (ℂ → ℝ) → Prop
  | decide (c : ℝ) (lo : 0 ≤ c) (hi : c ≤ 1) : readoutTree 0 (fun _ => c)
  | call {n m : ℕ}
      {D H : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x y : D) (L : Fin m → D →ₗ[ℂ] H) (g : Fin m → ℂ → ℝ)
      (total : ∀ z : ℂ, ‖z‖ = 1 → ∑ i, ‖L i (x + z • y)‖^2 = 1)
      (sub : ∀ i, readoutTree n (g i)) :
      readoutTree (n+1) (fun z => ∑ i, ‖L i (x + z • y)‖^2*g i z)

theorem extend_tree {n : ℕ} {P : ℂ → ℝ} (h : readoutTree n P) :
    ∃ Q, classicalRecord n Q ∧ ∀ z : ℂ, ‖z‖ = 1 → Q z = P z := by
  induction h with
  | decide c lo hi => exact ⟨_,.guess c lo hi,fun _ _ => rfl⟩
  | call x y L g total _ ih =>
    choose f hf he using fun i => fresh_outcome (L i x) (L i y)
    choose q hq eq using ih
    have hx (z : ℂ) (hz : ‖z‖ = 1) (i) : f i z = ‖L i (x + z • y)‖^2 := by
      rw [he i z hz,map_add,map_smul]
    have hs (z : ℂ) (hz : ‖z‖ = 1) : ∑ i, f i z = 1 := by
      simp only [hx z hz]
      exact total z hz
    refine ⟨_,.observe f q hf hs hq,?_⟩
    intro z hz
    apply Finset.sum_congr rfl
    intro i _
    rw [hx z hz i,eq i z hz]

theorem adaptive_readout_bound {P : ℂ → ℝ} {p : ℝ} (h : readoutTree 3 P)
    (hp : separatesArcs splitFactor P p) :
    p ≤ 1/2+Real.sqrt 14/8 ∧ 1-arcValue splitFactor < (1-0.325)*(1-p) := by
  obtain ⟨Q,ht,he⟩ := extend_tree h
  have hv : separatesArcs splitFactor Q p := by
    intro z w hz hw ha hb
    rw [he z hz,he w hw]
    exact hp z w hz hw ha hb
  exact ⟨written_ceiling ht hv,memory_saves _ _ ht hv⟩

theorem printed_error_percent :
    2.177468 < 100*(1-arcValue splitFactor) ∧
    100*(1-arcValue splitFactor) < 2.177469 := by
  constructor <;> linarith only [quarter_probabilities.2.2.1,quarter_probabilities.2.2.2]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
