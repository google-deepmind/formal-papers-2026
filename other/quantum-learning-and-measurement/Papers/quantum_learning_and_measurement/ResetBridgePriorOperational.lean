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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorAmplified

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

variable [Nonempty D]

theorem bayes_upper (hs : s.DoublesTrace) (hh : 0 < h) (hp : Regular q p L)
    (t : Ω → κ → ℝ) {r : ℝ} (hr : ∀ u ∈ region s q h, risk q p t u ≤ r) :
    bayes s q h p t ≤ r := by
  rw [bayes_eq,div_le_iff₀ (Z_pos hs q hh)]
  have hi := (amp_integrable s q h).const_mul r
  unfold Z
  rw [← integral_const_mul]
  apply setIntegral_mono_on (weighted_integrable _ _ hp t) hi measurableSet_Icc
  intro u hu
  rw [mul_comm _ r |>.symm]
  by_cases hm : amp s q h u = 0
  · simp [hm]
  exact mul_le_mul_of_nonneg_left (hr u (subset_closure ⟨hu,hm⟩)) (sq_nonneg _)

variable {γ : ℝ} {C : Criterion D} {Y : Ω → Mat D}

theorem information_needed [Nonempty d] (hs : s.DoublesTrace) (hp : Regular q p L)
    (hL : 0 ≤ L) (hd : Fintype.card D ≤ 3 * Fintype.card d)
    (he : 0 < ε) (he' : 48 * gain * ε ≤ 1) (hγ : 0 < γ)
    (hc : Confident C s p Y ε γ) :
    Fintype.card κ / width (Fintype.card D) ε ^ 2 < copies γ * L := by
  have hk : 0 < Fintype.card κ := by rw [q.size]; positivity
  let : Nonempty κ := Fintype.card_pos_iff.mp hk
  have hh := width_pos (Fintype.card_pos (α := D)) he
  have ht := trial_regular hp (copies γ)
  let t := C.projected s q hh Y ε (k := copies γ)
  by_contra! hb
  have h₁ := small_information hs hh (width_admissible Fintype.card_pos he')
    ht (by positivity) hb t
  have h₂ := bayes_upper hs hh ht t
    (fun _ hu => estimate_average hs hp hd he he' hγ hc hu)
  have h₃ : 0 < Fintype.card κ * width (Fintype.card D) ε ^ 2 := by positivity
  linarith only [h₁,h₂,h₃]

theorem operational [Nonempty d] (hs : s.DoublesTrace) (hp : Regular q p L)
    (hL : 0 ≤ L) (hd : Fintype.card D ≤ 3 * Fintype.card d)
    (he : 0 < ε) (he' : 48 * gain * ε ≤ 1) (hγ : 0 < γ)
    (hc : Confident C s p Y ε γ) :
    (Fintype.card D : ℝ)^3 < 9 * gain^2 * copies γ * L * ε^2 := by
  have hn : 0 < (Fintype.card D : ℝ) := by positivity
  have hg := gain_pos
  have h₁ := information_needed hs hp hL hd he he' hγ hc
  rw [width_sq] at h₁
  field_simp at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right (dimension q hd) hn.le]

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
