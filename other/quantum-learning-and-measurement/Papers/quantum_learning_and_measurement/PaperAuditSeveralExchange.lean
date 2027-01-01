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

public import Papers.quantum_learning_and_measurement.ResetBridgeDesignSpanner
public import Papers.quantum_learning_and_measurement.PaperAuditSeveralDimension

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Approximating the directional envelope by one uniform design
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

open Reset.Reuse.Design

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : κ → ι → ℝ}

omit [DecidableEq κ] in
theorem uniform_row (h : 0 < (information v).det)
    (hr : Fintype.card κ = 1000 * Fintype.card ι) (y : ι → ℝ)
    (hm : ∀ i, (information v + vecMulVec y y - vecMulVec (v i) (v i)).det ≤
      (information v).det) (H : ι → ℝ) :
    999 * (y ⬝ᵥ H) ^ 2 ≤ ∑ i, (v i ⬝ᵥ H) ^ 2 := by
  have hs := exchange_sum h y hm
  rw [hr, Nat.cast_mul, Nat.cast_ofNat] at hs
  have hd := Nat.cast_nonneg (α := ℝ) (Fintype.card ι)
  have hu : 999 * leverage (information v) y ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 999 * (Fintype.card ι : ℝ) + 1 by positivity)
    linarith only [hs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => v i ⬝ᵥ H)
    (fun i => v i ⬝ᵥ (information v)⁻¹ *ᵥ y)
  rw [← quadratic, resolve h, dotProduct_comm, sum_mixed h] at hcs
  linarith only [hcs, mul_le_mul_of_nonneg_left hu
    (show 0 ≤ ∑ i, (v i ⬝ᵥ H) ^ 2 by positivity)]

omit [DecidableEq ι] [DecidableEq κ] in
theorem uniform_rows [Nonempty ι] {S : Set (ι → ℝ)}
    (hc : IsCompact S) (hS : Separating S)
    (hr : Fintype.card κ = 1000 * Fintype.card ι) :
    ∃ v : κ → ι → ℝ, (∀ i, v i ∈ S) ∧
      ∀ y ∈ S, ∀ H, 999 * (y ⬝ᵥ H) ^ 2 ≤ ∑ i, (v i ⬝ᵥ H) ^ 2 := by
  classical
  obtain ⟨u, hu, hpos⟩ := seed hS (show Fintype.card ι ≤ Fintype.card κ by omega)
  have hs := isCompact_univ_pi (fun _ : κ => hc)
  have hh : u ∈ Set.univ.pi (fun _ : κ => S) := fun i _ => hu i
  obtain ⟨v, hv, hm⟩ := hs.exists_isMaxOn ⟨u, hh⟩ continuous_det.continuousOn
  have h : 0 < (information v).det := hpos.trans_le (hm hh)
  refine ⟨v, fun i => hv i (Set.mem_univ _), fun y hy => uniform_row h hr y ?_⟩
  intro i
  rw [← Reset.Reuse.Design.replace]
  apply hm
  intro j _
  by_cases hj : j = i
  · subst j
    simpa
  rw [Function.update_of_ne hj]
  exact hv j (Set.mem_univ _)

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
