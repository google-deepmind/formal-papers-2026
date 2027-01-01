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

public import Papers.quantum_learning_and_measurement.ResetBridgeSelect

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From scalar to vector simulation at the cost of the derivative rank
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open QuantumLearning.StopBridge

noncomputable section
namespace QuantumLearning.Reset.Precision

variable {p h r : ℕ} {Ω : Type} [Fintype Ω]
variable {P : Ω → (Fin p → ℝ) → ℝ} {Y : Fin h → Ω → ℝ}
variable {μ : Fin h → ℝ}
variable {G : Matrix (Fin h) (Fin p) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
variable {b : ℝ} {B : Procedures (Fin p → ℝ)}

variable {α : Fin r → Type} [∀ i, Fintype (α i)]
variable {Q : ∀ i, α i → (Fin p → ℝ) → ℝ} {Z : ∀ i, α i → ℝ}
variable {D : Matrix (Fin r) (Fin p) ℝ}


/-- Randomized in from scalar to vector simulation at the cost of the derivative rank. -/
inductive Randomized (B : Procedures (Fin p → ℝ)) (r : ℕ) : Procedures (Fin p → ℝ)
  | choose {α : Fin r → Type} [∀ i, Fintype (α i)]
      {Q : ∀ i, α i → (Fin p → ℝ) → ℝ} (hr : 0 < r) (hd : ∀ i, Draw B (α i) (Q i)) :
      Randomized B r (Σ i, α i) (StopBridge.mixed (uniform r) Q)

theorem Simulation.whitened (hs : Simulation P B b) {Y : Fin r → Ω → ℝ}
    (hj : Centered P Y D 1) (hr : 0 < r) :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → (Fin p → ℝ) → ℝ) (Z : Fin r → ι → ℝ)
      (W : Matrix (Fin r) (Fin r) ℝ),
      Randomized B r ι Q ∧ Law Q ∧ Centered Q Z D W ∧ W ≤ (b*r) • (1 : Matrix (Fin r) (Fin r) ℝ) :=
          by
  have h (i : Fin r) :
      ∃ (ι : Type) (_ : Fintype ι) (Q : ι → (Fin p → ℝ) → ℝ) (Z : ι → ℝ),
        Draw B ι Q ∧ Law Q ∧ Reports Q Z (coordinate D i) b := by
    have hh := hs.run (Y i) (coordinate D i) (hj.response i)
    rw [hj.risk,one_apply_eq,mul_one] at hh
    exact hh
  choose α f Q Z hd hl hz using h
  have hu (i : Fin r) : 0 ≤ uniform r i := by unfold uniform;positivity
  exact ⟨Σ i, α i,inferInstance,_,_,_,.choose hr hd,Law.mix hl hu (uniform_total hr),
    selected_centered hr hz,selected_bound hz⟩

lemma restore_bound {W : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin h) (Fin r) ℝ}
    (hb : 0 ≤ b) (hw : W ≤ b • (1 : Matrix (Fin r) (Fin r) ℝ))
    (hr : R * Rᵀ ≤ V) : R * W * Rᵀ ≤ b • V := by
  have ht := (Matrix.le_iff.mp hw).mul_mul_conjTranspose_same R
  have hp : R * W * Rᵀ ≤ b • (R * Rᵀ) := by
    rw [Matrix.le_iff]
    simpa [Matrix.mul_sub,Matrix.sub_mul] using ht
  exact hp.trans (smul_le_smul_of_nonneg_left hr hb)

theorem Simulation.vector (hs : Simulation P B b) (hj : Joint P Y μ G V)
    (hr : G.rank = r) (hr' : 0 < r) :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → (Fin p → ℝ) → ℝ) (Z : Fin h → ι → ℝ)
      (W : Matrix (Fin h) (Fin h) ℝ),
      Randomized B r ι Q ∧ Law Q ∧ Joint Q Z μ G W ∧ W ≤ (b*r) • V := by
  obtain ⟨Z,D,R,hz,he,hv⟩ := hj.whiten hs.law hr
  obtain ⟨ι,_,Q,T,W,hd,hl,ht,hw⟩ := hs.whitened hz hr'
  have hm := (ht.transform R).restore hl μ
  rw [he] at hm
  exact ⟨_,_,_,_,_,hd,hl,hm,restore_bound (mul_nonneg hs.nonneg (Nat.cast_nonneg _)) hw hv⟩

end QuantumLearning.Reset.Precision

end

end Papers.quantum_learning_and_measurement
