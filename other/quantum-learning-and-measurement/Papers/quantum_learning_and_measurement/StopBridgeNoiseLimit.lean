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

public import Papers.quantum_learning_and_measurement.StopBridgeNoiseGraph

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

namespace Noise
variable {B : Bool → Mat (Slots n D)} {C : Mat (D × D)} {E : Mat D}

variable {Q : Mat (D × D) → Y → ℝ}

/-- `Truncated` in the companion construction. -/
def Truncated (D : Type) [Fintype D] [DecidableEq D] (ε η p c : ℝ) :=
  ∃ (Y : Type) (_ : Fintype Y) (F : Mat D → Y → ℂ) (N : Y → ℕ)
    (Q : Mat (D × D) → Y → ℝ) (T : Y → ℝ), Process F N Q T ∧ Promise Q T ε η ∧
       accept (Q (choiOp 1)) T = p ∧ (∑ y, Q (choiOp 1) y * N y) ≤ c

/-- `Limit` is given by `∀ M, Truncated D ε η (G.accepted M) (G.consumed M)`. -/
def Limit (D : Type) [Fintype D] [DecidableEq D] (ε η : ℝ) (G : Horizon) :=
  ∀ M, Truncated D ε η (G.accepted M) (G.consumed M)

namespace Limit
variable {G : Horizon} (h : Limit D ε η G)
include h

theorem unitary : PathLimit D ε η G := by
  intro M
  obtain ⟨Y,hY,F,N,Q,T,hp,hq,ha,hc⟩ := h M
  let _ := hY
  rw [hp.pure _ (by simp)] at ha hc
  exact ⟨Y,hY,F,N,T,hp.test,ha,hc,hp.uses hq⟩

theorem finite (hw : Available D) (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : reliable G.approval η) (M : ℕ) (hm : η ≤ G.accepted M) :
    (Fintype.card D:ℝ)/ε * binary (G.accepted M) η ≤ 12*π * G.consumed M := by
  obtain ⟨Y,hY,F,N,Q,T,hp,hq,ha,hc⟩ := h M
  let _ := hY
  rw [hp.pure _ (by simp)] at ha hc
  rw [← ha] at hm ⊢
  exact (hp.price hq hw hd he he' hr.interior hm).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))

theorem entropy (hw : Available D) (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : reliable G.approval η) :
    ENNReal.ofReal ((Fintype.card D:ℝ)/ε * binary G.approval η) ≤
      ENNReal.ofReal (12 * π) * G.expected :=
  G.entropy_limit hr (by positivity) (h.finite hw hd he he' hr)

theorem confidence (hw : Available D) (hd : 2 ≤ Fintype.card D) (he : 0 < ε)
    (he' : ε ≤ 1) (hr : reliable G.approval η) (ht : G.finite) :
    (Fintype.card D:ℝ)/ε * log (1/η) ≤ 72 * π * G.mean := by
  rw [show 72 * π = 6 * (12 * π) by ring]
  exact G.log_real hr (by positivity) (by positivity) ht (h.finite hw hd he he' hr)

theorem perfect (hw : Available D) (hd : 2 ≤ Fintype.card D) (he : 0 < ε)
    (he' : ε ≤ 1) (hr : η ∈ Set.Ioo (0 : ℝ) 1) (ha : G.approval = 1) (ht : G.finite) :
    (Fintype.card D:ℝ)/ε * log (1/η) ≤ 12*π * G.mean := by
  have hs : reliable G.approval η := Or.inl ⟨ha,hr.1,hr.2⟩
  have hh := G.entropy_real hs (by positivity) ht (h.finite hw hd he he' hs)
  rwa [ha,binary_perfect] at hh

end Limit
end Noise
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
