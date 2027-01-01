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

public import Papers.quantum_learning_and_measurement.StopBridgePathGap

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

/-- `FinitePath` is given by `∃ (Y : Type) (_ : Fintype Y) (F : Mat D → Y → ℂ) (N : Y → ℕ) (T : Y
→ ℝ), PathTest F N T ∧ pathAcceptance F T 1 = p ∧ calls (F 1) N ≤ c ∧ ∀ V, qualifies ε V →
pathAcceptance F T V ≤ η`. -/
def FinitePath (D : Type) [Fintype D] [DecidableEq D] (ε η p c : ℝ) :=
  ∃ (Y : Type) (_ : Fintype Y) (F : Mat D → Y → ℂ) (N : Y → ℕ) (T : Y → ℝ),
    PathTest F N T ∧ pathAcceptance F T 1 = p ∧ calls (F 1) N ≤ c ∧
      ∀ V, qualifies ε V → pathAcceptance F T V ≤ η

/-- `PathLimit` is given by `∀ M, FinitePath D ε η (G.accepted M) (G.consumed M)`. -/
def PathLimit (D : Type) [Fintype D] [DecidableEq D] (ε η : ℝ) (G : Horizon) :=
  ∀ M, FinitePath D ε η (G.accepted M) (G.consumed M)

namespace PathLimit
variable {G : Horizon} (h : PathLimit D ε η G)
include h

theorem entropy (ho : ordinary D ε) (hr : reliable G.approval η) (ht : G.finite) :
    (Fintype.card D:ℝ) / (6*π*ε) * binary G.approval η ≤ 2 * G.mean := by
  apply G.entropy_real hr (by norm_num) ht
  intro M hM
  obtain ⟨Y,hY,F,N,T,hp,ha,hc,hq⟩ := h M
  let _ := hY
  rw [← ha]
  exact (hp.price ho hr.interior (by rwa [ha]) hq).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))

theorem confidence (ho : ordinary D ε) (hr : reliable G.approval η) (ht : G.finite) :
    (Fintype.card D:ℝ) / ε * log (1/η) ≤ 72*π * G.mean := by
  have hh := h.entropy ho hr ht
  have he := ho.2.1
  have hl := mul_le_mul_of_nonneg_left (hr.log_loss G.approval_mem)
    (show (0:ℝ) ≤ Fintype.card D / ε by positivity)
  refine hl.trans ?_
  field_simp at hh ⊢
  linarith

theorem perfect (ho : ordinary D ε) (hr : η ∈ Set.Ioo (0 : ℝ) 1)
    (ha : G.approval = 1) (ht : G.finite) :
    (Fintype.card D:ℝ) / ε * log (1/η) ≤ 12*π * G.mean := by
  have hh := h.entropy ho (Or.inl ⟨ha,hr.1,hr.2⟩) ht
  have he := ho.2.1
  rw [ha,binary_perfect] at hh
  field_simp at hh ⊢
  linarith

theorem endpoint (hd : 2 ≤ Fintype.card D) (he : ε ≤ 1) (ht : G.finite) :
    G.approval - η ≤ G.mean := by
  apply G.gap_real ht
  intro M
  obtain ⟨Y,hY,F,N,T,hp,ha,hc,hq⟩ := h M
  let _ := hY
  rw [← ha]
  exact (hp.endpoint hd he hq).trans hc

end PathLimit
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
