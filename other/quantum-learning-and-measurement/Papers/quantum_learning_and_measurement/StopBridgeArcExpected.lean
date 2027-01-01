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

public import Papers.quantum_learning_and_measurement.StopBridgeArcRate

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


namespace Arc
variable {u v s α k : ℝ}

/-- `errors` is given by `(p = 1 ∧ 0 < η ∧ η ≤ 1/2) ∨ (1-η ≤ p ∧ 0 < η ∧ η ≤ 1/3)`. -/
def errors (p η : ℝ) :=
  (p = 1 ∧ 0 < η ∧ η ≤ 1/2) ∨ (1-η ≤ p ∧ 0 < η ∧ η ≤ 1/3)

theorem errors.reliable (h : errors p η) : Transcript.reliable p η := by
  rcases h with ⟨hp,h0,h1⟩ | ht
  · exact Or.inl ⟨hp,h0,by linarith⟩
  · exact Or.inr ht

theorem errors.gap (h : errors p η) : 1/3 ≤ p-η := by
  rcases h with ⟨hp,_,h1⟩ | ⟨hp,_,h1⟩ <;> linarith

theorem amount (h : errors p η) (he : 1 / 2 < ε) (he' : ε ≤ 1) (hg : p - η ≤ k)
    (hp : ε < 1 → log (1 / η) ≤ 360 * rate ε * k) :
    cost ε η ≤ 363 * k := by
  have hl := h.gap.trans hg
  rcases he'.eq_or_lt with rfl | ht
  · rw [endpoint]
    linarith
  have hr : 0 < rate ε := lt_of_lt_of_le (by norm_num) (floor he ht)
  have hh : log (1/η) / rate ε ≤ 360*k := by
    rw [div_le_iff₀ hr]
    linarith only [hp ht]
  rw [cost]
  linarith

variable {G : Horizon} (h : PathLimit D ε η G)
include h

theorem finite (hd : 2 ≤ Fintype.card D) (he : 1 / 2 < ε) (he' : ε < 1)
    (hr : reliable G.approval η) (M : ℕ) (hm : η ≤ G.accepted M) :
    1 * binary (G.accepted M) η ≤ 60 * rate ε * G.consumed M := by
  obtain ⟨Y,hY,F,N,T,hp,ha,hc,hq⟩ := h M
  let _ := hY
  rw [← ha] at hm ⊢
  rw [one_mul]
  refine (price hp hd (by linarith) he' hr.interior hm hq).trans ?_
  have hs : 2 * scale (width ε) ≤ 60 * rate ε := by linarith [scale_bound he he']
  exact mul_le_mul hs hc (calls_nonneg _ _) (by linarith [floor he he'])

theorem entropy_limit (hd : 2 ≤ Fintype.card D) (he : 1 / 2 < ε) (he' : ε < 1)
    (hr : reliable G.approval η) :
    ENNReal.ofReal (binary G.approval η) ≤ ENNReal.ofReal (60 * rate ε) * G.expected := by
  simpa only [one_mul] using G.entropy_limit hr (by linarith [floor he he'])
    (finite h hd he he' hr)

theorem expected (hd : 2 ≤ Fintype.card D) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : errors G.approval η) (ht : G.finite) :
    cost ε η ≤ 363 * G.mean := by
  refine amount hr he he' (h.endpoint hd he' ht) fun hu => ?_
  have hh := G.log_real hr.reliable (by linarith [floor he hu]) (by norm_num) ht
    (finite h hd he hu hr.reliable)
  linarith only [hh]

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
