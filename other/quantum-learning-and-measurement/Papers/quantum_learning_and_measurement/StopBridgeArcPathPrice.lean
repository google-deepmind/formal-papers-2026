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

public import Papers.quantum_learning_and_measurement.StopBridgeArcWords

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

theorem mean {G : Y → ℂ → ℂ} (ha : Law (squareLaw a₀)) (hg : ∀ y, AtMost (G y) (N y))
    (hn : ∀ y, G y 1 = a₀ y) (he : 0 ≤ ε) (he' : ε < 1)
    (hl : ∀ t ∈ Set.Icc (left ε) (right ε), Envelope.Lower a₀ G k (circle t)) :
    k ≤ 2 * scale (width ε) * calls a₀ N := by
  rw [← width_eq]
  have hp : left ε < right ε := sub_pos.mp (by rw [width_eq];exact width_pos he')
  refine Envelope.mean ha (fun y => (hg y).inside)
    (show (1:ℂ) ∈ closedBall 0 1 by simp) (fun y h => by rwa [hn])
    (left_nonneg ε) (right_le ε) hp (fun t ht => hl t ⟨ht.1.le,ht.2⟩) ?_
  intro y hy
  rw [← hn]
  exact (hg y).penalty (by rwa [hn]) (left_nonneg ε) (right_le ε) hp
    (by rw [width_eq];exact width_le he)

theorem entropy (h : pathModel F N) (hd : 2 ≤ Fintype.card D) (he : 0 ≤ ε) (he' : ε < 1)
    (hl : ∀ V, qualifies ε V → ENNReal.ofReal k ≤ actualCost F V) :
    k ≤ 2 * scale (width ε) * calls (F 1) N := by
  have hn : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := hn
  refine mean ⟨fun _ => sq_nonneg _,h.1 1 (by simp)⟩ (path h i)
    (fun _ => by rw [gate_one]) he he' ?_
  intro t ht
  have hq := shift_qualifies hd i (circle_norm t) (qualifies_chord he he'.le ht)
  exact ⟨_,⟨fun _ => sq_nonneg _,h.1 _ hq.1⟩,fun _ => le_rfl,hl _ hq⟩

theorem price (h : PathTest F N T) (hd : 2 ≤ Fintype.card D) (he : 0 ≤ ε) (he' : ε < 1)
    (hr : η ∈ Set.Ioo (0 : ℝ) 1) (ha : η ≤ pathAcceptance F T 1)
    (hq : ∀ V, qualifies ε V → pathAcceptance F T V ≤ η) :
    binary (pathAcceptance F T 1) η ≤ 2 * scale (width ε) * calls (F 1) N :=
  entropy h.paths hd he he' (h.decision hr ha hq)

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
