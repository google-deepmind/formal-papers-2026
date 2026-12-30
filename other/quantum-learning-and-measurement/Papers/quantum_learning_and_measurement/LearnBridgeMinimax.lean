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

public import Papers.quantum_learning_and_measurement.LearnBridgeNetwork
public import Papers.quantum_learning_and_measurement.LearnBridgeIndependent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Matching minimax preparation rate at every calibration block size

The upper construction uses just independent Bell inputs and a
collective finite POVM per block. The converse applies to the larger
network class of the port-tree lower bound. Their budget sandwich
also quantifies over any intermediate class of feasible budgets.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Last Lower
open scoped Kronecker

universe u

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {pre : Earlier T} {X Y H : Mat (B × T × A)}

variable {R N : ℕ} {ε η : ℝ}

/-- `fixedBudgets` has type `Set ℕ` in matching minimax preparation rate at every calibration
block size. -/
def fixedBudgets (pre : Earlier T) (A B : Type u)
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    (R : ℕ) (ε η : ℝ) : Set ℕ :=
  {N | ∃ t n : ℕ, 0 < t ∧ t ≤ R ∧ n*t ≤ N ∧
    ∃ (Ω : Type) (_ : Fintype Ω) (L : Readout (B × T × A) t Ω),
      (∀ w : Fin n → Ω, pre.Deterministic (L.fit pre w)) ∧
      ∀ X, pre.Deterministic X →
      1 - η ≤ chance (L.law X) (fun w : Fin n → Ω => pre.dist X (L.fit pre w) / 2 ≤ ε)}

/-- `networkBudgets` has type `Set ℕ` in matching minimax preparation rate at every calibration
block size. -/
def networkBudgets (pre : Earlier T) (A B : Type u)
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    (R : ℕ) (ε η : ℝ) : Set ℕ :=
  {N | ∃ (Γ : Type) (_ : Fintype Γ) (p : Mat (B × T × A) → Γ → ℝ)
      (Y : Γ → Mat (B × T × A)) (c : Γ → ℕ),
      Network B (pre.start A) R p c ∧ (∀ y, c y ≤ N) ∧
      (∀ y, pre.Deterministic (Y y)) ∧
      ∀ X, pre.Deterministic X → 1 - η ≤ chance (p X) (fun y => pre.dist X (Y y) / 2 ≤ ε)}

theorem fixed_network :
    fixedBudgets pre A B R ε η ⊆ networkBudgets pre A B R ε η := by
  rintro N ⟨t, n, _, ht, hn, Ω, _, L, hy, hs⟩
  obtain ⟨Γ, hΓ, e, he⟩ := L.network pre ht n
  refine ⟨Γ, hΓ, _, fun w => L.fit pre (e w), _, he, fun _ => hn, fun w => hy (e w), ?_⟩
  intro X hx
  exact (hs X hx).trans_eq
    (chance_relabel (L.law X) (fun w => pre.dist X (L.fit pre w) / 2 ≤ ε) e).symm

/-- `lowerConstant` is given by `1296 * scale ^ 2`. -/
def lowerConstant : ℝ := 1296 * scale ^ 2

theorem network_lower (hb : 2 ≤ Fintype.card B) (hr : 0 < R)
    (hε : 0 < ε) (he : scale * (2 * ε) ≤ 1 / 2) (hη : η ≤ 1 / 2)
    (h : N ∈ networkBudgets pre A B R ε η) :
    target (Fintype.card (B × T × A)) R ε < lowerConstant * N := by
  classical
  obtain ⟨Γ, _, p, Y, c, hw, hc, _, hs⟩ := h
  have ha : pre.StrategySuccess p Y (2*ε) := by
    intro X hx
    let U := fun y => pre.dist X (Y y) / 2 ≤ ε
    have hu : (1:ℝ)/2 ≤ chance (p X) U :=
      (by linarith : (1:ℝ)/2 ≤ 1-η).trans (hs X hx)
    unfold chance at hu
    refine ⟨_, hu, ?_⟩
    intro y hy
    have h' := (mem_filter.mp hy).2
    change pre.dist X (Y y) / 2 ≤ ε at h'
    linarith
  obtain ⟨h₂, h₃⟩ := hw.strategy hb hc (by positivity) he ha
  have hd : Fintype.card (B × T × A) = pre.dimension * Fintype.card A * Fintype.card B := by
    rw [Fintype.card_prod, Fintype.card_prod, pre.card, mul_comm]
  rw [target, hd, lowerConstant, div_lt_iff₀ (by positivity), max_lt_iff]
  constructor
  · have hp : 0 ≤ scale ^ 2 * N * ε ^ 2 := by positivity
    linarith only [h₂, hp]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [h₃]

theorem finite_rate (hb : 2 ≤ Fintype.card B) (hr : 0 < R)
    (hε : 0 < ε) (he : scale * (2 * ε) ≤ 1 / 2) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    {S : Set ℕ} (hu : fixedBudgets pre A B R ε η ⊆ S)
    (hl : S ⊆ networkBudgets pre A B R ε η) :
    sInf S ∈ S ∧
    target (Fintype.card (B × T × A)) R ε < lowerConstant * sInf S ∧
    ((sInf S : ℕ) : ℝ) ≤ constant η * target (Fintype.card (B × T × A)) R ε := by
  have he' : ε ≤ 1 := by unfold scale at he; linarith
  obtain ⟨t, n, hp, ht, _, hN, Ω, hΩ, L, hy, hs⟩ := finite_upper pre A B hr hε he' hη
  have hm : n*t ∈ S := hu ⟨t, n, hp, ht, le_rfl, Ω, hΩ, L, hy, hs⟩
  have hmin := Nat.sInf_mem (show S.Nonempty from ⟨_, hm⟩)
  refine ⟨hmin, network_lower hb hr hε he hη' (hl hmin), ?_⟩
  exact (Nat.cast_le.mpr (Nat.sInf_le hm)).trans (by rwa [Nat.cast_mul])


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
