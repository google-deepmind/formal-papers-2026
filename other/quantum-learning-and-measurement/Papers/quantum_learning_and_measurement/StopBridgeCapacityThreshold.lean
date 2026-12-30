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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityNoLabels

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
/-- `Sufficient` has type `Prop` in the companion construction. -/
def Sufficient (ks : List ℕ) (p : ℕ) : Prop :=
  ∀ {D Ω : Type} [Fintype D] [DecidableEq D] [Fintype Ω] {r : ℕ}
    {f : Params r → Mat D} {A : Option (Fin r) → Mat D}
    {J : Ω → Mat (Slots (ks.length+1) D)},
    Sensor f A → JointTester J → (infoMatrix (fun y θ => outputLaw J f θ y)).rank = p →
    ∃ Q : Ω → Params r → ℝ, Physical f ks Q ∧
      LocalRecord (fun y θ => outputLaw J f θ y) Q

theorem threshold (ks : List ℕ) (p : ℕ) :
    Sufficient ks p ↔ ∀ k ∈ ks, p ≤ k := by
  constructor
  · intro h
    by_cases hp : p = 0
    · simp [hp]
    obtain ⟨H,hH,J,hj,hr,hn⟩ := necessity (Nat.pos_of_ne_zero hp) ks.length
    obtain ⟨Q,hq,he⟩ := h (Star.sensor _) hj hr
    exact hn rfl hq he.information
  intro hk D Ω _ _ _ r f A J hu hj hr
  obtain ⟨T,_,hT,he⟩ := record hu hj (Nat.succ_pos _) hr
  exact ⟨_,hT.physical hk,he⟩

theorem covariance_threshold (ks : List ℕ) (hp : 0 < p) :
    (∀ {D : Type} [Fintype D] [DecidableEq D] {r h : ℕ}
        {f : Params r → Mat D} {A : Option (Fin r) → Mat D}
        {μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin r) ℝ} {V : Matrix (Fin h) (Fin h) ℝ},
      Sensor f A → G.rank = p → JointReports (ks.length+1) f μ G V → Reports f ks μ G V) ↔
    ∀ k ∈ ks, p ≤ k := by
  constructor
  · intro h
    obtain ⟨H,hH,J,T,_,ho,ha,hg,hv,_⟩ :=
      h (Star.sensor p) (by simp) (Star.joint hp ks.length 0)
    refine necessary_cut hp (μ:=0) ⟨H,hH,_,T,ho,ha,hg,?_⟩
    rw [hv,one_smul,sub_self]
    exact Matrix.PosSemidef.zero
  intro hk D _ _ r h f A μ G V hu hr hj
  exact reproduce_physical hu hj (hr.symm ▸ hk)

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
