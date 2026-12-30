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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationRealization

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

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}



open QuantumLearning.Reset.Reuse

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {r₀ : ℕ} {M : Mat (Slots n D)} {E : Ω → Mat (Slots n D)}
  {V U : Mat D} {J : Mat (Slots n D)}

open Cuts Cuts.Build
open Cuts.Sequential.Loop
variable {T : Mat D} {A₀ : Mat (D × D) → Prop} {perfect : Bool} {ε η : ℝ}
  {F : Bool → Mat (Slots n D)} {G : Mat (D × D) → ℝ}

/-- `costs` is given by `{c | ∃ (n : ℕ) (G : Mat (D × D) → ℝ), Realizes n G ∧ demand perfect (G
(choiOp T)) η ∧ (∀ J, A J → G J ≤ η) ∧ n ≤ c}`. -/
def costs (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (η : ℝ) : Set ℝ :=
  {c | ∃ (n : ℕ) (G : Mat (D × D) → ℝ), Realizes n G ∧
    demand perfect (G (choiOp T)) η ∧ (∀ J, A J → G J ≤ η) ∧ n ≤ c}

/-- `risk` is given by `{η | ∃ G, Realizes n G ∧ G (choiOp T) = 1 ∧ ∀ J, A J → G J ≤ η}`. -/
def risk (T : Mat D) (A : Mat (D × D) → Prop) (n : ℕ) : Set ℝ :=
  {η | ∃ G, Realizes n G ∧ G (choiOp T) = 1 ∧ ∀ J, A J → G J ≤ η}

theorem costs_eq (ht : Tᴴ * T = 1) (hp : Physical A₀) (perfect : Bool) (η : ℝ) :
    costs T perfect A₀ η = Known.joint T perfect A₀ η := by
  apply Set.Subset.antisymm
  · rintro c ⟨n,G,hg,he,hf,hc⟩
    obtain ⟨F,hF,h⟩ := realizes_iff.mp hg
    rw [h _ (unitary_channel T ht)] at he
    exact ⟨n,F,hF,he,fun J hj => (h _ (hp J hj)).symm.trans_le (hf _ hj),hc⟩
  rintro c ⟨n,F,hF,he,hf,hc⟩
  exact ⟨n,fun J => rp (F true) (copies n J),realizes_iff.mpr
    ⟨F,hF,fun _ _ => rfl⟩,he,hf,hc⟩

theorem risk_eq (ht : Tᴴ * T = 1) (hp : Physical A₀) (n : ℕ) :
    risk T A₀ n = Known.risk T A₀ n := by
  apply Set.Subset.antisymm
  · rintro η ⟨G,hg,he,hf⟩
    obtain ⟨F,hF,h⟩ := realizes_iff.mp hg
    exact ⟨F,hF,(h _ (unitary_channel T ht)).symm.trans he,
      fun J hj => (h _ (hp J hj)).symm.trans_le (hf _ hj)⟩
  rintro η ⟨F,hF,he,hf⟩
  exact ⟨fun J => rp (F true) (copies n J),realizes_iff.mpr
    ⟨F,hF,fun _ _ => rfl⟩,he,hf⟩

end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
