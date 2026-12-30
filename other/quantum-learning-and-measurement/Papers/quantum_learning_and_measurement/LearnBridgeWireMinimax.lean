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

public import Papers.quantum_learning_and_measurement.LearnBridgeWireBlind

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Arbitrary binary stochastic channels including complete loss of information
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary
namespace Wire
open Calibration ProductTest Info
variable {X Y U I O : Type} [Fintype U] {S : Rule.{0, 0} X}
    {Q : Bool → Law Bool} {e d : Equiv.Perm Bool} {B : BinaryDevice} {r N : ℕ}

open Operational (Target)
open Lab (accepted Class small Limit)
open Bands (Model)
variable {ι : Type} [Fintype ι] {M s G ε p : ℝ}

/-- `costs` is given by `{N | ∃ j, L.allows j ∧ Predicts ι M s G ε p Q e d j N}`. -/
def costs (ι : Type) [Fintype ι] (M s G ε p : ℝ)
    (Q : Bool → Law Bool) (e d : Equiv.Perm Bool) (L : Limit) : Set ℕ :=
  {N | ∃ j, L.allows j ∧ Predicts ι M s G ε p Q e d j N}

/-- `Fitted` is given by `∃ K : Target ι M s → (Model ι M s → ℝ) → ℝ, Policy (Signal (small G
(Class ι M s)) Q e d) (fun f : Model ι M s → ℝ => f) j N K ∧ ∀ P, p ≤ K P (fun W => accepted G ε
P.val W.val)`. -/
def Fitted (ι : Type) [Fintype ι] (M s G ε p : ℝ)
    (Q : Bool → Law Bool) (e d : Equiv.Perm Bool) (j N : ℕ) :=
  ∃ K : Target ι M s → (Model ι M s → ℝ) → ℝ,
    Policy (Signal (small G (Class ι M s)) Q e d) (fun f : Model ι M s → ℝ => f) j N K ∧
    ∀ P, p ≤ K P (fun W => accepted G ε P.val W.val)

theorem Normal.costs_eq (h : Normal Q e d B) (L : Limit) :
    costs ι M s G ε p Q e d L = Lab.costs ι M s G ε p B L := by
  ext N
  simp only [costs,Lab.costs,h.predicts]

theorem Normal.fitted (h : Normal Q e d B) :
    Fitted ι M s G ε p Q e d r N ↔ Lab.Fitted ι M s G ε p B r N := by
  rw [Fitted,h.same]
  rfl

theorem classification (ι : Type) [Fintype ι] [Nonempty ι] (hm : 0 < M) (hg : 0 < G)
    (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ L : Limit, ∃ j, L.allows j ∧ ∀ Q : Bool → Law Bool,
        (Q false = Q true ∧ ∀ e d, costs ι M s G ε p Q e d L = ∅) ∨
        (∃ e d B, Normal Q e d B ∧ ∃ N : ℕ, IsLeast (costs ι M s G ε p Q e d L) N ∧
          L.price s ε B.ρ ≤ D * (B.κ * N) ∧
          ∃ k : ℕ, N ≤ k ∧ B.κ * k ≤ C * L.price s ε B.ρ ∧ Fitted ι M s G ε p Q e d j k) := by
  obtain ⟨C,D,hc,hd,h⟩ := Lab.dark ι hm hg hs hp hp'
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [h,blind ι hm hg hs hp hp'] with ε hε hb
  intro L
  obtain ⟨j,hj,hh⟩ := hε L
  refine ⟨j,hj,fun Q => ?_⟩
  by_cases hq : Q false = Q true
  · refine Or.inl ⟨hq,fun e d => Set.eq_empty_of_forall_notMem ?_⟩
    rintro N ⟨r,_,h⟩
    exact hb Q hq e d r N h
  obtain ⟨e,d,B,hB⟩ := normalize hq
  obtain ⟨N,hN,hn,k,hk,hc,hf⟩ := hh B
  exact Or.inr ⟨e,d,B,hB,N,by rwa [hB.costs_eq],hn,k,hk,hc,hB.fitted.mpr hf⟩


end Wire
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
