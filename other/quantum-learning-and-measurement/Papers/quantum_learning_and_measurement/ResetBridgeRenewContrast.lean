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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewWins

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}
variable {G Q : Gram} {ι : Type} [Fintype ι] {P : ι → Gram}
  {H : ι → Mat Bool} {u : ι → Mat A → ℝ} {r : Mat A → ℝ} {v : ℝ}

lemma initial_prior :
    (GatePair.Tree.prior.keep false).schur Gram.fresh = GatePair.Tree.prior := by
  apply Gram.ext <;>
    simp [Gram.schur,Gram.keep,Gram.erase,Tree.prior,Gram.scale,Gram.fresh]

lemma fresh_state : Gram.fresh.state true = Gram.fresh.state false := by
  simp [Gram.state,Gram.t,Gram.u,Gram.fresh]

/-- `chance` is given by `rp (H i) (projector (Gram.fresh.state false))`. -/
def chance (H : ι → Mat Bool) (i : ι) := rp (H i) (projector (Gram.fresh.state false))

lemma chance_one (hh : POVM H) : ∑ i, chance H i = 1 := by
  have he := hh.read_total (fun _ => projector (Gram.fresh.state false)) 0
  rw [mass,projection_trace] at he
  simpa only [chance,StopBridge.read,priorMass,Bool.false_eq_true,ite_false,Gram.fresh,
     Complex.ofReal_one,Complex.one_re] using he

omit [Fintype A] [DecidableEq A] in
lemma earn_prior (u : ι → Mat A → ℝ) (X Y : Mat A) :
    earn Tree.prior Gram.fresh H u X Y =
      lottery (chance H) u Y - lottery (chance H) u X := by
  unfold earn lottery
  rw [fresh_state,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold chance
  have ha : Tree.prior.a = 1/2 := by simp [Tree.prior,Gram.scale,Gram.fresh]
  have hb : Tree.prior.b = 1/2 := by simp [Tree.prior,Gram.scale,Gram.fresh]
  rw [ha,hb]
  ring

theorem exact_return (h : Rotor V M) (hl : Schedules m L) (γ : GatePair.Angle) :
    ∃ r, Classic V L r ∧
      r (M γ.θ) - r (M (-γ.θ)) = (design γ m L).value false false GatePair.Tree.prior := by
  have he := wins_any h hl γ GatePair.Tree.prior Gram.fresh
  rw [initial_prior] at he
  obtain ⟨ι,_,H,u,hh,hu,hv⟩ := he
  have hn : ∀ i, 0 ≤ chance H i := fun i =>
    rp_nonneg (hh.positive i) (posSemidef_vecMulVec_self_star _)
  rw [earn_prior] at hv
  exact ⟨_,Classic.mix hn (chance_one hh) hu,hv⟩

theorem contrast (h : Rotor V M) (hl : Schedules m L) (γ : GatePair.Angle) :
    ∃ r, Classic V L r ∧
      min (γ.θ * √(F m L)) (1/2) / √73 ≤ r (M γ.θ) - r (M (-γ.θ)) := by
  obtain ⟨r,hr,he⟩ := exact_return h hl γ
  refine ⟨r,hr,?_⟩
  have hb := (design γ m L).stopping_lower false
  rw [scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq γ.nonneg] at hb
  exact hb.trans_eq he.symm

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
