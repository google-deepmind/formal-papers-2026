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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorData

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {q : Coordinates (Half B × P) κ} {p : Source B P → Set W → ℝ}
  {u : W → I} {h M : ℝ} {t : W → κ → ℝ}
open QuantumLearning.CombFactor QuantumLearning.Reset.FinitePorts
variable {p' : List Port} {S : Mat (B × P) → Sq p' ℂ}

/-- `productRecords` has type `Measure W` in the companion construction. -/
def productRecords (J : JointMeasure p' n W)
    (hs : ∀ X, Block.Last.Device X → FinitePorts.Physical p' (S X))
    (H : Mat (Half B × P)) : Measure W := by
  classical
  exact if ha : Admissible H then J.law _ (hs _ (valid (halves B) H ha)) else 0

omit [Nonempty B] [Nonempty P] in
theorem productRecords_eq (J : JointMeasure p' n W)
    (hs : ∀ X, Block.Last.Device X → FinitePorts.Physical p' (S X))
    {H : Mat (Half B × P)} (ha : Admissible H) :
    productRecords J hs H = J.law _ (hs _ (valid (halves B) H ha)) := by
  simp [productRecords,ha]

omit [Nonempty B] [Nonempty P] in
theorem joint_records (J : JointMeasure p' n W) (g : Packing n S)
    (hs : ∀ X, Block.Last.Device X → FinitePorts.Physical p' (S X))
    (q : Coordinates (Half B × P) κ) :
    Measured q (productRecords J hs) (2 * Fintype.card (Half B × P) * n) where
  normalized H ha := by rw [productRecords_eq J hs ha]; infer_instance
  finite I _ u hu := by
    have hf := J.coarse_joint hu
    have hi := (hf.independent g hs).regular q
    rw [Fintype.card_fin] at hi
    refine ⟨I,inferInstance,_,id,hi,?_⟩
    intro H ha f
    rw [productRecords_eq J hs ha,hf.law g H,(by_fibre _ hu f).2]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * f i) (J.result _ (hu i))

theorem bayes_joint (J : JointMeasure p' n W) (g : Packing n S)
    (hs : ∀ X, Block.Last.Device X → FinitePorts.Physical p' (S X))
    (hb : 2 ≤ Fintype.card B) (hh : 0 < h) (hr : 2 * radius (Fintype.card (B × P)) h ≤ 1 / 2)
    (q : Coordinates (Half B × P) κ) (ht : Measurable t) (hm : ∀ y, t y ∈ box κ M) :
    (Fintype.card κ : ℝ)^2 / (41 * Fintype.card κ / h^2 + 2 * Fintype.card (Half B × P) * n) ≤
      measuredBayes (split P (halves B)) q h (productRecords J hs) t := by
  let : Nonempty (Half B) := half_nonempty hb
  have hk : 0 < Fintype.card κ := by rw [q.size]; positivity
  let : Nonempty κ := Fintype.card_pos_iff.mp hk
  exact (joint_records J g hs q).vanTrees (by positivity) (doubles P _) hh hr ht hm

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
