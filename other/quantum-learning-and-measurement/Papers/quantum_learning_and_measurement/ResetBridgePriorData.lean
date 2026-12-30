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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorReports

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

open Real

theorem records (g : Learner r n p) (q : Coordinates (Half B × P) κ) :
    Measured q (recordLaw g) (12*n*min (Fintype.card (B × P) : ℝ) √r) where
  normalized H ha := by rw [record_eq g ha]; infer_instance
  finite I _ u hu := by
    obtain ⟨R,hr,hf⟩ := report_fibres g hu
    obtain ⟨a,ha,he⟩ := R.run.realize
    refine ⟨R.A,R.fin,a,u ∘ R.output,scheme_regular ha hr q,?_⟩
    intro H hx f
    rw [record_eq g hx,he H hx]
    exact hf _ _

theorem bayes_records (g : Learner r n p) (hb : 2 ≤ Fintype.card B)
    (hh : 0 < h) (hr : 2 * radius (Fintype.card (B × P)) h ≤ 1 / 2)
    (q : Coordinates (Half B × P) κ) (ht : Measurable t) (hm : ∀ y, t y ∈ box κ M) :
    (Fintype.card κ : ℝ)^2 /
      (41 * Fintype.card κ / h^2 + 12*n*min (Fintype.card (B × P) : ℝ) √r) ≤
    measuredBayes (split P (halves B)) q h (recordLaw g) t := by
  let : Nonempty (Half B) := half_nonempty hb
  have hk : 0 < Fintype.card κ := by rw [q.size]; positivity
  let : Nonempty κ := Fintype.card_pos_iff.mp hk
  exact (records g q).vanTrees (by positivity) (doubles P _) hh hr ht hm

theorem bayes_interactive {p' : Source B (T × A) → Set W → ℝ}
    (g : Interactive (pre.start A) r n p') (hb : 2 ≤ Fintype.card B)
    (hh : 0 < h) (hr : 2 * radius (Fintype.card (B × T × A)) h ≤ 1 / 2)
    (q : Coordinates (Half B × T × A) κ) (ht : Measurable t) (hm : ∀ y, t y ∈ box κ M) :
    (Fintype.card κ : ℝ)^2 /
      (41 * Fintype.card κ / h^2 + 12*n*min (Fintype.card (B × T × A) : ℝ) √r) ≤
    measuredBayes (split (T × A) (halves B)) q h (recordLaw g.simulate) t :=
  bayes_records g.simulate hb hh hr q ht hm

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
