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

public import Papers.quantum_learning_and_measurement.BlockMeasuredBell
public import Papers.quantum_learning_and_measurement.BlockTradeoffLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An operational lower bound using just realizable binary experiments

Restrict to positive normalized binary effects admitting one-specimen
implementations on the hard family. In particular every normalized Choi
POVM has such an implementation in the same measurable port model used
for calibration. Uniform accuracy for this restricted list is sufficient.
There is no need to identify the entire dual cone of physical testers.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {Ω : Type v} [MeasurableSpace Ω] {pre : Earlier T} {ε : ℝ}
  {n r : ℕ} {p : Source B (T × A) → Set Ω → ℝ}

namespace Earlier

/-- The actual intervention is run on a fresh specimen. Normalization
of the effects also gives consistent predictions at every valid model. -/
def Implemented (pre : Earlier T) (E F : Mat (B × T × A)) : Prop :=
  Binary pre E F ∧ Interactive (pre.start A) 1 1 (fun X (s : Set Bool) =>
    ∑ b : Bool, s.indicator (fun _ => pair (if b then E else F) X.val) b)

/-- `Predicts` is given by `∀ E F, pre.Implemented E F → |pair E (X - Y)| + |pair F (X - Y)| ≤ ε`.
-/
def Predicts (pre : Earlier T) (X Y : Mat (B × T × A)) (ε : ℝ) : Prop :=
  ∀ E F, pre.Implemented E F →
    |pair E (X - Y)| + |pair F (X - Y)| ≤ ε

theorem implements_bell (pre : Earlier T) {E F : Mat (B × T × A)}
    (he : 0 ≤ E) (hf : 0 ≤ F) (ht : E + F = 1) :
    pre.Implemented (normalized E) (normalized F) := by
  refine ⟨bell_binary pre he hf ht, ?_⟩
  have h := pre.measured_bell (fun b : Bool => if b then E else F)
    (by intro b; cases b <;> assumption) (by simpa [Fintype.sum_bool] using ht)
  simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, choiReadout,
    bell_pair] using h

omit [Nonempty B] in
theorem predicts_of_dist {X Y : Mat (B × T × A)} (h : pre.dist X Y ≤ ε) :
    pre.Predicts X Y ε :=
  fun _ _ he => (he.1.le _).trans h

omit [Nonempty B] in
theorem closed_predictions (pre : Earlier T) (X : Mat (B × T × A)) (ε : ℝ) :
    IsClosed {Y | pre.Predicts X Y ε} := by
  have hc (E : Mat (B × T × A)) : Continuous (fun Y => |pair E (X - Y)|) :=
    ((pairL E).continuous.comp (continuous_const.sub continuous_id)).abs
  simp only [Predicts, Set.ofPred_forall]
  exact isClosed_iInter fun E => isClosed_iInter fun F => isClosed_iInter fun _ =>
    isClosed_le ((hc E).add (hc F)) continuous_const

theorem Predicts.trace {X Y : Mat (B × T × A)} (h : pre.Predicts X Y ε)
    (hx : Device X) : traceNorm (pre.test X - herm (normalized Y)) ≤ ε := by
  apply (traceNorm_iff ((pre.output_state hx).1.isSelfAdjoint.sub (herm_self _))).mp
  intro E F he hf ht
  have h₀ := h _ _ (pre.implements_bell he hf ht)
  have h₁ : normalized (X - Y) = normalized X - normalized Y := by
    rw [normalized, smul_sub, normalized, normalized]
  rw [bell_pair, bell_pair, h₁, pair_sub, pair_sub] at h₀
  rwa [pair_herm he.isSelfAdjoint, pair_herm hf.isSelfAdjoint, pre.output]

end Earlier

/-- Physical testing version of the tradeoff. The inner condition is
simultaneous over interventions and the outer probability is over the
independent calibration transcript. -/
theorem Interactive.testing (h : Interactive (pre.start A) r n p) (hb : 2 ≤ Fintype.card B)
    (hr : 1 ≤ r) (he : 0 < ε) (he' : scale * ε < 1 / 2)
    {Y : Ω → Mat (B × T × A)} (hm : Measurable Y)
    (hs : ∀ X, 1 / 2 ≤ (h.simulate.law X).real {y | pre.Predicts X.val (Y y) ε}) :
    let D : ℝ := (pre.dimension * Fintype.card A * Fintype.card B : ℕ)
    max (D ^ 2) (D ^ 3 / Real.sqrt r) / (324 * scale ^ 2 * ε ^ 2) ≤ n := by
  have hc : Continuous (fun Z : Mat (B × T × A) => herm (normalized Z)) :=
    herm.continuous_of_finiteDimensional.comp (by unfold normalized; fun_prop)
  refine h.trace_lower hb hr he he' (hc.measurable.comp hm) (fun X =>
    (hs X).trans (MeasureTheory.measureReal_mono ?_))
  intro y hy
  exact Earlier.Predicts.trace hy X.property

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
