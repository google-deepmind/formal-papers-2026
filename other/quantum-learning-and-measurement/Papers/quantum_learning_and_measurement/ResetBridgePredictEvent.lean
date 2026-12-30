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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewThreshold

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}

/-- `Event` is given by `∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → Mat A → ℝ) (d : Ω → ℝ), B Ω P ∧ (∀
y, d y ∈ Set.Icc (0:ℝ) 1) ∧ r = expect P d`. -/
def Event (B : Procedures (Mat A)) (r : Mat A → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → Mat A → ℝ) (d : Ω → ℝ),
    B Ω P ∧ (∀ y, d y ∈ Set.Icc (0:ℝ) 1) ∧ r = expect P d

/-- `Laws` is given by `∀ (Ω : Type) [Fintype Ω] (P : Ω → Mat A → ℝ), B Ω P → (∀ y, 0 ≤ P y X) ∧ ∑
y, P y X = 1`. -/
def Laws (B : Procedures (Mat A)) (X : Mat A) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (P : Ω → Mat A → ℝ), B Ω P →
    (∀ y, 0 ≤ P y X) ∧ ∑ y, P y X = 1

/-- `Accuracy` is given by `∀ r, Event B r → |r Y - r X| ≤ ε`. -/
def Accuracy (B : Procedures (Mat A)) (X Y : Mat A) (ε : ℝ) : Prop :=
  ∀ r, Event B r → |r Y - r X| ≤ ε

/-- `variation` is given by `(∑ y, |P y Y - P y X|)/2`. -/
def variation (P : Ω → Mat A → ℝ) (X Y : Mat A) :=
  (∑ y, |P y Y - P y X|)/2

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem Accuracy.bound (h : Accuracy B X Y ε) (hp : B Ω P)
    (hd : ∀ y, d y ∈ Set.Icc (0 : ℝ) 1) : |expect P d Y - expect P d X| ≤ ε :=
  h _ ⟨Ω,_,P,d,hp,hd,rfl⟩

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem Accuracy.total_variation (h : Accuracy B X Y ε) (hp : B Ω P) :
    variation P X Y ≤ ε := by
  let d (i : Ω) : ℝ := if P i X ≤ P i Y then 1 else 0
  let g (i : Ω) : ℝ := if P i X ≤ P i Y then 0 else 1
  have hd := h.bound hp (d := d) (by intro i;unfold d;split <;> simp)
  have hg := h.bound hp (d := g) (by intro i;unfold g;split <;> simp)
  have ht : ∑ y, |P y Y - P y X| =
      (expect P d Y - expect P d X) - (expect P g Y - expect P g X) := by
    simp only [expect,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : P i X ≤ P i Y
    · simp [d,g,hi,abs_of_nonneg (sub_nonneg.mpr hi)]
    simp [d,g,hi,abs_of_neg (sub_neg.mpr (lt_of_not_ge hi))]
  rw [variation,ht]
  linarith only [(abs_le.mp hd).2,(abs_le.mp hg).1]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem Event.probability (hx : Laws B X) (hr : Event B r) : r X ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨Ω,_,P,d,hp,hd,rfl⟩ := hr
  obtain ⟨hn,ht⟩ := hx _ _ hp
  exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hd i).1 (hn i)),
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hn i) (hd i).2).trans_eq ht⟩

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
