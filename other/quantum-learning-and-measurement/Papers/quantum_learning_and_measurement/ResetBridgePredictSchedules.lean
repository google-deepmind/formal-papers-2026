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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictFull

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

/-- `PositiveLists` is given by `∀ l ∈ L, ∀ i ∈ l, 0 < i`. -/
def PositiveLists (L : Set (List ℕ)) := ∀ l ∈ L, ∀ i ∈ l, 0 < i

/-- `maxWeight` is given by `sSup (weight b '' L)`. -/
def maxWeight (b : ℕ) (L : Set (List ℕ)) := sSup (weight b '' L)

lemma exact_lengths (hp : PositiveLists L) (m : ℕ) :
    {l ∈ L | l.sum = m}.Finite := by
  by_cases h : {l ∈ L | l.sum = m}.Nonempty
  · exact (show Schedules m {l ∈ L | l.sum = m} from
      ⟨h,fun _ hl => hl.2,fun l hl => hp l hl.1⟩).finite
  rw [Set.not_nonempty_iff_eq_empty.mp h]
  exact Set.finite_empty

theorem bounded_paths (hp : PositiveLists L) :
    BddAbove (weight b '' L) ↔ L.Finite := by
  refine ⟨?_,fun h => (h.image _).bddAbove⟩
  rintro ⟨w,hw⟩
  have ht := (Set.finite_Iic ⌊w⌋₊).biUnion (fun m _ => exact_lengths hp m)
  refine ht.subset ?_
  intro l hl
  have h : (l.sum:ℝ) ≤ w := (weight_ge b l).trans (hw (Set.mem_image_of_mem _ hl))
  exact Set.mem_iUnion₂.mpr ⟨l.sum,Nat.le_floor h,hl,rfl⟩

omit [Nonempty A] in
theorem request_max (V : Submodule ℝ (Mat A)) (R : ℕ) (hp : PositiveLists L)
    (hf : L.Finite) : Request V R (archive V L) (maxWeight R L) := by
  have hw : 0 ≤ maxWeight R L := by
    apply Real.sSup_nonneg
    rintro _ ⟨l,_,rfl⟩
    exact weight_nonneg _ l
  exact .declared hw (fun l hl =>
    ⟨hp l hl,le_csSup ((bounded_paths hp).mpr hf) (Set.mem_image_of_mem _ hl)⟩)

theorem empty_weight (R : ℕ) : maxWeight R {[]} = 0 := by
  simp [maxWeight,Reuse.weight,Declared.cost]

omit [Nonempty A] in
theorem empty_exact (h : AllChoices V N R ξ X Y) (hr : Event (archive V {[]}) r) :
    r Y = r X := by
  have hh := (h _ _ (request_max V R (L := {[]}) (by simp [PositiveLists])
    (Set.finite_singleton _))).accurate _ hr
  simpa [empty_weight,bound,margin,sub_eq_zero] using hh

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
