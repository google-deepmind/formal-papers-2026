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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictSchedules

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



open scoped Classical in
/-- `tolerance` is given by `if dim V = 0 then 0 else if L.Finite then bound V N ξ (maxWeight R L)
else 1`. -/
def tolerance (V : Submodule ℝ (Mat A)) (N R : ℕ) (ξ : ℝ) (L : Set (List ℕ)) :=
  if dim V = 0 then 0 else if L.Finite then bound V N ξ (maxWeight R L) else 1

omit [Nonempty A] in
open scoped Classical in
theorem all_lists (hx : proc V X) (hy : proc V Y) (h : AllChoices V N R ξ X Y)
    (hp : PositiveLists L) : Certified (archive V L) X Y (tolerance V N R ξ L) := by
  refine ⟨archive_law hx _,archive_law hy _,?_⟩
  unfold tolerance
  split
  · rename_i hd
    intro r _
    rw [constant hd hx hy,sub_self,abs_zero]
  split
  · rename_i hf
    exact (h _ _ (request_max V R hp hf)).accurate
  exact (archive_iff hx hy zero_le_one).mpr (distance_range hx hy L).2

omit [Nonempty A] in
open scoped Classical in
theorem uniform_variation (hx : proc V X) (hy : proc V Y) (h : AllChoices V N R ξ X Y)
    (hp : PositiveLists L) (hq : Records.Future V L P) :
    variation P X Y ≤ tolerance V N R ξ L :=
  (all_lists hx hy h hp).accurate.total_variation hq

omit [Nonempty A] in
open scoped Classical in
theorem infinite_weight (R : ℕ) (hp : PositiveLists L) (hi : L.Infinite) (w : ℝ) :
    ∃ l ∈ L, w < weight R l := by
  by_contra! he
  apply hi
  refine (bounded_paths (b := R) hp).mp ⟨w,?_⟩
  rintro _ ⟨l,hl,rfl⟩
  exact he l hl

omit [Nonempty A] in
open scoped Classical in
omit [Fintype A] in
theorem fixed_file [Finite A] (hd : dim V = 0) (hx : proc V X) (Y : Model V) : Y.val = X := by
  let _ := Fintype.ofFinite A
  exact constant hd Y.prop hx

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
