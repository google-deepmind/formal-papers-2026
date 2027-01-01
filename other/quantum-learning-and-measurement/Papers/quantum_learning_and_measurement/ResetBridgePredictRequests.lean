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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictArchives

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

theorem block_lower (hv : traceless V) (hx : proc V X) (hy : proc V Y) (m : ℕ) :
    tAll V m X Y ≤ distance V {[m]} X Y := by
  obtain ⟨H,K,h,he⟩ := tAll_attained m hv X Y
  let E (i : Bool) := if i then H else K
  have ht : tests V id m Bool (outcomes E id) := by
    refine ⟨E,?_,?_,rfl⟩
    · rintro (_|_)
      · exact h.2.1
      exact h.1
    simpa [E] using h.2.2
  let f (i : Bool) : ℝ := if i then 1 else 0
  have hd : ∀ i, f i ∈ Set.Icc (0:ℝ) 1 := by rintro (_|_) <;> simp [f]
  have hh := Compete.run_bound (Run.cons ht Run.empty) (Set.mem_singleton [m]) hx hy
    (d := fun i => f i.1) (fun i => hd _)
  rw [← he]
  simpa [Renewal.singleton_eval,expect,StopBridge.independent,StopBridge.chain,
    Fintype.sum_sigma,advantage,outcomes,f,E] using hh

theorem single_paths (hr : 0 < R) : Paths R {[1]} 1 := by
  rintro l hl
  rw [Set.mem_singleton_iff.mp hl]
  refine ⟨by simp,?_⟩
  rw [weight_short hr (by simpa)]
  simp

/-- Request in the companion construction. -/
inductive Request (V : Submodule ℝ (Mat A)) (R : ℕ) : Procedures (Mat A) → ℝ → Prop
  | once : Request V R (single V) 1
  | declared {L : Set (List ℕ)} {w : ℝ} (hw : 0 ≤ w) (hl : Paths R L w) :
      Request V R (archive V L) w
  | flexible {m : ℕ} {L : Set (List ℕ)} (hl : Schedules m L) :
      Request V R (stopped V L) (12*Renewal.price m R L)

/-- `bound` is given by `min 1 (margin (dim V) N (ξ/2) w)`. -/
def bound (V : Submodule ℝ (Mat A)) (N : ℕ) (ξ w : ℝ) :=
  min 1 (margin (dim V) N (ξ/2) w)

/-- `AllChoices` is given by `∀ B w, Request V R B w → Certified B X Y (bound V N ξ w)`. -/
def AllChoices (V : Submodule ℝ (Mat A)) (N R : ℕ) (ξ : ℝ) (X Y : Mat A) :=
  ∀ B w, Request V R B w → Certified B X Y (bound V N ξ w)

omit [Nonempty A] in
theorem Request.law (h : Request V R B w) (hx : proc V X) : Laws B X := by
  cases h with
  | once => exact single_law hx
  | declared => exact archive_law hx _
  | flexible hl => exact stopped_law hx hl

omit [Fintype A] [Nonempty A] [DecidableEq A] in
lemma bound_nonneg (V : Submodule ℝ (Mat A)) (N : ℕ) (ξ w : ℝ) :
    0 ≤ bound V N ξ w := le_min zero_le_one (margin_nonneg _ _ _ _)

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
