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

public import Papers.quantum_learning_and_measurement.ResetBridgeSimulation
public import Papers.quantum_learning_and_measurement.ResetBridgeInformationPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Prescribed scalar responses with arbitrary nuisance parameters

The lifetime comparison even fixes the schedule before drawing any
setting.  Each benchmark may be an adaptive laboratory with a quantum
archive and a joint measurement.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}

open QuantumLearning.CombFactor
variable {d : List Port} {c : E → Circuit d} {z : E → ℂ}


variable [FiniteDimensional ℝ E]


theorem Surface.simulation (h : Surface V f A) (hl : Schedules M L)
    (hp : Laboratory V f L P) :
    Simulation P (preset (Meter V f) L) 10 := by
  obtain ⟨_,hk⟩ := h.preset_body hl
  apply hk.simulation (Laboratory.law h hl hp) (by norm_num)
  intro v
  rw [← h.info_eq hl v]
  exact (h.optimal_bound hl v).2

theorem Surface.fixed_simulation (h : Surface V f A) (hm : 0 < M) (hl : Schedules M L)
    (hs : l ∈ L) (he : Declared.cost (fun i => duration i ^ 2) l = weight L)
    (hp : LawBound P (fun v => allInfo V f A v M)) :
    Simulation P (fixedList (Meter V f) l) (10*(M:ℝ)^2 / weight L) := by
  obtain ⟨_,hk⟩ := h.fixed_body l (hl.positive l hs)
  have hw := weight_positive hl hm
  apply hk.simulation hp (by positivity)
  intro v
  have hh := h.information_price v hm hl hs he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 10*(M:ℝ)^2 / weight L by positivity))
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  apply le_of_eq
  field_simp

omit [FiniteDimensional ℝ E] in
lemma Surface.one_bound (h : Surface V f A) (hp : tests V f M Ω P) :
    LawBound P (fun v => allInfo V f A v M) := by
  obtain ⟨_,hh,ht,rfl⟩ := hp
  exact ⟨h.outcome_law hh ht,h.outcome_bound hh ht⟩

omit [FiniteDimensional ℝ E] in
lemma Surface.one_archive_bound (h : Surface V f A) (hm : 0 < M)
    (hp : Laboratory V f {[M]} P) :
    LawBound P (fun v => allInfo V f A v M) := by
  have hs : Schedules M {[M]} := by
    refine ⟨⟨_,rfl⟩,?_,?_⟩
    · simp
    · simpa using hm
  have hl := Laboratory.law h hs hp
  refine ⟨hl.toLaw,?_⟩
  intro v
  simpa [best,Declared.cost] using hl.info v

theorem Surface.hardware_simulation (h : Surface V f A) (hm : 0 < M) (hl : Schedules M L)
    (hp : tests V f M Ω P) :
    ∃ l ∈ L, Declared.cost (fun i => duration i ^ 2) l = weight L ∧
      Simulation P (fixedList (Meter V f) l) (10*(M:ℝ)^2 / weight L) := by
  obtain ⟨l,hs,he,_⟩ := choose_long hl
  exact ⟨l,hs,he,h.fixed_simulation hm hl hs he (h.one_bound hp)⟩

theorem receiver_simulation (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (hc : ∀ x, (c x).ValidAt (z x)) (hl : Schedules M L)
    {A : E →L[ℝ] Sq d ℂ} (hf : ∀ y, HasDerivAt (StopBridge.line y (data c z)) (A y) 0)
    (hp : Laboratory (portSpace d) (data c z) L P) :
    Simulation P (preset (Receiver c z) L) 10 := by
  let _ := history_nonempty d ha ho
  have h : Surface (portSpace d) (data c z) A :=
    ⟨portSpace_traceless _,fun x => (c x).physical _ (hc x),hf⟩
  apply (h.simulation hl hp).transfer
  rintro ι _ Q ⟨l,hs,hq⟩
  exact ⟨l,hs,hq.receiver ha ho hc hl hs⟩

theorem receiver_hardware (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (hc : ∀ x, (c x).ValidAt (z x)) (hm : 0 < M) (hl : Schedules M L)
    {A : E →L[ℝ] Sq d ℂ} (hf : ∀ y, HasDerivAt (StopBridge.line y (data c z)) (A y) 0)
    (hp : tests (portSpace d) (data c z) M Ω P ∨ Laboratory (portSpace d) (data c z) {[M]} P) :
    ∃ l ∈ L, Declared.cost (fun i => duration i ^ 2) l = weight L ∧
      Simulation P (fixedList (Receiver c z) l) (10*(M:ℝ)^2 / weight L) := by
  let _ := history_nonempty d ha ho
  have h : Surface (portSpace d) (data c z) A :=
    ⟨portSpace_traceless _,fun x => (c x).physical _ (hc x),hf⟩
  obtain ⟨l,hs,he,_⟩ := choose_long hl
  have hb := hp.elim h.one_bound (h.one_archive_bound hm)
  refine ⟨l,hs,he,(h.fixed_simulation hm hl hs he hb).transfer ?_⟩
  exact fun hq => Run.receiver ha ho hc hl hs hq

theorem prescribed_scalar (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (hc : ∀ x, (c x).ValidAt (z x)) (hl : Schedules M L)
    {A : E →L[ℝ] Sq d ℂ} (hf : ∀ y, HasDerivAt (StopBridge.line y (data c z)) (A y) 0)
    (hp : Laboratory (portSpace d) (data c z) L P) {Y : Ω → ℝ} {g : E →L[ℝ] ℝ}
    (hy : Calibrated P Y g) :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → E → ℝ) (Z : ι → ℝ),
      Draw (preset (Receiver c z) L) ι Q ∧ Law Q ∧ nominal Q Z = nominal P Y ∧
      Calibrated Q Z g ∧ risk Q Z ≤ 10 * risk P Y :=
  (receiver_simulation ha ho hc hl hf hp).scalar hy

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
