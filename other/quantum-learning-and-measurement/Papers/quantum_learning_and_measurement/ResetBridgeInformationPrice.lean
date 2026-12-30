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

public import Papers.quantum_learning_and_measurement.ResetBridgeShorter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The information fraction for a fixed coherence lifetime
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


lemma weight_positive (hl : Schedules M L) (hm : 0 < M) : 0 < weight L := by
  obtain ⟨l,hs,he,_⟩ := choose_long hl
  rw [← he]
  cases l with
  | nil =>
    have hh := hl.total [] hs
    simp at hh
    omega
  | cons i l =>
    have hi : 0 < duration i := Nat.cast_pos.mpr (hl.positive _ hs i List.mem_cons_self)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hi) (Archive.squaredSum_nonneg duration l)

lemma weight_le (hl : Schedules M L) : Real.sqrt (weight L) ≤ M := by
  obtain ⟨l,hs,_,he⟩ := choose_long hl
  rw [← he,← hl.total l hs]
  exact path_lengths l

theorem Surface.cost_scale (h : Surface V f A) (v : E) (hm : 0 < M) (hl : Schedules M L)
    (hs : l ∈ L) :
    Declared.cost (fun i => duration i ^ 2) l / (M:ℝ)^2 * two V f A v M ≤
      Declared.cost (two V f A v) l := by
  rw [show Declared.cost (fun i => duration i ^ 2) l / (M:ℝ)^2 * two V f A v M =
      (two V f A v M / (M:ℝ)^2) * Declared.cost (fun i => duration i ^ 2) l by ring,
    multiply_cost]
  refine List.sum_le_sum fun i hi => ?_
  have hh := h.two_scale v hm (hl.le hs hi)
  simp only [duration]
  rw [div_pow] at hh
  exact (le_of_eq (by ring)).trans hh

theorem Surface.information_price (h : Surface V f A) (v : E)
    (hm : 0 < M) (hl : Schedules M L) (hs : l ∈ L)
    (he : Declared.cost (fun i => duration i ^ 2) l = weight L) :
    (1/10) * (weight L / (M:ℝ)^2) * allInfo V f A v M ≤ Declared.cost (two V f A v) l := by
  have hw := weight_positive hl hm
  have hh := h.cost_scale v hm hl hs
  rw [he] at hh
  refine le_trans ?_ hh
  linarith only [mul_le_mul_of_nonneg_left (h.ten v hm).2
    (show 0 ≤ weight L / (M:ℝ)^2 by positivity)]

theorem Surface.hardware (h : Surface V f A) (v : E) (hm : 0 < M) (hl : Schedules M L) :
    ∃ l ∈ L, ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ), Run (Meter V f) l P ∧
      Declared.cost (fun i => duration i ^ 2) l = weight L ∧
      (1/10) * (weight L / (M:ℝ)^2) * allInfo V f A v M ≤ earned P v ∧
      earned P v ≤ optimum V f L v := by
  obtain ⟨l,hs,he,_⟩ := choose_long hl
  obtain ⟨Ω,_,P,hp,hb⟩ := h.record v l (hl.positive l hs)
  exact ⟨l,hs,Ω,_,P,hp,he,(h.information_price v hm hl hs he).trans hb,(h.chosen hl hs hp v).2⟩

theorem hardware_info (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (hc : ∀ x, (c x).ValidAt (z x)) (hm : 0 < M) (hl : Schedules M L) (v : E)
    {A : E →L[ℝ] Sq d ℂ} (hf : ∀ y, HasDerivAt (StopBridge.line y (data c z)) (A y) 0) :
    ∃ l ∈ L, ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Run (Receiver c z) l P ∧ Declared.cost (fun i => duration i ^ 2) l = weight L ∧
      (1/10) * (weight L / (M:ℝ)^2) * jAll (portSpace d) M (data c z 0) (A v) ≤ earned P v ∧
      earned P v ≤ optimum (portSpace d) (data c z) L v := by
  let _ := history_nonempty d ha ho
  have h : Surface (portSpace d) (data c z) A :=
    ⟨portSpace_traceless _,fun x => (c x).physical _ (hc x),hf⟩
  obtain ⟨l,hs,Ω,_,P,hp,he,hb,hu⟩ := h.hardware v hm hl
  exact ⟨l,hs,Ω,_,P,hp.receiver ha ho hc hl hs,he,hb,hu⟩

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
