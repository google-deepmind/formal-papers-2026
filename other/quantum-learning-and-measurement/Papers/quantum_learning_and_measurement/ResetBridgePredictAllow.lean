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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictSupport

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
open Declared Dyadic
variable {U : Mat A → Mat α} {β : Type} [Fintype β] [DecidableEq β]

omit [Nonempty A] in
lemma silent [IsEmpty α] : Stopped V id Ω L U 0 := by
  let C : Empty → Operation α Unit := fun i => i.elim
  have hc : Complete (A := fun _ => Unit) C := by
    ext i
    exact isEmptyElim i
  have hh : Stopped V id Ω L U (marginal (fun _ : Empty => (0 : Ω → Mat A → ℝ))) :=
    .process hc (fun i => i.elim)
  have he : marginal (fun _ : Empty => (0 : Ω → Mat A → ℝ)) = 0 := by
    funext y X
    simp [marginal]
  rwa [he] at hh

omit [Nonempty A] in
theorem allow (h : Protocol (blocks V id) Ω L U P) : Stopped V id Ω L U P := by
  induction h with
  | measure X hl hh => exact .measure X hl hh
  | process hc _ ih => exact .process hc ih
  | @step α β _ _ _ _ L X Y P i he hn ih =>
    by_cases hl : (after L i).Nonempty
    · exact Stopped.preset he hl ih
    obtain ⟨b⟩ := block_nonempty he
    have hh := empty_protocol hn hl
    let _ : IsEmpty α := ⟨fun a => hh.1.false (a,b)⟩
    rw [hh.2]
    exact silent

omit [Nonempty A] in
theorem allow_stop (h : Downstream V L P) : Renewal.Future V L P := by
  obtain ⟨α,_,_,X,hx,ht,hp⟩ := h
  exact ⟨α,_,_,X,hx,ht,allow hp⟩

omit [Nonempty A] in
theorem distance_le_stopped (hx : proc V X) (hy : proc V Y) (L : Set (List ℕ)) :
    distance V L X Y ≤ Renewal.dstop V L X Y := by
  refine Real.sSup_le ?_ (Renewal.dstop_range hx hy _).1
  rintro _ ⟨_,_,_,_,hp,hd,rfl⟩
  exact (allow_stop hp).le_dstop hx hy hd

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
