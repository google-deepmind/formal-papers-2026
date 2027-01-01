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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictAllow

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

theorem full_test (hv : traceless V) (hp : tests V id m Ω P)
    (hd : ∀ y, d y ∈ Set.Icc (0 : ℝ) 1) (X Y : Mat A) :
    |expect P d Y - expect P d X| ≤ tAll V m X Y := by
  obtain ⟨H,hp,ht,rfl⟩ := hp
  let E := ∑ i, d i • H i
  let K := ∑ i, (1-d i) • H i
  have hj : Phase.joint V E K := by
    refine ⟨Matrix.posSemidef_sum _ (fun i _ => (hp i).smul (hd i).1),
      Matrix.posSemidef_sum _ (fun i _ => (hp i).smul (sub_nonneg.mpr (hd i).2)),?_⟩
    simpa [E,K,← Finset.sum_add_distrib,← add_smul] using ht
  have hh (X : Mat A) : expect (outcomes H id) d X = rp E (copies m X) := by
    unfold E
    rw [rp_comm,rp_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [rp_smul,rp_comm];rfl
  rw [hh,hh]
  exact hj.le_tAll hv X Y

theorem full_upper (hv : traceless V) (hl : Schedules m L) (X Y : Mat A) :
    Renewal.dstop V L X Y ≤ tAll V m X Y := by
  obtain ⟨_,_,_,he⟩ := tAll_attained m hv X Y
  refine Real.sSup_le ?_ (he ▸ abs_nonneg _)
  rintro _ ⟨_,_,_,_,hp,hd,rfl⟩
  exact full_test hv (hp.test hl) hd X Y

theorem full_equal (hv : traceless V) (hx : proc V X) (hy : proc V Y) (hm : 0 < m) :
    distance V {[m]} X Y = tAll V m X Y ∧ Renewal.dstop V {[m]} X Y = tAll V m X Y := by
  have hl : Schedules m {[m]} := ⟨Set.singleton_nonempty _,by simp,by simpa⟩
  have ha := distance_le_stopped hx hy {[m]}
  have hb := full_upper hv hl X Y
  have hc := block_lower hv hx hy m
  exact ⟨le_antisymm (ha.trans hb) hc,le_antisymm hb (hc.trans ha)⟩

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
