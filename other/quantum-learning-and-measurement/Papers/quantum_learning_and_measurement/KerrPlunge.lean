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

public import Papers.quantum_learning_and_measurement.KerrDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The constructed trajectory solves both separated equations through the horizon
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

variable {u : Momentum} {x t : ℝ}

theorem proper_inverse (p : Drop u) (h : x ∈ chart) :
    (properRate u x)⁻¹ = Real.sqrt (factor u x) / sigma u x := by
  have hs := (sigma_bound u h).1
  have hf := factor_pos p h
  unfold properRate minoRate
  field_simp

theorem drop_chain (p : Drop u) {f : ℝ → ℝ} {c : ℝ}
    (h : t ∈ Icc 0 (interiorTime u))
    (hd : HasDerivAt f (c * minoRate u (distanceAt u t)) (distanceAt u t)) :
    HasDerivAt (fun y => f (distanceAt u y)) (c/sigma u (distanceAt u t)) t := by
  obtain ⟨hx,_,dv⟩ := inverse_distance p h
  convert hd.comp t dv using 1
  · rfl
  have ha := (mino_reg p).pos _ hx
  have hs := (sigma_bound u hx).1
  unfold properRate
  field_simp

theorem radial_plunge (p : Drop u) (h : t ∈ Icc 0 (interiorTime u)) :
    HasDerivAt (plungeR u) (plungeV u t) t ∧ plungeV u t < 0 ∧
    sigma u (distanceAt u t)*plungeV u t = -Real.sqrt (factor u (distanceAt u t)) := by
  obtain ⟨hx,_,dv⟩ := inverse_distance p h
  have hs := (sigma_bound u hx).1
  refine ⟨dv.const_sub start,neg_neg_of_pos (inv_pos.mpr ((proper_reg p).pos _ hx)),?_⟩
  unfold plungeV
  rw [proper_inverse p hx]
  field_simp

theorem angular_plunge (p : Drop u) (h : t ∈ Icc 0 (interiorTime u)) :
    HasDerivAt (plungeAngle u) (angular u (distanceAt u t)/sigma u (distanceAt u t)) t ∧
    angular u (distanceAt u t)^2 = carter u - spin^2*(1-u.e^2) * Real.sin (plungeAngle u t)^2 :=
  ⟨drop_chain p h (latitude_rate p (inverse_distance p h).1),
    angular_identity p (inverse_distance p h).1⟩

theorem below (p : Drop u) : Passes spin start (plungeR u) (plungeV u) := by
  let z := proper u atH
  have hh := time_order p
  have hz : z ∈ Icc 0 (interiorTime u) := ⟨hh.1.le,hh.2.le⟩
  have he : plungeR u z = horizon spin := (radial_times p).2.1
  have ⟨hd,hv,_⟩ := radial_plunge p hz
  refine ⟨z,tau_horizon p,he,?_,?_,transverse he hd hv⟩
  · intro t ht
    have hsub : t ∈ Icc 0 (interiorTime u) := ⟨ht.1,ht.2.le.trans hz.2⟩
    obtain ⟨hx,hxt,_⟩ := inverse_distance p hsub
    have hm : distanceAt u t < atH :=
      ((primitive_strict (proper_reg p)).lt_iff_lt hx horizon_interior.2.1).mp
        (show proper u (distanceAt u t) < z from hxt.symm ▸ ht.2)
    unfold plungeR
    rw [← horizon_interior.2.2]
    exact sub_lt_sub_left hm _
  · intro t ht
    exact (radial_plunge p ⟨ht.1,ht.2.trans hz.2⟩).2.1

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
