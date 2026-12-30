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

public import Papers.quantum_learning_and_measurement.DustRolle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A past interval of different positions in a common environment
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate

theorem acceleration_isolates {z w : ℝ → ℂ} {a : ℂ} {t T : ℝ}
    (hz : ∀ r ∈ Icc 0 T, HasDerivAt z (w r) r)
    (ht : t ∈ Icc 0 T) (he : z t = 0) (hd : HasDerivAt w a t) (ha : a ≠ 0) :
    IsolatedZero z T t := by
  have hp : projection a a ≠ 0 := by
    rw [projection,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    exact (pow_pos (norm_pos_iff.mpr ha) 2).ne'
  obtain ⟨δ,hδ,h⟩ := second_isolation (f := fun s => projection a (z s))
    (v := fun s => projection a (w s)) (fun s hs => projected_derivative a (hz s hs))
    ht (by simp [he,projection]) (projected_derivative a hd) hp
  exact ⟨δ,hδ,fun s hs hd' hn hh => h s hs hd' hn (by simp [hh,projection])⟩

variable {B : ℝ → ℂ → ℂ → ℂ} {E F x v y u : ℝ → ℂ} {T t : ℝ}

theorem isolated_match (h : Trajectory B E T x v) (g : Trajectory B F T y u)
    (ht : t ∈ Icc 0 T) (hx : x t ≠ 0) (he : E t ≠ F t) : IsolatedZero (x-y) T t := by
  have hz : ∀ s ∈ Icc 0 T, HasDerivAt (x-y) ((v-u) s) s :=
    fun s hs => (h.position s hs).sub (g.position s hs)
  by_cases hz0 : x t = y t
  · by_cases hv : v t = u t
    · have ha := (h.acceleration t ht).sub (g.acceleration t ht)
      rw [← hz0,← hv,add_sub_add_left_eq_sub] at ha
      refine acceleration_isolates hz ht (sub_eq_zero.mpr hz0) ha ?_
      rw [pull,pull,← sub_mul]
      exact pull_ne (sub_ne_zero.mpr he) hx
    · exact first_isolation (hz t ht) (sub_ne_zero.mpr hv)
  · have hc := (hz t ht).continuousAt.eventually_ne (sub_ne_zero.mpr hz0)
    obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp hc
    exact ⟨δ,hδ,fun s _ hd _ => hs (by rwa [Real.dist_eq])⟩

theorem earlier_motion (h : Trajectory B E T x v) (g : Trajectory B F T y u)
    (ht : t ∈ Ioc 0 T) (hx : x t ≠ 0) (he : E t ≠ F t) :
    ∃ a ∈ Ico 0 t, ∀ s ∈ Ioo a t, x s ≠ y s := by
  obtain ⟨δ,hδ,hc⟩ := isolated_match h g (Ioc_subset_Icc_self ht) hx he
  refine ⟨max 0 (t-δ),⟨le_max_left _ _,max_lt ht.1 (by linarith)⟩,fun s hs => ?_⟩
  have ⟨hs0,hs1⟩ := max_lt_iff.mp hs.1
  have hd : |s-t| < δ := abs_lt.mpr ⟨by linarith,by linarith [hs.2]⟩
  exact sub_ne_zero.mp (hc s ⟨hs0.le,hs.2.le.trans ht.2⟩ hd hs.2.ne)

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
