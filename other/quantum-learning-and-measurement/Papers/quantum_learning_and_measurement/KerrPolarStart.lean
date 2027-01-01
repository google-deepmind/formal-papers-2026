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

public import Papers.quantum_learning_and_measurement.KerrPolarTrajectory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Either sign of the initial polar velocity, including a zero amplitude
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology


variable {A B C l q x w T : ℝ} {z v : ℝ → ℝ}

theorem reverse (h : PolarArc A l q T x w z v) :
    PolarArc A l q T x (-w) (fun t => z (-t)) (fun t => -v (-t)) := by
  have e (t : ℝ) (ht : t ∈ Ioo (-T) T) : -t ∈ Ioo (-T) T := by
    exact ⟨neg_lt_neg ht.2,by linarith [ht.1]⟩
  refine ⟨by simp [h.position],by simp [h.velocity],fun t ht => h.extent _ (e t ht),?_,?_⟩
  · intro t ht
    have a := (h.deriv _ (e t ht)).comp t (hasDerivAt_id' t).neg
    rw [mul_neg_one] at a
    exact a
  · intro t ht
    rw [neg_sq]
    exact h.carter _ (e t ht)

theorem latitude_exists (hx : x ^ 2 ≤ 1) (hq : 0 ≤ q) (hz : A * x ^ 2 ≤ q)
    (h : w ^ 2 = polar A l q (x ^ 2)) (ht : 0 < T) : ∃ z v, PolarArc A l q T x w z v := by
  obtain ⟨b,⟨k,g⟩,j,m⟩ := turning ⟨sq_nonneg x,hx⟩ hq hz (h ▸ sq_nonneg _)
  rcases ((sq_nonneg x).trans k).eq_or_lt with hb|hb
  · subst b
    have a : x = 0 := by nlinarith
    have r : q = 0 := by simpa [polar] using m
    have u : w = 0 := by
      rw [a, r] at h
      simpa [polar] using h
    subst x w
    exact ⟨fun _ => 0,fun _ => 0,⟨rfl,rfl,by simp,fun t _ => hasDerivAt_const t _,
      by simp [polar,r]⟩⟩
  · obtain ⟨c,hc,hd,f⟩ := factor_polar ⟨hb,g⟩ hq j m
    obtain ⟨u,hu⟩ := reach_value hb k
    obtain ⟨z,v,e⟩ := polar_path ⟨hb,g⟩ hc hd f ht u
    have hrate := polar_rate hb.le hc hd f u
    rw [hu, ← h] at hrate
    rw [hu] at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrate with h₁|h₁
    · rw [h₁] at e
      exact ⟨z,v,e⟩
    · rw [h₁] at e
      exact ⟨_,_,by simpa using reverse e⟩

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
