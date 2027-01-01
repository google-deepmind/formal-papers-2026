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

public import Papers.quantum_learning_and_measurement.KerrArcClock
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A bounded Lipschitz latitude equation can run for any finite time
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology


open scoped NNReal

theorem bounded_ode {g : ℝ → ℝ} {L : ℝ} (p : 0 ≤ L)
    (h : ∀ x y, |g x - g y| ≤ L * |x - y|) (b : ∀ x, |g x| ≤ L)
    (u : ℝ) {T : ℝ} (ht : 0 < T) :
    ∃ f : ℝ → ℝ, f 0 = u ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt f (g (f t)) t := by
  let K : ℝ≥0 := ⟨L,p⟩
  let A : ℝ≥0 := ⟨L*T,mul_nonneg p ht.le⟩
  let t₀ : Icc (-T) T := ⟨0,neg_nonpos.mpr ht.le,ht.le⟩
  have lip : LipschitzWith K g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    exact h x y
  have q : IsPicardLindelof (fun _ => g) t₀ u A 0 K K := by
    refine ⟨fun _ _ => lip.lipschitzOnWith,fun _ _ => continuousOn_const,?_,?_⟩
    · intro t _ x _
      rw [Real.norm_eq_abs]
      exact b x
    · change L * max (T-0) (0- -T) ≤ L*T - (↑(0:ℝ≥0):ℝ)
      simp
  obtain ⟨f,e,d⟩ := q.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f,e,fun t ht' => (d t (Ioo_subset_Icc_self ht')).hasDerivAt
    (Icc_mem_nhds ht'.1 ht'.2)⟩

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
