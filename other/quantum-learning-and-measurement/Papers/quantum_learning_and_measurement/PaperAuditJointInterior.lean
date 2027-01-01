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

public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.quantum_learning_and_measurement.ResetBridgePolar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strict contraction inside a symmetric moment set
-/

noncomputable section
namespace QuantumLearning.Several

open StopBridge Reset.Precision Set


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {x y : E}

/-- The center belongs to the relative interior even for a singular family. -/
theorem center_mem (hc : Convex ℝ K) (hn : K.Nonempty)
    (hs : ∀ z ∈ K, -z ∈ K) : 0 ∈ intrinsicInterior ℝ K := by
  obtain ⟨z,hz⟩ := (intrinsicInterior_nonempty hc).mpr hn
  have h := hs z (intrinsicInterior_subset hz)
  have hh : -z ∈ intrinsicClosure ℝ K := subset_intrinsicClosure h
  apply hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz hh
  exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by simp⟩

theorem contract (hc : Convex ℝ K) (hn : K.Nonempty)
    (hs : ∀ z ∈ K, -z ∈ K) (hx : x ∈ closure K)
    {c : ℝ} (hp : 0 < c) (hq : c < 1) : c • x ∈ K := by
  have hx' : x ∈ intrinsicClosure ℝ K := by rw [intrinsicClosure_eq_closure]; exact hx
  have h₀ := center_mem hc hn hs
  apply intrinsicInterior_subset (𝕜 := ℝ)
  apply hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior h₀ hx'
  exact ⟨1-c,c,sub_pos.mpr hq,hp,by ring,by simp⟩

open scoped Pointwise

omit [FiniteDimensional ℝ E] in
theorem symmetric_hull (hs : ∀ z ∈ K, -z ∈ K) :
    ∀ z ∈ convexHull ℝ K, -z ∈ convexHull ℝ K := by
  have hc := (convex_convexHull ℝ K).neg
  have h : K ⊆ -convexHull ℝ K := fun z hz => subset_convexHull ℝ K (hs z hz)
  exact fun _ hz => convexHull_min h hc hz

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
