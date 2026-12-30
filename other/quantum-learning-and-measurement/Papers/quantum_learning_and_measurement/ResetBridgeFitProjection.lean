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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitGather

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}

variable {E : Type} [NormedAddCommGroup E] {p : ι → Eval n E}


lemma risk_triangle (x y z : E) :
    risk x y ≤ 2 * (risk x z + risk y z) := by
  have h := norm_sub_le_norm_sub_add_norm_sub y z x
  rw [norm_sub_rev y z] at h
  unfold risk
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖z-x‖ - ‖z-y‖)]

lemma errors_nonneg (s : Finset ι) (x y : ι → E) : 0 ≤ errors s x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma errors_triangle (s : Finset ι) (x y z : ι → E) :
    errors s x y ≤ 2 * (errors s x z + errors s y z) := by
  rw [errors,errors,errors,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => risk_triangle _ _ _

lemma fit_projection {F : Type} [TopologicalSpace F] {s : Set F}
    (hc : IsCompact s) (hne : s.Nonempty)
    (a : F → ι → E) (ha : ∀ i, Continuous fun X => a X i) [Fintype ι] :
    ∃ Y : (ι → E) → F, (∀ x, Y x ∈ s) ∧
      ∀ x, ∀ X ∈ s, errors Finset.univ (a X) (a (Y x)) ≤ 4 * errors Finset.univ (a X) x := by
  have h (x : ι → E) : Continuous fun X => errors Finset.univ (a X) x := by
    unfold errors risk
    apply continuous_finsetSum
    intro i _
    exact (continuous_const.sub (ha i)).norm.pow _
  choose Y hy hm using fun x => hc.exists_isMinOn hne (h x).continuousOn
  refine ⟨Y,hy,fun x X hx => ?_⟩
  have hh : errors Finset.univ (a (Y x)) x ≤ errors Finset.univ (a X) x := hm x hx
  exact (errors_triangle _ _ _ x).trans (by linarith)

omit [Nonempty n] [Fintype n] in
theorem project {s : Set (Mat n)} (hc : IsCompact s) (hne : s.Nonempty)
    (hs : ∀ X ∈ s, proc V X) (a : Mat n → ι → E)
    (ha : ∀ i, Continuous fun X => a X i) [Fintype ι] :
    ∃ Y : (ι → E) → Model V, (∀ x, (Y x).val ∈ s) ∧
      ∀ x, ∀ X ∈ s, errors Finset.univ (a X) (a (Y x)) ≤ 4 * errors Finset.univ (a X) x := by
  obtain ⟨Y,hy,he⟩ := fit_projection hc hne a ha
  exact ⟨fun x => ⟨Y x,hs _ (hy x)⟩,hy,he⟩

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
