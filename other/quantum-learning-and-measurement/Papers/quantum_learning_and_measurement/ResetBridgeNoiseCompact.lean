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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseSmooth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The least squared angle among all maxima forces a uniform angle
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Angle
open Finset Real

variable {ι : Type} [DecidableEq ι] {i j : ι} {a b : ι → ℝ} {S : Finset ι}

omit [DecidableEq ι] in
lemma compact (v : ℝ) : IsCompact (region ι v) := by
  rw [show region ι v = Set.univ.pi (fun _ => Set.Icc 0 (arccos v)) from
    Set.ext fun _ => Set.mem_univ_pi.symm]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

omit [DecidableEq ι] in
lemma nonempty (v : ℝ) : (region ι v).Nonempty :=
  ⟨fun _ => 0, fun _ => ⟨le_rfl,arccos_nonneg _⟩⟩

lemma continuous_gain (S : Finset ι) : Continuous (gain S) := by
  unfold gain retained
  fun_prop

omit [DecidableEq ι] in
lemma continuous_squareSum (S : Finset ι) : Continuous (squareSum S) := by
  unfold squareSum
  fun_prop

variable [Fintype ι]

theorem identical (hv : 0 ≤ v) :
    ∃ a ∈ region ι v, IsMaxOn (gain univ) (region ι v) a ∧ ∀ i j, a i = a j := by
  obtain ⟨b,hb,hbmax⟩ := (compact (ι:=ι) v).exists_isMaxOn (nonempty v)
    (continuous_gain univ).continuousOn
  have hc := (compact (ι:=ι) v).inter_right
    (isClosed_eq (continuous_gain univ) (continuous_const (y:=gain univ b)))
  obtain ⟨a,⟨ha,he⟩,hamin⟩ := hc.exists_isMinOn ⟨b,hb,rfl⟩
    (continuous_squareSum univ).continuousOn
  change gain univ a = gain univ b at he
  refine ⟨a,ha,fun _ hu => (hbmax hu).trans he.symm.le,?_⟩
  intro i j
  by_contra h
  obtain ⟨hgain,hdrop⟩ := average_pair hv ha h
  have hf := feasible ha i j
  have ht := le_antisymm (hbmax hf) (he.symm.le.trans hgain)
  exact hdrop.not_ge (hamin ⟨hf,ht⟩)

theorem uniform_maximum [Nonempty ι] (hv : 0 ≤ v) :
    ∃ x ∈ Set.Icc 0 (arccos v),
      ∀ a ∈ region ι v, gain univ a ≤ gain univ (fun _ : ι => x) := by
  obtain ⟨a,ha,hmax,he⟩ := identical (ι:=ι) hv
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  refine ⟨a i,ha i,fun b hb => ?_⟩
  rw [show (fun _ : ι => a i) = a from funext (he i)]
  exact hmax hb

end Angle
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
