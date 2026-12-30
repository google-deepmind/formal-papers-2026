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

public import Papers.quantum_learning_and_measurement.DustFieldMotion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Derivatives of a finite projected mass quadrupole
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


variable {ι : Type*} {x : ι → Track}

/-- `collect` is given by `∑ i ∈ s, component (m i) (x i) t`. -/
def collect (s : Finset ι) (m : ι → ℂ) (x : ι → Track)
    (component : ℂ → Track → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, component (m i) (x i) t

theorem sum_deriv (s : Finset ι) (m : ι → ℂ) (h : ∀ i ∈ s, Regular (x i))
    (t : ℝ) :
    HasDerivAt (collect s m x moment) (collect s m x first t) t ∧
    HasDerivAt (collect s m x first) (collect s m x strain t) t ∧
    HasDerivAt (collect s m x strain) (collect s m x third t) t ∧
    HasDerivAt (collect s m x third) (2*collect s m x field t) t := by
  refine ⟨?_,?_,?_,?_⟩
  · exact HasDerivAt.fun_sum (fun i hi => (single (h i hi) (m i) t).1)
  · exact HasDerivAt.fun_sum (fun i hi => (single (h i hi) (m i) t).2.1)
  · exact HasDerivAt.fun_sum (fun i hi => (single (h i hi) (m i) t).2.2.1)
  · rw [collect,Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun i hi => (single (h i hi) (m i) t).2.2.2)

theorem radiates (s : Finset ι) (m : ι → ℂ) (h : ∀ i ∈ s, Regular (x i)) :
    Radiates (collect s m x moment) (collect s m x field) :=
  ⟨⟨collect s m x first,collect s m x strain,collect s m x third,sum_deriv s m h⟩⟩

theorem subtract {Q₁ Q₂ E₁ E₂ : ℝ → ℂ} (h : Radiates Q₁ E₁) (g : Radiates Q₂ E₂) :
    Radiates (fun t => Q₁ t-Q₂ t) (fun t => E₁ t-E₂ t) := by
  obtain ⟨a,b,c,h₁⟩ := h.differentiates
  obtain ⟨d,e,f,h₂⟩ := g.differentiates
  refine ⟨⟨fun t => a t-d t,fun t => b t-e t,fun t => c t-f t,fun t => ?_⟩⟩
  rw [mul_sub]
  exact ⟨(h₁ t).1.fun_sub (h₂ t).1,(h₁ t).2.1.fun_sub (h₂ t).2.1,
    (h₁ t).2.2.1.fun_sub (h₂ t).2.2.1,(h₁ t).2.2.2.fun_sub (h₂ t).2.2.2⟩

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
