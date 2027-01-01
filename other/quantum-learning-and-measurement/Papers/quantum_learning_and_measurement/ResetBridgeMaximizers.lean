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

public import Papers.quantum_learning_and_measurement.ResetBridgeCompactBox

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Convergence of all maximizing choices, with no selection assumption
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


open Filter Topology
namespace Candidate

variable {α : Type*} {F : Filter α} {f : α → Candidate}


lemma feasible_zero {γ : Angle} (h : deficit γ ≤ probability) : Domain γ probability 0 where
  prior := Set.Ioo_subset_Icc_self probability_bounds
  factor := ⟨le_rfl,zero_le_one⟩
  stop := by rw [mul_zero]; exact sub_nonneg.mpr probability_bounds.2.le
  live := by rwa [sub_zero,mul_one]

/-- `benchmark` is given by `if h : deficit c.γ ≤ probability then
⟨c.γ,c.positive,probability,0,feasible_zero h⟩ else c`. -/
def benchmark (c : Candidate) : Candidate :=
  if h : deficit c.γ ≤ probability then
    ⟨c.γ,c.positive,probability,0,feasible_zero h⟩ else c

lemma bench_angle (c : Candidate) : c.benchmark.γ = c.γ := by
  unfold benchmark
  split <;> rfl

lemma bench_le (c : Candidate) (a : Bool) (h : c.best a) : c.benchmark.value ≤ c.value := by
  have he := c.benchmark.upper a
  rwa [c.bench_angle,← (show _ = _ from h)] at he

lemma bench_limit (h : shrinks F f) :
    Tendsto (fun i => (f i).benchmark.value) F (𝓝 coefficient) := by
  have h₁ : shrinks F (fun i => (f i).benchmark) := by
    simp only [shrinks,bench_angle]
    exact h
  have he : ∀ᶠ i in F, (f i).benchmark.p = probability ∧ (f i).benchmark.t = 0 := by
    filter_upwards [(small_deficit h).eventually (gt_mem_nhds probability_bounds.1)]
      with i hi
    rw [benchmark,dite_eq_left hi.le]
    exact ⟨rfl,rfl⟩
  rw [← limiting_attained]
  exact joint_limit h₁ (tendsto_const_nhds.congr' (he.mono fun _ h' => h'.1.symm))
    (tendsto_const_nhds.congr' (he.mono fun _ h' => h'.2.symm))
      probability_bounds.1.le zero_le_one

theorem best_limit (h : shrinks F f) {a : Bool} (hb : ∀ᶠ i in F, (f i).best a) :
    Tendsto (fun i => (f i).value) F (𝓝 coefficient) := by
  have hu := (uniform h).add (tendsto_const_nhds (x := coefficient))
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (bench_limit h) hu
    (hb.mono fun i hi => (f i).bench_le a hi) ?_
  exact Eventually.of_forall fun i => by
    linarith only [limiting_le (f i).valid.prior (f i).valid.factor]

theorem best_parameters (h : shrinks F f) {a : Bool} (hb : ∀ᶠ i in F, (f i).best a) :
    Tendsto (fun i => (f i).p) F (𝓝 probability) ∧ Tendsto (fun i => (f i).t) F (𝓝 0) := by
  have hv := best_limit h hb
  have he (L : Filter α) (hl : L ≤ F) (hL : L.NeBot) (p t : ℝ)
      (h₀ : p ∈ Set.Icc (0:ℝ) 1) (h₁ : t ∈ Set.Icc (0:ℝ) 1)
      (hp : Tendsto (fun i => (f i).p) L (𝓝 p))
      (ht : Tendsto (fun i => (f i).t) L (𝓝 t)) : p = probability ∧ t = 0 := by
    have h' : Tendsto (fun i => (f i).γ.θ) F (𝓝 0) := h
    have hj := joint_limit (f := f) (F := L) (h'.mono_left hl) hp ht h₀.1 h₁.2
    exact limiting_unique h₀ h₁ (tendsto_nhds_unique (hv.mono_left hl) hj).le
  constructor
  · refine compact_box f ?_
    intro L hl hL p t h₀ h₁ hp ht
    rwa [← (he L hl hL p t h₀ h₁ hp ht).1]
  · refine compact_box f ?_
    intro L hl hL p t h₀ h₁ hp ht
    rwa [← (he L hl hL p t h₀ h₁ hp ht).2]

end Candidate
end Three
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
