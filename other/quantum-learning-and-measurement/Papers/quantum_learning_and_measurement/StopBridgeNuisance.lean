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

public import Papers.quantum_learning_and_measurement.StopBridgeBenchmark

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous calibration in the full finite stopping experiment

The target is an arbitrary nonzero linear functional. Calibration is tested
in all directions, while a single recorded design is selected at the outset.
The lower bound covers arbitrary memory in isolated archives.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Layout
variable (T : Layout E)

/-- `all` is given by `fun _ _ P => Physical T P`. -/
def all : Procedures E := fun _ _ P => Physical T P
/-- `simple` is given by `fun _ _ P => QubitTree T P`. -/
def simple : Procedures E := fun _ _ P => QubitTree T P

theorem recorded {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}
    (h : Draw T.simple Ω P) : Starts T P := by
  cases h with
  | mix _ hw ht hd =>
    exact Starts.mix (fun i => (hw i).le) ht (fun i => QubitTree.starts (hd i))

variable [FiniteDimensional ℝ E]

theorem benchmark : Benchmark T.simple T.all {G | Design T G} T.value := by
  refine ⟨T.supports, ?_, fun h => (T.recorded h).physical, fun h => Physical.lawBound h⟩
  intro G h
  obtain ⟨Ω, f, P, Y, hp, hm⟩ := Design.realized h
  exact ⟨Ω, f, P, Y, hp, hp.physical.lawBound.toLaw, hm⟩

theorem precision (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → T.value v ≤ T.value w) ∧
      ((T.value v = 0 ∧ risks T.all g = ∅) ∨
       (0 < T.value v ∧ IsLeast (risks T.all g) (1 / T.value v) ∧
         1 / T.value v ∈ risks (Draw T.simple) g)) := T.benchmark.exact g hg

theorem attaining_design {g : E →L[ℝ] ℝ} {v : E} (hv : g v = 1)
    (hp : 0 < T.value v) (hm : ∀ w, g w = 1 → T.value v ≤ T.value w) :
    ∃ (ι : Type) (_ : Fintype ι) (Ω : ι → Type) (_ : ∀ i, Fintype (Ω i))
      (w : ι → ℝ) (P : ∀ i, Ω i → E → ℝ) (Y : (Σ i, Ω i) → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ E + 1 ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, QubitTree T (P i)) ∧ Physical T (mixed w P) ∧ Calibrated (mixed w P) Y g ∧
      risk (mixed w P) Y = 1 / T.value v := by
  obtain ⟨Ω, _, P, Y, hd, hy, he⟩ := T.benchmark.attain hv hp hm
  have hb := (T.recorded hd).physical
  cases hd with
  | @mix ι f Ω g w P hc hw ht ht' =>
    exact ⟨ι, f, Ω, g, w, P, Y, hc, hw, ht, ht', hb, hy, he⟩

end Layout

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
