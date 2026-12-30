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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakPiecewise

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One subsequence of spectra for all two-time kernels on the square
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Subsequence
open Calibration.Subsequence Wick

variable {X ι : Type} [Fintype ι] {M G B : ℝ}
  {D : X → Spectrum ι M} {z : ℕ → X} {k n : ℕ}

open scoped Classical in
/-- `Kernels` is given by `∀ a b : Slot ι, Stable (single.prod single) (fun n => pair (D (z n)) a
b)`. -/
def Kernels (D : X → Spectrum ι M) (z : ℕ → X) :=
  ∀ a b : Slot ι, Stable (single.prod single) (fun n => pair (D (z n)) a b)

open scoped Classical in
theorem extract (D : X → Spectrum ι M) (z : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Kernels D (z ∘ φ) := by
  let F := fun (i : Slot ι × Slot ι) (n : ℕ) => pair (D (z n)) i.1 i.2
  have hc (_i : Slot ι × Slot ι) : 0 ≤ M := (D (z 0)).nonneg
  have hf (i n) : Measurable (F i n) := (pair_continuous _ _ _).measurable
  have hb (i n x) : ‖F i n x‖ ≤ M := pair_bound _ _ _ _
  have second : SecondCountableTopology (Lp ℂ 1 (single.prod single)) := by
    have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    have : MeasurableSpace.CountablyGenerated Domain := BorelSpace.countablyGenerated
    have : IsSeparable (single.prod single) := by infer_instance
    exact Lp.SecondCountableTopology
  obtain ⟨φ,hφ,h⟩ := diagonal (Y := fun _ => Domain) (fun _ => single.prod single) F hc hf hb
  exact ⟨φ,hφ,fun a b => h (a,b)⟩

open scoped Classical in
theorem Kernels.square (h : Kernels D z) (i j : ι) :
    Stable (single.prod single) (fun n t => (D (z n)).kernel i j (t.1-t.2)) :=
  h (true,i) (true,j)

open scoped Classical in
theorem Kernels.ordered (h : Kernels D z) (a b : Slot ι) :
    Stable (single.prod single) (fun n => bond (D (z n)) a b) := by
  let s := {t : Domain | atTime a t.1 ≤ atTime b t.2}
  have hs : MeasurableSet s :=
    (Timer.mk (some a) _ measurable_fst).compare (Timer.mk (some b) _ measurable_snd)
  have he (n) : bond (D (z n)) a b =
      @Set.piecewise Domain (fun _ => ℂ) s (pair (D (z n)) a (true,b.2)) (pair (D (z n)) a (false,
          b.2))
        (fun j => Classical.propDecidable (j ∈ s)) := by
    funext t
    by_cases ht : atTime a t.1 ≤ atTime b t.2 <;> simp [bond,s,Set.piecewise,pair,ht]
  simp_rw [he]
  apply Stable.piecewise (s := s) (B := M) (C := M) (h a (true,b.2)) (h a (false,b.2))
  · exact fun _ => (pair_continuous _ _ _).measurable
  · exact fun _ => pair_bound _ _ _
  · exact fun _ => (pair_continuous _ _ _).measurable
  · exact fun _ => pair_bound _ _ _
  · exact hs


end Subsequence
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
