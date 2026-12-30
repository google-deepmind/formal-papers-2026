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

public import Papers.quantum_learning_and_measurement.ResetBridgeTen
public import Papers.quantum_learning_and_measurement.StopBridgeDeclared
public import Papers.quantum_learning_and_measurement.StopBridgePairReport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Directional records for a finite-dimensional process family

The origin is the nominal parameter. Only derivatives along lines
through that point are required. A local model can be extended away
from the origin by a fixed valid process.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


/-- Fields of `Surface` for directional records for a finite-dimensional process family: `proper`,
`valid`, `slope`. -/
structure Surface (V : Submodule ℝ (Mat n)) (f : E → Mat n)
    (A : E →L[ℝ] Mat n) : Prop where
  /-- `Surface.proper` has type `traceless V`. -/
  proper : traceless V
  /-- `Surface.valid` has type `∀ x, proc V (f x)`. -/
  valid : ∀ x, proc V (f x)
  /-- `Surface.slope` has type `∀ v, HasDerivAt (StopBridge.line v f) (A v) 0`. -/
  slope : ∀ v, HasDerivAt (StopBridge.line v f) (A v) 0

@[simp] theorem at_origin {α : Type} (f : E → Mat α) (v : E) :
    StopBridge.line v f 0 = f 0 := by simp [StopBridge.line]

/-- `earned` is given by `StopFilter.information (observe v P)`. -/
def earned (P : Ω → E → ℝ) (v : E) := StopFilter.information (observe v P)

/-- `outcomes` is given by `rp (H y) (copies M (f x))`. -/
def outcomes (H : Ω → Mat (Fin M → n)) (f : E → Mat n) (y : Ω) (x : E) :=
  rp (H y) (copies M (f x))

/-- `allInfo` is given by `jAll V m (f 0) (A v)`. -/
def allInfo (V : Submodule ℝ (Mat n)) (f : E → Mat n) (A : E →L[ℝ] Mat n)
    (v : E) (m : ℕ) := jAll V m (f 0) (A v)

/-- `two` is given by `design V (f 0) (A v) m`. -/
def two (V : Submodule ℝ (Mat n)) (f : E → Mat n) (A : E →L[ℝ] Mat n)
    (v : E) (m : ℕ) := design V (f 0) (A v) m

namespace Surface
variable (h : Surface V f A)

include h

omit [Nonempty n] in
theorem tangent_data (v : E) :
    (A v).IsHermitian ∧ ∃ U W : Mat n, f 0 = U * Uᴴ ∧ A v = W * Uᴴ + U * Wᴴ := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (h.valid 0).1.nonneg
  rw [star_eq_conjTranspose] at hU
  obtain ⟨_,_,hd,_,_,W,hw⟩ := curve_data (by norm_num : (0:ℝ) ∈ Set.Ioo (-1) 1)
    (fun x _ => h.valid (x • v)) (h.slope v) ((at_origin f v).trans hU)
  exact ⟨hd,U,W,hU,hw⟩

theorem ten (v : E) (hm : 0 < M) :
    two V f A v M ≤ allInfo V f A v M ∧ allInfo V f A v M ≤ 10 * two V f A v M := by
  simpa only [two,allInfo,at_origin] using design_bounds (f := StopBridge.line v f) h.proper
    (by norm_num : (0:ℝ) ∈ Set.Ioo (-1) 1) (fun x _ => h.valid (x • v)) (h.slope v) hm

theorem star_positive (v : E) : 0 ≤ jStar V (f 0) (A v) := by
  simpa only [at_origin] using star_nonneg (f := StopBridge.line v f) h.proper
    (by norm_num : (0:ℝ) ∈ Set.Ioo (-1) 1) (fun x _ => h.valid (x • v)) (h.slope v)

variable {H : Ω → Mat (Fin M → n)}

omit [Nonempty n] in
theorem outcome_law (hh : ∀ i, (H i).PosSemidef) (ht : normalized V (∑ i, H i)) :
    Law (outcomes H f) := by
  refine ⟨fun v => ⟨fun i t => ?_,fun i => ?_⟩,fun x => ?_⟩
  · exact rp_nonneg (hh i) (copies_psd _ (h.valid (t • v)).1)
  · exact (law_derivative (h.slope v) H i).differentiableAt
  · simp only [outcomes,rp,← Complex.re_sum,← trace_sum,← Matrix.sum_mul]
    exact congrArg Complex.re (ht (fun _ => f x) (fun _ => h.valid x))

omit [Nonempty n] in
theorem outcome_info (hh : ∀ i, (H i).PosSemidef) (v : E) :
    earned (outcomes H f) v = fisher H (f 0) (A v) := by
  change lawInformation H (StopBridge.line v f) 0 = _
  rw [lawInformation_eq (h.valid _).1 (h.slope v) hh,at_origin]

theorem outcome_bound (hh : ∀ i, (H i).PosSemidef) (ht : normalized V (∑ i, H i)) (v : E) :
    earned (outcomes H f) v ≤ allInfo V f A v M := by
  obtain ⟨_,U,W,hu,hw⟩ := h.tangent_data v
  rw [h.outcome_info hh]
  exact fisher_le_jAll h.proper (h.valid 0) hu ⟨W,hw⟩ hh ht

end Surface
end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
