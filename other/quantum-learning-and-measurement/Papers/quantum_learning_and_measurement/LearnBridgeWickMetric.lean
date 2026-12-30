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

public import Papers.quantum_learning_and_measurement.LearnBridgeDysonWick

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The operational envelope over all bounded Wick receivers
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

/-- `deviations` is given by `insert 0 {x | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ :
InnerProductSpace ℂ H) (_ : CompleteSpace H) (R : Receiver ι H G), x = ‖R.response P - R.response
Q‖}`. -/
def deviations (G : ℝ) (P Q : Spectrum ι M) : Set ℝ :=
  insert 0 {x | ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (R : Receiver ι H G),
    x = ‖R.response P - R.response Q‖}

/-- `metric` is given by `sSup (deviations G P Q)`. -/
def metric (G : ℝ) (P Q : Spectrum ι M) := sSup (deviations G P Q)

theorem deviations_bounded (G : ℝ) (P Q : Spectrum ι M) : BddAbove (deviations G P Q) := by
  refine ⟨2 * Real.exp (Receiver.growth M G),?_⟩
  rintro _ (rfl | ⟨H,hH,hI,hC,R,rfl⟩)
  · exact mul_nonneg zero_le_two (Real.exp_pos _).le
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (R.response_bound _) (R.response_bound _))

theorem metric_nonneg (G : ℝ) (P Q : Spectrum ι M) : 0 ≤ metric G P Q :=
  le_csSup (deviations_bounded _ _ _) (Set.mem_insert _ _)

theorem Receiver.le_metric {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : Receiver ι H G) (P Q : Spectrum ι M) :
    ‖R.response P - R.response Q‖ ≤ metric G P Q :=
  le_csSup (deviations_bounded _ _ _) (Or.inr ⟨H,_,_,_,R,rfl⟩)

theorem metric_symm (G : ℝ) (P Q : Spectrum ι M) : metric G P Q = metric G Q P := by
  suffices he : deviations G P Q = deviations G Q P by rw [metric,metric,he]
  ext x
  constructor <;> rintro (rfl | ⟨H,hH,hI,hC,R,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨H,_,_,_,R,norm_sub_rev _ _⟩
  · exact Or.inl rfl
  exact Or.inr ⟨H,_,_,_,R,norm_sub_rev _ _⟩

theorem metric_triangle (G : ℝ) (P Q U : Spectrum ι M) :
    metric G P U ≤ metric G P Q + metric G Q U := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  rintro _ (rfl | ⟨H,hH,hI,hC,R,rfl⟩)
  · exact add_nonneg (metric_nonneg _ _ _) (metric_nonneg _ _ _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (R.response Q) _).trans
    (add_le_add (R.le_metric _ _) (R.le_metric _ _))

theorem metric_four (G : ℝ) (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d) :
    metric G P Q ≤ Receiver.scale p M G * d := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  rintro _ (rfl | ⟨H,hH,hI,hC,R,rfl⟩)
  · exact mul_nonneg (Receiver.scale_nonneg _ _ hp) hd
  exact R.four h hp hd

theorem metric_covered {X : Type*} {D : X → Spectrum ι M} {a : ℝ}
    (h : Escape D a) (ha : 0 < a) (G : ℝ) :
    Calibration.Covered (fun x y => metric G (D x) (D y)) := by
  refine covered_of_escape h ha (p := 4) (by decide) ?_
  intro ε he
  have hc := Receiver.scale_nonneg M G (show 1 ≤ 4 by decide)
  let δ := ε/(Receiver.scale 4 M G + 1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,fun x y hh => (metric_four G hh (by decide) hd.le).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))


end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
