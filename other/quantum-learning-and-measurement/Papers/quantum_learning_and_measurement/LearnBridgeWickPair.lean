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

public import Papers.quantum_learning_and_measurement.LearnBridgeContourCut

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrating one Wick pair on the physical triangle of two times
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

/-- Abbreviation for `ℝ × ℝ`. -/
abbrev Domain := ℝ × ℝ
/-- Abbreviation for `triangle 0 1`. -/
abbrev area : Set Domain := triangle 0 1

theorem square_finite : volume (time ×ˢ time) ≠ ∞ := by
  change (volume.prod volume) _ ≠ ∞
  rw [Measure.prod_prod]
  simp [time,Real.volume_Ico]

theorem area_finite : volume area ≠ ∞ :=
  measure_ne_top_of_subset Set.inter_subset_left square_finite

/-- `law` is given by `volume.restrict area`. -/
def law : Measure Domain := volume.restrict area

instance finite_law : IsFiniteMeasure law := by
  unfold law
  exact isFiniteMeasure_restrict.mpr area_finite

theorem half_area : volume.real area = 1/2 := by
  have h := ordered_split (fun _ => (1:ℂ)) (integrableOn_const square_finite)
  have h₁ : volume.real (time ×ˢ time) = 1 := by
    change (volume.prod volume).real (time ×ˢ time) = _
    simp [Measure.real,Measure.prod_prod,time,Real.volume_Ico]
  simp only [setIntegral_const,h₁,Complex.real_smul,mul_one,
    Complex.ofReal_one] at h
  have h₂ := congrArg Complex.re h
  simp only [Complex.add_re,Complex.ofReal_re,Complex.one_re] at h₂
  unfold area
  linarith

/-- `pair` is given by `if b.1 then P.kernel a.2 b.2 (z.1-z.2) else P.kernel b.2 a.2 (z.2-z.1)`.
-/
def pair (P : Spectrum ι M) (a b : Slot ι) (z : Domain) :=
  if b.1 then P.kernel a.2 b.2 (z.1-z.2) else P.kernel b.2 a.2 (z.2-z.1)

theorem pair_bound (P : Spectrum ι M) (a b : Slot ι) (z : Domain) :
    ‖pair P a b z‖ ≤ M := by
  unfold pair
  split <;> exact P.kernel_bound _ _ _

theorem pair_continuous (P : Spectrum ι M) (a b : Slot ι) :
    Continuous (pair P a b) := by
  unfold pair
  by_cases h : b.1 = true
  · simp only [h,ite_true]
    exact (P.kernel_continuous _ _).comp (continuous_fst.sub continuous_snd)
  simp only [h]
  exact (P.kernel_continuous _ _).comp (continuous_snd.sub continuous_fst)

/-- `addPair` is given by `atTime a z.1 :: atTime b z.2 :: l`. -/
def addPair (a b : Slot ι) (z : Domain) (l : List (Stamp ι)) :=
  atTime a z.1 :: atTime b z.2 :: l

/-- `integrand` is given by `pair P a b z * f (addPair a b z l)`. -/
def integrand (P : Spectrum ι M) (a b : Slot ι) (f : List (Stamp ι) → ℂ)
    (l : List (Stamp ι)) (z : Domain) := pair P a b z * f (addPair a b z l)

/-- `insertPair` is given by `∫ z, integrand P a b f l z ∂law`. -/
def insertPair (P : Spectrum ι M) (a b : Slot ι) (f : List (Stamp ι) → ℂ)
    (l : List (Stamp ι)) := ∫ z, integrand P a b f l z ∂law

omit [Fintype ι] in
theorem Tested.nonneg (h : Tested f B) : 0 ≤ B := (norm_nonneg _).trans (h.bounded [])

theorem Tested.integrand_bound (h : Tested f B) (P : Spectrum ι M) (a b : Slot ι)
    (l : List (Stamp ι)) (z : Domain) : ‖integrand P a b f l z‖ ≤ M*B := by
  rw [integrand,norm_mul]
  exact mul_le_mul (pair_bound _ _ _ _) (h.bounded _) (norm_nonneg _) P.nonneg


end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
