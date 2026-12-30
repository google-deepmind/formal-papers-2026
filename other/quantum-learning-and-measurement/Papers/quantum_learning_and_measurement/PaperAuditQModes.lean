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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabSensitivity
public import Papers.quantum_learning_and_measurement.LearnBridgeSpectralDensity
public import Papers.quantum_learning_and_measurement.LearnBridgeWindowOperational

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# What the tapered matrices determine

The sum rule holds entry by entry. Their equality is equivalent to
equality of the covariances on the closed lag interval, including both
ends where the triangular weight vanishes. For a positive coupling
budget this is also equivalent to equality of every laboratory output.
-/

open MeasureTheory Filter
open scoped ComplexOrder
noncomputable section
namespace QuantumLearning.Stationary
variable {ι : Type} [Fintype ι] {M G : ℝ}

namespace Spectrum
variable (P Q : Spectrum ι M)

/-- `modes` is given by `Matrix.of fun i j => P.mode i j n`. -/
def modes (n : ℤ) : Matrix ι ι ℂ := Matrix.of fun i j => P.mode i j n

theorem modes_pos (n : ℤ) : (P.modes n).PosSemidef := by
  have he : P.modes n = Matrix.gram ℂ (fun i => P.coefficient i n) := by
    ext i j
    exact P.mode_gram i j n
  rw [he]
  exact Matrix.posSemidef_gram ℂ _

theorem mode_sum (i j : ι) :
    HasSum (P.mode i j) (2 * ∫ w, P.entry i j w ∂P.ν) := by
  have h := (P.half_series i j (t := 0) (by norm_num [lags])).mul_left 2
  simp only [damped,triangular,abs_zero,sub_zero,one_smul,kernel,tone,wave,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,mul_one,
    half,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at h
  simpa only [← mul_assoc,show (2:ℂ) * (1/2) = 1 by norm_num,one_mul] using h

theorem modes_iff_window :
    P.modes = Q.modes ↔ ∀ i j, Set.EqOn (P.kernel i j) (Q.kernel i j) (Set.Icc (-1) 1) := by
  constructor
  · intro h i j
    have hi : Set.EqOn (P.kernel i j) (Q.kernel i j) (Set.Ioo (-1) 1) := by
      intro t ht
      have hl : t ∈ lags := ⟨ht.1,ht.2.le⟩
      have ha : 0 < triangular t := sub_pos.mpr (abs_lt.mpr ht)
      have he (n : ℤ) : P.mode i j n = Q.mode i j n :=
        congrArg (fun f : ℤ → Matrix ι ι ℂ => f n i j) h
      have hP := P.half_series i j hl
      simp only [half,he] at hP
      exact (smul_right_inj ha.ne').mp (hP.unique (Q.half_series i j hl))
    have hc := hi.closure (P.kernel_continuous _ _) (Q.kernel_continuous _ _)
    rwa [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at hc
  · intro h
    funext n
    ext i j
    change P.mode i j n = Q.mode i j n
    rw [P.mode_fourier,Q.mode_fourier]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [damped,damped,h i j (show t ∈ Set.Icc (-1) 1 from ⟨ht.1.le,ht.2⟩)]

end Spectrum
namespace MatrixLaw
variable (P : MatrixLaw ι M)

theorem modes_total :
    HasSum P.spectrum.modes (Matrix.of fun i j => 2 * matrixCoefficient i j (P.μ Set.univ)) := by
  refine Matrix.hasSum_iff.mpr fun i j => ?_
  have he := P.spectrum_recovers i j MeasurableSet.univ
  rw [Measure.restrict_univ] at he
  have hs := P.spectrum.mode_sum i j
  rw [he] at hs
  exact hs

theorem trace_total :
    HasSum (fun n => (P.spectrum.modes n).trace) ((2 * trace ι (P.μ Set.univ) : ℝ) : ℂ) := by
  rw [← P.ν_real MeasurableSet.univ]
  have he : (fun n => (P.spectrum.modes n).trace) = (fun n => (P.spectrum.power n : ℂ)) :=
    funext P.spectrum.mode_trace
  rw [he]
  exact Complex.hasSum_ofReal.mpr P.spectrum.power_total

end MatrixLaw
namespace Lab
open Control.Cq
variable {X : Type} (D : X → Spectrum ι M) (x y : X)

theorem zero_iff_modes (hg : 0 < G) :
    distance G D x y = 0 ↔ (D x).modes = (D y).modes := by
  constructor
  · intro h
    have he : distance G id (D x) (D y) = 0 := by
      rw [distance_exact]
      rwa [distance_exact] at h
    funext n
    ext i j
    have hl := mode_difference (Wick.Readout.Tuning.fixed M hg) (D x) (D y) n i j
    rw [he,mul_zero] at hl
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hl)
  · intro h
    have he (i j : ι) (n : ℤ) : (D x).mode i j n = (D y).mode i j n :=
      congrArg (fun f : ℤ → Matrix ι ι ℂ => f n i j) h
    apply le_antisymm _ ((geometry G D).nonneg x y)
    change distance G D x y ≤ 0
    rw [distance_exact]
    have hu := Dual.Window.four (D x) (D y) G
    simpa [he, Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)] using hu

theorem outputs_iff_window (hg : 0 < G) :
    (∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
      (R : X → State Ω I), Physical G D R → R x = R y) ↔
    ∀ i j, Set.EqOn ((D x).kernel i j) ((D y).kernel i j) (Set.Icc (-1) 1) := by
  rw [← Spectrum.modes_iff_window,← zero_iff_modes D x y hg]
  constructor
  · intro h
    apply le_antisymm _ ((geometry G D).nonneg x y)
    refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨Ω,I,hΩ,hI,hD,R,hR,rfl⟩)
    · exact le_rfl
    exact ((half_zero_iff _ _ ((hR.enlarge.total x).trans
      (hR.enlarge.total y).symm)).mpr (h Ω I R hR)).le
  · exact fun h _ _ _ _ _ _ hR => hR.invariant h

end Lab

end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
