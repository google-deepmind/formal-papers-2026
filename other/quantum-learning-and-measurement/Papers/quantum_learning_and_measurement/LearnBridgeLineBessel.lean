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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineDrive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint Bessel bound on all positive line frequencies and both quadratures
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

omit [Fintype I] in
theorem Located.disjoint (h : Located u) (s : Finset I) :
    Disjoint (s.image u) (s.image (fun i => -u i)) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  obtain ⟨j,_,hj⟩ := mem_image.mp hn'
  exact (neg_lt_zero.mpr (h.2 j)).not_ge (hj.symm ▸ (h.2 i).le)

theorem Located.collect (h : Located u) (f : ℤ → ℝ) :
    ∑ n ∈ univ.image u ∪ univ.image (fun i => -u i), f n =
      ∑ i, (f (u i) + f (-u i)) := by
  rw [sum_union (h.disjoint univ),sum_image h.1.injOn,sum_add_distrib]
  exact congrArg ((∑ i, f (u i)) + ·) (sum_image (fun _ _ _ _ he => h.1 (neg_injective he)))

namespace Setting
variable (D : Setting H G) (g : Seed)

/-- `signal` is given by `D.base t D.input`. -/
def signal (t : ℝ) := D.base t D.input
/-- `lin` is given by `lead (D.drive g n) r D.input`. -/
def lin (n : ℤ) (r : ℝ) := lead (D.drive g n) r D.input
/-- `block` is given by `Bessel.coeff (volume.restrict (Set.Ico 0 r)) (harmonic 1 n) D.signal`. -/
def block (n : ℤ) (r : ℝ) :=
  Bessel.coeff (volume.restrict (Set.Ico 0 r)) (harmonic 1 n) D.signal

theorem signal_strong : StronglyMeasurable D.signal :=
  (ContinuousLinearMap.apply ℂ H D.input).continuous.comp_stronglyMeasurable D.base_strong

theorem signal_le (t : ℝ) : ‖D.signal t‖ ≤ G := by
  exact ((D.base t).le_of_opNorm_le (D.base_le t) D.input).trans_eq (by rw [D.unit,mul_one])

theorem signal_test (hr : r ≤ 1) : Test (Set.Ico 0 r) D.signal G :=
  ⟨measurableSet_Ico,Set.Ico_subset_Ico_right hr,D.signal_strong,fun t _ => D.signal_le t,
    D.nonneg⟩

theorem wave_int (hr : r ≤ 1) (n : ℤ) :
    IntegrableOn (fun t => conj (harmonic 1 n t) • D.signal t) (Set.Ico 0 r) := by
  refine (D.signal_test hr).integrable.bdd_smul 1
    (Complex.continuous_conj.comp (wave_continuous _)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Complex.norm_conj,harmonic,wave_norm]

theorem lin_eq (hr : r ≤ 1) (n : ℤ) :
    D.lin g n r = (phase g/2) • D.block n r + (conj (phase g)/2) • D.block (-n) r := by
  have hi := (ContinuousLinearMap.apply ℂ H D.input).integral_comp_comm
    ((D.driven g n).integrableOn r)
  change (∫ t in Set.Ico 0 r, D.drive g n t D.input) = D.lin g n r at hi
  rw [← hi,block,block,Bessel.coeff,Bessel.coeff,← integral_smul,← integral_smul]
  refine Eq.trans ?_ (integral_add ((D.wave_int hr n).smul (phase g/2))
    ((D.wave_int hr (-n)).smul (conj (phase g)/2)))
  refine setIntegral_congr_fun measurableSet_Ico fun t _ => ?_
  change waveAt g n t • D.signal t = _
  simp only [← Complex.coe_smul,waveAt_expand,add_smul,mul_smul]

theorem lin_sq (hr : r ≤ 1) (n : ℤ) :
    ‖D.lin g n r‖^2 ≤ ‖phase g‖^2/2 * (‖D.block n r‖^2 + ‖D.block (-n) r‖^2) := by
  rw [D.lin_eq g hr]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  simp only [norm_smul,norm_div,Complex.norm_ofNat,Complex.norm_conj]
  nlinarith [sq_nonneg (‖phase g‖ * (‖D.block n r‖ - ‖D.block (-n) r‖))]

theorem linear_bessel (hu : Located u) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, ‖D.lin g (u i) r‖^2 ≤ (‖phase g‖ * G)^2 * r / 2 := by
  have hf : IsFiniteMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) :=
    ⟨by simp [Real.volume_Ico]⟩
  have hh := (D.signal_test hr.2).bessel (harmonic_system zero_lt_one)
    (Set.Subset.refl _) (univ.image u ∪ univ.image (fun i => -u i))
  rw [hu.collect,Measure.real,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hr.1] at hh
  refine (sum_le_sum fun i _ => D.lin_sq g hr.2 (u i)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ‖phase g‖^2 / 2)).trans_eq (by ring)


end Setting
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
