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

public import Papers.quantum_learning_and_measurement.LearnBridgeExpectation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! F43 D233, A53. The Gaussian and directional reports have the same
integral on each layer and each measurable set of observed directions. -/

open Matrix MeasureTheory QuantumLearning.Block QuantumLearning.Block.Learn
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace QuantumLearning.PaperAudit.Middle.Gaussian

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {i t : ℕ} {ρ : Mat D}

/-- `unitDirection` is given by `‖x‖⁻¹ • x`. -/
def unitDirection (x : Grid D (i + 1)) : Grid D (i+1) := ‖x‖⁻¹ • x

/-- `likelihood` is given by `mass (density t i x) (copies t ρ)`. -/
def likelihood (t i : ℕ) (ρ : Mat D) (x : Grid D (i + 1)) :=
  mass (density t i x) (copies t ρ)

omit [Nonempty D] in
private theorem weight_int (t i : ℕ) (ρ : Mat D) :
    Integrable (likelihood t i ρ) (ginibre D (i+1)) := by
  unfold likelihood
  simp_rw [mass_comm _ (copies t ρ)]
  exact (Lower.pairL (copies t ρ)).integrable_comp (density_int D t i)

omit [Nonempty D] in
private theorem weighted_gram (t i : ℕ) (ρ : Mat D) :
    Integrable (fun x => likelihood t i ρ x • gram x) (ginibre D (i+1)) := by
  have hi := (Lower.pairL (copies t ρ)).integrable_comp
    (density_moment_int t i (Q := (1 : Mat D)) (by simp) (s := 1/4) le_rfl)
  refine (hi.norm.const_mul 4).mono'
    ((weight_int t i ρ).aestronglyMeasurable.smul continuous_gram.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  change ‖likelihood t i ρ x • gram x‖ ≤ 4 * ‖mass (copies t ρ)
    (Real.exp (1/4 * mass (1 : Mat D) (gram x)) • density t i x)‖
  rw [mass_comm (copies t ρ), mass_smul, norm_mul, norm_smul, Real.norm_eq_abs (Real.exp _),
    abs_of_pos (Real.exp_pos _)]
  have hg : ‖gram x‖ ≤ 4*Real.exp (1/4 * mass (1 : Mat D) (gram x)) := by
    have he : mass (1 : Mat D) (gram x) = (gram x).trace.re := by rw [mass,one_mul]
    rw [he]
    linarith only [norm_le_trace (gram_nonneg x),Real.add_one_le_exp (1/4 * (gram x).trace.re)]
  rw [← mul_assoc, mul_comm (4 * _)]
  exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)

omit [DecidableEq D] in
private theorem radial_event
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Grid D (i + 1) → F} (hf : Integrable f (ginibre D (i + 1)))
    (h : ∀ (u : CircleGrid D i) (r : ℝ), 0 < r → f (r • u.val) = r ^ (2 * t) • f u.val)
    {A : Set (Grid D (i + 1))} (ha : MeasurableSet A) :
    ∫ x in unitDirection ⁻¹' A, f x ∂ginibre D (i+1) =
    coefficient (area D i) t • ∫ u : CircleGrid D i in {u | u.val ∈ A}, f u.val ∂surface D i := by
  have hdir : Measurable (unitDirection (D := D) (i := i)) :=
    measurable_norm.inv.smul measurable_id
  have hs := hdir ha
  have hu : MeasurableSet {u : CircleGrid D i | u.val ∈ A} := measurable_subtypeVal ha
  rw [← integral_indicator hs, ← integral_indicator hu]
  have he := integrate_directions (t := t)
    (g := {u : CircleGrid D i | u.val ∈ A}.indicator (fun u => f u.val))
    (z := fun _ => 1) (hf.indicator hs) (fun _ => zero_lt_one) (by
      intro u r hr
      have hd : unitDirection (r • u.val) = u.val := by
        rw [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
          norm_eq_of_mem_sphere u, mul_one, inv_smul_smul₀ hr.ne']
      by_cases hua : u.val ∈ A
      · have hrA : r • u.val ∈ unitDirection ⁻¹' A := by rw [Set.mem_preimage,hd]; exact hua
        rw [Set.indicator_of_mem hrA,Set.indicator_of_mem (show u ∈ {u | u.val ∈ A} from hua),
          h u r hr,smul_smul,mul_comm]
        ring_nf
      · have hrA : r • u.val ∉ unitDirection ⁻¹' A := by rw [Set.mem_preimage,hd]; exact hua
        rw [Set.indicator_of_notMem hrA,
          Set.indicator_of_notMem (show u ∉ {u | u.val ∈ A} from hua), smul_zero, smul_zero])
  simpa only [inv_one,one_pow,one_smul] using he

omit [Nonempty D] in
private theorem homogeneous (t i : ℕ) (ρ : Mat D) (x : Grid D (i + 1)) (r : ℝ) :
    likelihood t i ρ (r • x) = r^(2*t) * likelihood t i ρ x := by
  rw [likelihood,likelihood,density_scale,mass_smul]

private theorem gamma_step (m t : ℕ) (hm : 0 < m) :
    coefficient m (t+1) = (↑(m+t:ℕ) : ℝ) * coefficient m t := by
  rw [coefficient,coefficient,← Nat.add_assoc, Nat.cast_add, Nat.cast_one,
    Real.Gamma_add_one (by positivity),mul_div_assoc]

theorem directional_mass (t i : ℕ) (ρ : Mat D)
    {A : Set (Grid D (i + 1))} (ha : MeasurableSet A) :
    ∫ x in unitDirection ⁻¹' A, likelihood t i ρ x ∂ginibre D (i+1) =
    ∫ u : CircleGrid D i in {u | u.val ∈ A}, angularWeight t i ρ u ∂surface D i := by
  rw [radial_event (t := t) (weight_int t i ρ) (fun u r _ => homogeneous t i ρ u.val r) ha,
    ← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by rw [angularWeight,directionDensity,mass_smul]; rfl

theorem directional_first (t i : ℕ) (ρ : Mat D)
    {A : Set (Grid D (i + 1))} (ha : MeasurableSet A) :
    ∫ x in unitDirection ⁻¹' A, likelihood t i ρ x • gram x ∂ginibre D (i+1) =
    ∫ u : CircleGrid D i in {u | u.val ∈ A}, angularWeight t i ρ u •
      ((↑(area D i+t:ℕ):ℝ) • gram u.val) ∂surface D i := by
  have h (u : CircleGrid D i) (r : ℝ) (_ : 0 < r) :
      likelihood t i ρ (r • u.val) • gram (r • u.val) =
      r^(2*(t+1)) • (likelihood t i ρ u.val • gram u.val) := by
    rw [homogeneous,scale_gram,smul_smul,smul_smul,mul_add,mul_one,pow_add]
    congr 1
    ring
  rw [radial_event (weighted_gram t i ρ) h ha, gamma_step _ _ (area_pos _ _),← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only
  rw [angularWeight,directionDensity,mass_smul,smul_smul,smul_smul,likelihood]
  congr 1
  ring

/-- Conditioning is specified by integration on every observable event.
This identity also covers an observed set of probability zero. -/
theorem conditional_estimator (t i : ℕ) (ρ : Mat D)
    {A : Set (Grid D (i + 1))} (ha : MeasurableSet A) :
    ∫ x in unitDirection ⁻¹' A, likelihood t i ρ x •
      unitEstimator t (corrected i (gram x)) ∂ginibre D (i+1) =
    ∫ u : CircleGrid D i in {u | u.val ∈ A}, angularWeight t i ρ u •
      unitEstimator t (angularReport t i u) ∂surface D i := by
  let B := ((i+1:ℕ):ℝ) • (1 : Mat D)
  let G (u : CircleGrid D i) := (↑(area D i+t:ℕ):ℝ) • gram u.val
  have hc : Continuous G := by
    unfold G
    exact (continuous_gram.comp continuous_subtypeVal).const_smul (↑(area D i+t:ℕ):ℝ)
  have hw := angularWeight_continuous t i ρ
  have h₁ := (weighted_gram t i ρ).integrableOn (s := unitDirection ⁻¹' A)
  have h₂ := ((weight_int t i ρ).smul_const B).integrableOn (s := unitDirection ⁻¹' A)
  have h₃ := (compact_int (μ := surface D i) (hw.smul hc)).integrableOn
    (s := {u : CircleGrid D i | u.val ∈ A})
  change IntegrableOn (fun u => angularWeight t i ρ u •
    ((↑(area D i+t:ℕ):ℝ) • gram u.val)) _ _ at h₃
  have h₄ := ((compact_int (μ := surface D i) hw).smul_const B).integrableOn
    (s := {u : CircleGrid D i | u.val ∈ A})
  simp only [unitEstimator,angularReport,corrected,smul_comm _ (t:ℝ)⁻¹,smul_sub]
  simp_rw [← smul_sub (t:ℝ)⁻¹]
  rw [integral_smul,integral_smul,integral_sub h₁ h₂,integral_sub h₃ h₄,integral_smul_const,
    integral_smul_const,directional_mass t i ρ ha,directional_first t i ρ ha]


end QuantumLearning.PaperAudit.Middle.Gaussian
end

end Papers.quantum_learning_and_measurement
