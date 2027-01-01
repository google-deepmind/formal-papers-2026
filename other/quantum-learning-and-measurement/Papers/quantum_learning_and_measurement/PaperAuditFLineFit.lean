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

public import Papers.quantum_learning_and_measurement.PaperAuditFLineDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A one-qubit estimate of the power at a specified lattice line

The same two-level setting is repeated for every preparation. The
reported spectrum is a member of the original moment class.
-/

noncomputable section
namespace QuantumLearning.Stationary.Lines.Known

open Bands Spectrum Wick Wick.Readout Calibration ProductTest Info
open Operational (clean clean_law)

variable {ι : Type} [Fintype ι] {M s G p ε : ℝ} {m : ℤ} {N : ℕ}

/-- Abbreviation for `{a : ℝ // admissible M s (m,a)}`. -/
abbrev Power (M s : ℝ) (m : ℤ) := {a : ℝ // admissible M s (m,a)}

/-- `model` is given by `spike i z.property`. -/
def model (i : ι) (z : Power M s m) : Spectrum ι M := spike i z.property

theorem proper (i : ι) (z : Power M s m) : Moment (model i z) s :=
  spike_moment i z.property

variable (T : Tuning M G) (i : ι)

/-- Probability of success of the binary resonant measurement. -/
def parameter (z : Power M s m) : Set.Icc (0:ℝ) 1 :=
  ⟨(resonance T i m).probability (model i z),
    (resonance T i m).nonneg_probability _, (resonance T i m).probability_le _⟩

theorem parameter_eq (hm : 0 < m) (z : Power M s m) :
    (parameter T i z).val = responseAt T z.val := by
  simp only [parameter, model, resonant_law T i z.property hm hm.le,ite_true]

/-- Every data value has a nearest response with admissible power. -/
theorem projection (hM : 0 ≤ M) (s : ℝ) (m : ℤ) (y : ℝ) :
    ∃ a : Power M s m, ∀ b : Power M s m,
      |y - responseAt T a.val| ≤ |y - responseAt T b.val| := by
  let W : Set ℝ := {a | admissible M s (m,a)}
  have hw : IsCompact W := by
    apply (isCompact_Icc (a := (0:ℝ)) (b := M)).of_isClosed_subset
    · change IsClosed ({a : ℝ | 0 ≤ a} ∩ {a : ℝ | a * profile s (freq m) ≤ M})
      exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_le (continuous_id.mul continuous_const) continuous_const)
    exact fun a ha => ⟨ha.1,admissible.mass ha⟩
  have hz : (0:ℝ) ∈ W := ⟨le_rfl,by simpa only [zero_mul] using hM⟩
  have hf : Continuous (fun u => |y - responseAt T u|) := by
    unfold responseAt
    fun_prop
  obtain ⟨a,ha,h⟩ := hw.exists_isMinOn ⟨0,hz⟩ hf.continuousOn
  exact ⟨⟨a,ha⟩,fun b => h b.property⟩

/-- `constant` is given by `Receiver.scale 1 M G * multiplier T`. -/
def constant := Receiver.scale 1 M G * multiplier T

theorem constant_nonneg : 0 ≤ constant T :=
  mul_nonneg (Receiver.scale_nonneg _ _ le_rfl) (multiplier_pos T).le

/-- The fit is uniformly stable in the full physical distance. -/
theorem stability (hm : 0 < m) (a b : Power M s m) (y : ℝ)
    (h : |y - responseAt T b.val| ≤ |y - responseAt T a.val|) :
    Lab.distance G id (model i a) (model i b) ≤ constant T * |y-(parameter T i a).val| := by
  have hb : T.amp^2*|a.val - b.val|/8 ≤ |responseAt T a.val - responseAt T b.val| := by
    rcases le_total b.val a.val with hba|hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      exact (responsive T b.property.1 hba a.property.mass).trans (le_abs_self _)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab),abs_sub_comm]
    exact (responsive T a.property.1 hab b.property.mass).trans (le_abs_self _)
  have ht := abs_sub_le (responseAt T a.val) y (responseAt T b.val)
  rw [abs_sub_comm (responseAt T a.val) y] at ht
  rw [parameter_eq T i hm,constant,mul_assoc]
  refine (line_distance i a.property b.property).trans
    (mul_le_mul_of_nonneg_left ?_ (Receiver.scale_nonneg _ _ le_rfl))
  rw [multiplier,div_mul_eq_mul_div,le_div_iff₀ (pow_pos T.positive 2)]
  linarith only [hb, ht, h]

/-- A single application of the setting is an allowed laboratory trial. -/
theorem trial (s : ℝ) (m : ℤ) :
    Lab.BitTrial (Lab.small G (model (M := M) (s := s) (m := m) i))
      clean Bool (fun z => coin (parameter T i z)) := by
  refine Lab.BitTrial.privateChoice Dark.solo
    (fun _ z => coin (parameter T i z)) (fun _ => ?_) _ (fun z f => ?_)
  · exact Lab.Short.setup _ (resonance T i m) (by decide)
  rw [Law.const,clean_law]


/-- One batch of independent copies of the same allowed binary trial. -/
theorem repeated (s : ℝ) (m : ℤ) (N : ℕ) (fit : (Fin N → Bool) → Power M s m) :
    Policy (Lab.BitTrial (Lab.small G (model (M := M) (s := s) (m := m) i)) clean)
      (fun f : Power M s m → ℝ => f) 1 N
      (fun z f => (iid (coin (parameter T i z)) N).avg (fun w => f (fit w))) := by
  let D : Batch (Lab.BitTrial (Lab.small G (model (M := M) (s := s) (m := m) i)) clean) N :=
    ⟨fun _ => Bool,fun _ => inferInstance,fun _ z => coin (parameter T i z),
      fun _ => trial T i s m⟩
  exact Policy.step (r := 0) (N := 0) D
    (fun w _ (f : Power M s m → ℝ) => f (fit w)) (fun w => Policy.finish (fit w))

/-- At every positive integer frequency in the packing, a one-batch
estimator attains the desired fixed confidence for all allowed powers.
The preparation bound is inverse quadratic, with no frequency penalty. -/
theorem known_line (hM : 0 ≤ M) (s : ℝ) (hm : 0 < m) (hN : 0 < N)
    (he : 0 < ε) (hsize : (constant T) ^ 2 ≤ (1 - p) * ε ^ 2 * N) :
    ∃ K : Power M s m → (Power M s m → ℝ) → ℝ,
      Policy (Lab.BitTrial (Lab.small G (model (M := M) (s := s) (m := m) i)) clean)
        (fun f : Power M s m → ℝ => f) 1 N K ∧
      ∀ z, p ≤ K z (fun b => Lab.accepted G ε (model i z) (model i b)) := by
  choose g hg using projection T hM s m
  let fit := fun w : Fin N → Bool => g (frequency w)
  refine ⟨_,repeated T i s m N fit,fun z => ?_⟩
  let q := parameter T i z
  let W := iid (coin q) N
  let good := fun w => Lab.accepted G ε (model i z) (model i (fit w))
  have hpoint (w : Fin N → Bool) :
      ε^2 * (1-good w) ≤ (constant T)^2 * (frequency w - q.val)^2 := by
    unfold good Lab.accepted
    split
    · rw [sub_self,mul_zero]
      positivity
    next h =>
      have hu := (not_le.mp h).trans_le (stability T i hm z (fit w) (frequency w)
        (hg (frequency w) z))
      rw [sub_zero,mul_one]
      have hh := pow_le_pow_left₀ he.le hu.le 2
      rwa [mul_pow,sq_abs] at hh
  have hb := W.mono hpoint
  rw [Law.left,Law.sub,Law.const,Law.left] at hb
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hu := hb.trans ((mul_le_mul_of_nonneg_left (frequency_error q hN)
    (sq_nonneg _)).trans (by
      rw [← mul_div_assoc,mul_one]
      exact (div_le_iff₀ hn).mpr hsize :
        (constant T)^2 * (1/N) ≤ (1-p)*ε^2))
  change p ≤ W.avg good
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos he)
  linarith only [hu]



end QuantumLearning.Stationary.Lines.Known
end

end Papers.quantum_learning_and_measurement
