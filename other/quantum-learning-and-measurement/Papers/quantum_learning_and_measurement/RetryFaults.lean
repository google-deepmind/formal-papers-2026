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

public import Papers.quantum_learning_and_measurement.RetryReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # A one-device law without a flag for a failed query

The four weights describe every combination of correctness and third-call
use. On a fault in the first two calls the joint distribution is arbitrary.
After a clean pair, a fault in the third call can lose the whole retry branch.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

/-- Trial in the companion construction. -/
structure Trial where
  /-- `Trial.right` has type `ℝ`. -/
  right : ℝ
  /-- `Trial.wrong` has type `ℝ`. -/
  wrong : ℝ
  /-- `Trial.lateRight` has type `ℝ`. -/
  lateRight : ℝ
  /-- `Trial.lateWrong` has type `ℝ`. -/
  lateWrong : ℝ
  /-- `Trial.nr` has type `0 ≤ right`. -/
  nr : 0 ≤ right
  /-- `Trial.nw` has type `0 ≤ wrong`. -/
  nw : 0 ≤ wrong
  /-- `Trial.nlr` has type `0 ≤ lateRight`. -/
  nlr : 0 ≤ lateRight
  /-- `Trial.nlw` has type `0 ≤ lateWrong`. -/
  nlw : 0 ≤ lateWrong
  /-- `Trial.total` has type `right + wrong + lateRight + lateWrong = 1`. -/
  total : right + wrong + lateRight + lateWrong = 1

/-- `Trial.errors` is given by `P.wrong + P.lateWrong`. -/
def Trial.errors (P : Trial) : ℝ := P.wrong + P.lateWrong
/-- `Trial.retries` is given by `P.lateRight + P.lateWrong`. -/
def Trial.retries (P : Trial) : ℝ := P.lateRight + P.lateWrong

lemma Trial.error_unit (P : Trial) : P.errors ∈ Set.Icc (0:ℝ) 1 := by
  unfold errors
  exact ⟨add_nonneg P.nw P.nlw, by linarith [P.nr,P.nlr,P.total]⟩

lemma Trial.retry_unit (P : Trial) : P.retries ∈ Set.Icc (0:ℝ) 1 := by
  unfold retries
  exact ⟨add_nonneg P.nlr P.nlw, by linarith [P.nr,P.nw,P.total]⟩

/-- `mix` has type `Trial` in the companion construction. -/
def mix (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (A B : Trial) : Trial where
  right := s*A.right + (1-s)*B.right
  wrong := s*A.wrong + (1-s)*B.wrong
  lateRight := s*A.lateRight + (1-s)*B.lateRight
  lateWrong := s*A.lateWrong + (1-s)*B.lateWrong
  nr := add_nonneg (mul_nonneg hs.1 A.nr) (mul_nonneg (sub_nonneg.mpr hs.2) B.nr)
  nw := add_nonneg (mul_nonneg hs.1 A.nw) (mul_nonneg (sub_nonneg.mpr hs.2) B.nw)
  nlr := add_nonneg (mul_nonneg hs.1 A.nlr) (mul_nonneg (sub_nonneg.mpr hs.2) B.nlr)
  nlw := add_nonneg (mul_nonneg hs.1 A.nlw) (mul_nonneg (sub_nonneg.mpr hs.2) B.nlw)
  total := by linear_combination s * A.total + (1-s) * B.total

lemma mix_bound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (A B : Trial) :
    (mix s hs A B).errors ≤ A.errors + (1-s) ∧
    (mix s hs A B).retries ≤ A.retries + (1-s) := by
  constructor
  · have hf := mul_nonneg (sub_nonneg.mpr hs.2) A.error_unit.1
    have hg := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr B.error_unit.2)
    simp only [Trial.errors,mix] at *
    linarith
  · have hf := mul_nonneg (sub_nonneg.mpr hs.2) A.retry_unit.1
    have hg := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr B.retry_unit.2)
    simp only [Trial.retries,mix] at *
    linarith

/-- `correct` is given by `(1-rate k)*k^2/denom k`. -/
def correct (k : ℝ) : ℝ := (1-rate k)*k^2/denom k

lemma first_total (k : ℝ) : correct k + cleanError k = 1 - rate k := by
  have hd := denom_pos k
  unfold correct cleanError
  field_simp
  unfold denom
  ring

theorem clean_born {k : ℝ} (hk : w k < x) (g : Label) :
    Complex.normSq ((guess k * post) g g) = correct k ∧
    miss k g = cleanError k ∧
    Complex.normSq ((frameᴴ * call (again k * post)) g g) = rate k ∧
    correct k + cleanError k + rate k = 1 := by
  rw [first_law hk,error_prob hk,third_law hk,first_total]
  simp [correct]

/-- Conditional on the first two calls being clean, d is the conditional chance of
an erroneous answer after requesting the last call. -/
def afterPair (k : ℝ) (hk : w k < x) (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) noise) :
    Trial where
  right := correct k
  wrong := cleanError k
  lateRight := rate k * (1-d)
  lateWrong := rate k * d
  nr := div_nonneg (mul_nonneg (sub_nonneg.mpr (rate_unit hk).2.le) (sq_nonneg k))
      (denom_pos k).le
  nw := div_nonneg (mul_nonneg (sub_nonneg.mpr (rate_unit hk).2.le) (by norm_num))
      (denom_pos k).le
  nlr := mul_nonneg (rate_unit hk).1.le (sub_nonneg.mpr (hd.2.trans (by norm_num [noise])))
  nlw := mul_nonneg (rate_unit hk).1.le hd.1
  total := by rw [first_total]; ring

/-- Faults in the companion construction. -/
structure Faults where
  /-- `Faults.first` has type `ℝ`. -/
  first : ℝ
  /-- `Faults.second` has type `ℝ`. -/
  second : ℝ
  /-- `Faults.third` has type `ℝ`. -/
  third : ℝ
  /-- `Faults.hfirst` has type `first ∈ Set.Icc (0:ℝ) noise`. -/
  hfirst : first ∈ Set.Icc (0:ℝ) noise
  /-- `Faults.hsecond` has type `second ∈ Set.Icc (0:ℝ) noise`. -/
  hsecond : second ∈ Set.Icc (0:ℝ) noise
  /-- `Faults.hthird` has type `third ∈ Set.Icc (0:ℝ) noise`. -/
  hthird : third ∈ Set.Icc (0:ℝ) noise
  /-- `Faults.lost` has type `ℝ`. -/
  lost : ℝ
  /-- `Faults.hlost` has type `lost ∈ Set.Icc (0:ℝ) 1`. -/
  hlost : lost ∈ Set.Icc (0:ℝ) 1
  /-- `Faults.badPair` has type `Trial`. -/
  badPair : Trial

/-- `successPair` is given by `(1-F.first)*(1-F.second)`. -/
def successPair (F : Faults) : ℝ := (1-F.first)*(1-F.second)

lemma pair_prob (F : Faults) : successPair F ∈ Set.Icc (0:ℝ) 1 := by
  have h : noise ≤ 1 := by norm_num [noise]
  exact ⟨mul_nonneg (sub_nonneg.mpr (F.hfirst.2.trans h)) (sub_nonneg.mpr (F.hsecond.2.trans h)),
    (mul_le_of_le_one_left (sub_nonneg.mpr (F.hsecond.2.trans h))
      (sub_le_self _ F.hfirst.1)).trans (sub_le_self _ F.hsecond.1)⟩

lemma bad_pair_bound (F : Faults) : 1 - successPair F ≤ 2*noise := by
  unfold successPair
  linarith [F.hfirst.2,F.hsecond.2,mul_nonneg F.hfirst.1 F.hsecond.1]

lemma late_loss (F : Faults) : F.third*F.lost ∈ Set.Icc (0:ℝ) noise :=
  ⟨mul_nonneg F.hthird.1 F.hlost.1,
    (mul_le_of_le_one_right F.hthird.1 F.hlost.2).trans F.hthird.2⟩

/-- `device` is given by `mix (successPair F) (pair_prob F) (afterPair k hk (F.third*F.lost)
(late_loss F)) F.badPair`. -/
def device (k : ℝ) (hk : w k < x) (F : Faults) : Trial :=
  mix (successPair F) (pair_prob F)
    (afterPair k hk (F.third*F.lost) (late_loss F)) F.badPair

theorem device_bounds {k : ℝ} (hk : w k < x) (F : Faults) :
    (device k hk F).errors ≤ errorCap k ∧ (device k hk F).retries ≤ retryCap k := by
  let A := afterPair k hk (F.third*F.lost) (late_loss F)
  obtain ⟨he,hr⟩ := mix_bound (successPair F) (pair_prob F) A F.badPair
  refine ⟨he.trans ?_,hr.trans ?_⟩
  · change cleanError k + rate k * (F.third*F.lost) + _ ≤ _
    unfold errorCap
    linarith [bad_pair_bound F,mul_le_mul_of_nonneg_left (late_loss F).2 (rate_unit hk).1.le]
  · change rate k * (1-F.third*F.lost) + rate k * (F.third*F.lost) + _ ≤ _
    unfold retryCap
    linarith [bad_pair_bound F]

theorem per_device (F : Faults) :
    (device 186 admissible186 F).errors < 97/1000000 ∧
    (device 186 admissible186 F).retries < 57/10000 :=
  ⟨(device_bounds admissible186 F).1.trans_lt robust186.1,
    (device_bounds admissible186 F).2.trans_lt robust186.2⟩

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
