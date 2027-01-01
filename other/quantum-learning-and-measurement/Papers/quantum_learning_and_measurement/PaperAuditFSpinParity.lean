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

public import Papers.quantum_learning_and_measurement.LearnBridgeSessionCalibration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fixed one-spin experiments with parity as the only reported bit

In S37 the laboratory settings include random signs and a final biased
coin. Neither source of private randomness is necessary for the comparison.
Fix a pulse schedule. Toggle a classical sign for each negative Y outcome.
Return that sign or its complement at the end of the exposure.
-/

noncomputable section
namespace QuantumLearning.Control.Spin.Actual.Parity

open MeasureTheory
open Probe (coin coin_bounds)
universe u
variable {a T l r : ℝ} {Z : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Strip the phases used for classical postprocessing from the program. -/
def strip : {l r : ℝ} → Plan l r → Plan l r
  | _, _, .finish h => .finish h
  | _, _, .step h c y _ _ p => .step h c y 1 norm_one (strip p)

/-- The instantaneous spins and classical parity are sufficient. -/
def tally (M : Bath E a) : {l r : ℝ} → Plan l r → Bool → E → ℝ
  | _, _, .finish _, k, v => if k then ‖v‖^2 else 0
  | l, _, .step (b := b) _ c y _ _ p, k, v =>
      let w := c.run M l b (prepare y v)
      tally M p k (outcome y true w) +
        tally M p (if y then !k else k) (outcome y false w)

/-- `factor` in fixed one-spin experiments with parity as the only reported bit. -/
def factor : {l r : ℝ} → Plan l r → ℂ
  | _, _, .finish _ => 1
  | _, _, .step _ _ _ z _ p => z * factor p

theorem unit_factor (p : Plan l r) : ‖factor p‖ = 1 := by
  induction p with
  | finish => exact norm_one
  | step _ _ _ _ hz _ ih => rw [factor,norm_mul,hz,ih,mul_one]

/-- A nontrivial final coin is only a mixture of the two parity labels. -/
theorem mixture (M : Bath E a) (p : Plan l r) (imag : Bool) (z : ℂ) (v : E) :
    p.mass M imag z v =
      coin imag (z * factor p) * tally M p true v +
      (1-coin imag (z * factor p)) * tally M p false v := by
  induction p generalizing z v with
  | finish => simp [Plan.mass,factor,tally]
  | step _ _ y _ _ _ ih =>
    cases y <;>
      simp only [Plan.mass,tally,factor,ih,update,Bool.not_true,Bool.not_false,
        Bool.and_false,Bool.and_true,ite_true,Bool.false_eq_true,ite_false,neg_mul,
        mul_assoc,coin,map_neg] <;> ring

theorem tally_eq (M : Bath E a) (p : Plan l r) (k : Bool) (v : E) :
    (strip p).mass M false (if k then 1 else -1) v = tally M p k v := by
  induction p generalizing k v with
  | finish =>
    cases k <;> simp [strip,Plan.mass,tally,coin,Probe.report]
  | step _ _ y _ _ _ ih =>
    have hz := ih false
    have ho := ih true
    simp only [Bool.false_eq_true,ite_false,ite_true] at hz ho
    cases k <;> cases y <;> simp only [strip,Plan.mass,tally,update,mul_one]
    all_goals
      simp only [Bool.not_true,Bool.not_false,Bool.and_false,Bool.and_true,
        Bool.false_eq_true,ite_true,ite_false,neg_neg]
      simp only [hz,ho]

/-- Abbreviation for `Plan 0 T × Bool`. -/
abbrev Test (T : ℝ) := Plan 0 T × Bool

/-- `read` is given by `tally D.bath P.1 P.2 D.bath.e`. -/
def read (P : Test T) (D : Device.{u} a) := tally D.bath P.1 P.2 D.bath.e

/-- The program has accessible dimension two including the exposed spin.
The only additional record needed to determine the bit is the parity. -/
theorem physical (M : Z → Device.{u} a) (P : Test T) :
    Single.Possible T M (fun x => read P (M x)) := by
  have hc : ‖(if P.2 then 1 else -1 : ℂ)‖ = 1 := by split <;> simp
  obtain ⟨μ,h,he⟩ := Single.realize false M (strip P.1) (fun x => (M x).bath.e) hc
  exact ⟨_,_,μ,h,fun x => (he x).trans (tally_eq _ _ _ _)⟩


theorem bounds (P : Test T) (D : Device.{u} a) : read P D ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨μ,h,he⟩ := (physical (fun _ : Unit => D) P).actual
  have := h.enlarge.probability ()
  rw [← he ()]
  exact ⟨measureReal_nonneg,(measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

/-- Uniform control of fixed parity settings controls each randomized
setting in the supplementary proof with no increase in tolerance. -/
theorem dominates (U V : Device.{u} a) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ P : Test T, |read P U - read P V| ≤ δ) :
    Device.bitDist T U V ≤ δ := by
  apply oneBit_le hδ
  intro B
  rw [B.plans_mass,B.plans_mass]
  apply B.setting.plans.avg_bound
  intro L
  have hb := coin_bounds B.quadrature (z := 1 * factor L) (by rw [one_mul,unit_factor])
  have hh := abs_le.mp (h (L,true))
  have hk := abs_le.mp (h (L,false))
  simp only [read] at hh hk
  have hl := sub_nonneg.mpr hb.2
  rw [mixture,mixture,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hh.1 hb.1,
    mul_le_mul_of_nonneg_left hh.2 hb.1,mul_le_mul_of_nonneg_left hk.1 hl,
    mul_le_mul_of_nonneg_left hk.2 hl]



end QuantumLearning.Control.Spin.Actual.Parity
end

end Papers.quantum_learning_and_measurement
