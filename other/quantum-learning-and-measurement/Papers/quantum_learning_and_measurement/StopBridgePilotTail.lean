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

public import Papers.quantum_learning_and_measurement.StopBridgePilotMGF

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f h : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}


theorem Distribution.high (hp : Distribution p) (hf : ∀ i, |f i| ≤ 2)
    (hz : avg p f = 0) (he : 0 ≤ ε) (hu : ε ≤ 4)
    (A : (Fin n → Ω) → Prop) (ha : ∀ ω, A ω → n * ε ≤ ∑ i, f (ω i)) :
    event (iid n p) A ≤ Real.exp (-(n*ε^2/32)) := by
  classical
  let t := ε/16
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : |t| ≤ 1/4 := by rw [abs_of_nonneg ht]; unfold t; linarith
  rw [show -((n:ℝ)*ε^2/32) = n*(8*t^2) - t*(n*ε) by unfold t; ring,
    Real.exp_sub,le_div_iff₀' (Real.exp_pos _),event,← avg_scale]
  refine le_trans ?_ (hp.mgf_iid hf hz ht' n)
  apply (hp.draws _).mono
  intro ω
  by_cases h : A ω
  · rw [ite_eq_left h,mul_one]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ha ω h) ht)
  rw [ite_eq_right h,mul_zero]
  exact (Real.exp_pos _).le

theorem Distribution.deviation (hp : Distribution p) (hf : ∀ i, |f i| ≤ 2)
    (hz : avg p f = 0) (he : 0 ≤ ε) (hu : ε ≤ 4)
    (A : (Fin n → Ω) → Prop) (ha : ∀ ω, A ω → n * ε ≤ |∑ i, f (ω i)|) :
    event (iid n p) A ≤ 2 * Real.exp (-(n*ε^2/32)) := by
  let H (ω : Fin n → Ω) := (n:ℝ)*ε ≤ ∑ i, f (ω i)
  let K (ω : Fin n → Ω) := (n:ℝ)*ε ≤ -∑ i, f (ω i)
  have hh : ∀ ω, A ω → H ω ∨ K ω := fun ω h => le_abs.mp (ha ω h)
  refine ((hp.draws _).event_mono hh).trans (((hp.draws _).union H K).trans ?_)
  rw [two_mul]
  refine add_le_add (hp.high hf hz he hu H (fun _ h => h)) ?_
  have hc : avg p (fun i => -f i) = 0 := by
    simpa only [neg_one_mul,hz,mul_zero] using avg_scale p f (-1)
  exact hp.high (f := fun i => -f i) (fun i => by rw [abs_neg]; exact hf i) hc
    he hu K (fun ω h => by rw [sum_neg_distrib]; exact h)

/-- `sample` is given by `(∑ i, StopFilter.sign (ω i)) / n`. -/
def sample (ω : Fin n → Bool) := (∑ i, StopFilter.sign (ω i)) / n

theorem sign_deviation (ha : |a| ≤ 1) (he : 0 ≤ ε) (hu : ε ≤ 4) (hn : 0 < n) :
    event (iid n (flip a)) (fun ω => ε < |sample ω - a|) ≤
      2 * Real.exp (-(n*ε^2/32)) := by
  have hp := Distribution.flip ha
  let f (b : Bool) := StopFilter.sign b - a
  have hf (b : Bool) : |f b| ≤ 2 := by
    have h : |StopFilter.sign b| = 1 := by cases b <;> simp [StopFilter.sign]
    exact (abs_sub _ _).trans (by linarith)
  have hz : avg (flip a) f = 0 := by
    rw [show f = fun b => StopFilter.sign b - a from rfl,avg_sub,hp.constant]
    exact sub_eq_zero.mpr (flip_mean a)
  refine hp.deviation hf hz he hu _ fun ω h => ?_
  have hn' : 0 < (n:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left (le_of_lt h) hn'.le
  rw [← abs_of_pos hn',← abs_mul,sample,mul_sub,mul_div_cancel₀ _ hn'.ne'] at hh
  simpa only [f,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    abs_of_pos hn'] using hh

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
