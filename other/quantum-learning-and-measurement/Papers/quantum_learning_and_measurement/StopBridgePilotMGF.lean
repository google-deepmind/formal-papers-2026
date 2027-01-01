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

public import Papers.quantum_learning_and_measurement.StopBridgeCircleVariance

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


theorem exp_quad (hx : x ≤ 1 / 2) : Real.exp x ≤ 1 + x + 2*x^2 := by
  rw [← inv_inv (Real.exp x),← Real.exp_neg,← one_div]
  have ha := Real.add_one_le_exp (-x)
  have hb : 0 < -x+1 := by linarith
  refine (one_div_le_one_div_of_le hb ha).trans ?_
  apply (div_le_iff₀ hb).mpr
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]

theorem Distribution.mgf (hp : Distribution p) (hf : ∀ i, |f i| ≤ 2) (hz : avg p f = 0)
    (ht : |t| ≤ 1 / 4) :
    avg p (fun i => Real.exp (t * f i)) ≤ Real.exp (8 * t^2) := by
  have he (i : Ω) : Real.exp (t * f i) ≤ (1 + t * f i) + 8*t^2 := by
    have h := mul_le_mul ht (hf i) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h
    refine (exp_quad ((le_abs_self _).trans (h.trans (by norm_num)))).trans ?_
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
    rw [sq_abs] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]
  refine (hp.mono he).trans ?_
  rw [avg_add,avg_add,hp.constant,hp.constant,avg_scale,hz,mul_zero,add_zero,add_comm]
  exact Real.add_one_le_exp _

theorem Distribution.mgf_iid (hp : Distribution p) (hf : ∀ i, |f i| ≤ 2) (hz : avg p f = 0)
    (ht : |t| ≤ 1 / 4) (n : ℕ) :
    avg (iid n p) (fun ω => Real.exp (t * ∑ i, f (ω i))) ≤
      Real.exp (n * (8*t^2)) := by
  simp only [Finset.mul_sum,Real.exp_sum,Real.exp_natCast_mul]
  rw [avg_iid_prod n p (fun i => Real.exp (t*f i))]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hp.nonneg _))
    (hp.mgf hf hz ht) n

/-- `event` is given by `avg p (fun i => @ite ℝ (A i) (Classical.propDecidable _) 1 0)`. -/
def event (p : Ω → ℝ) (A : Ω → Prop) :=
  avg p (fun i => @ite ℝ (A i) (Classical.propDecidable _) 1 0)

theorem Distribution.event_mono (hp : Distribution p) {A T : Ω → Prop} (h : ∀ i, A i → T i) :
    event p A ≤ event p T := by
  classical
  apply hp.mono
  intro i
  split_ifs <;> first | exact le_rfl | exact zero_le_one | grind

theorem Distribution.union (hp : Distribution p) (A T : Ω → Prop) :
    event p (fun i => A i ∨ T i) ≤ event p A + event p T := by
  classical
  unfold event
  rw [← avg_add]
  apply hp.mono
  intro i
  split_ifs <;> norm_num
  grind

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
