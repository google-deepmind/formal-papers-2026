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

public import Papers.quantum_learning_and_measurement.StopBridgeDigitLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

namespace Carry
variable {i j : ℕ}

variable {d : ℝ → ℝ}

theorem post_risk (P : Ω → ℝ → ℝ) (F : Ω → ι) (y : ι → ℝ) (d : ℝ → ℝ) (θ : ℝ) :
    risk d (mix P (fun i => atom (F i))) y θ =
      avg (fun i => P i θ) (fun i => d (y (F i) - θ)) := by
  classical
  rw [risk]
  simp only [mix,Finset.mul_sum]
  rw [sum_comm]
  simp [atom,avg,mul_ite]

theorem fallback (hd : Loss d) (hp : Distribution p) (A : Ω → Prop)
    (u v : Ω → ℝ) (h : ∀ i, ¬ A i → u i = v i) :
    avg p (fun i => d (u i)) ≤ avg p (fun i => d (v i)) + π^2 * event p A := by
  have hh := hp.exception (A := A) (f := fun i => d (u i) - d (v i)) (b := π^2)
    le_rfl (fun i hi => sub_nonpos.mpr (by rw [h i hi]))
    (fun i => (sub_le_self _ (hd.nonneg _)).trans (hd.bounded _))
  rw [avg_sub,zero_add] at hh
  exact (sub_le_iff_le_add'.mp hh)

theorem conditional (hd : Loss d) (h : Stage m s) (hx : |wrap (θ - a)| ≤ radius m) :
    risk d (stopped m s a) (report m s a) θ ≤ budget m s + π^2 * tailBound m := by
  change risk d (mix (ideal s (attempts m) a)
    (fun ω => atom (completed m s ω))) (report m s a) θ ≤ _
  rw [post_risk]
  refine (fallback hd (ideal_mass s (attempts m) a θ) (fun ω => Over m s (digits ω))
    (fun ω => report m s a (completed m s ω) - θ) (fun ω => estimate s (attempts m) a ω - θ)
    (fun ω hω => by rw [completed_good hω,report])).trans ?_
  exact add_le_add (ideal_risk hd h hx)
    (mul_le_mul_of_nonneg_left (over_probability h hx) (sq_nonneg _))

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
