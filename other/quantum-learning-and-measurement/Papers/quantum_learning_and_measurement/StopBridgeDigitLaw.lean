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

public import Papers.quantum_learning_and_measurement.StopBridgeCoupledPlan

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

theorem signs_total (s : Schedule) (ω : Word n s.R) (a θ : ℝ) :
    (∑ b : Fin n → Bool, ideal s n a (fun k => (ω k,b k)) θ) =
      weight (endings s a θ) ω :=
  (Fintype.prod_sum (fun i : Fin n => fun b : Bool => distribution s a θ (ω i,b))).symm

theorem digits_avg (s : Schedule) (n : ℕ) (a θ : ℝ) (g : Word n s.R → ℝ) :
    avg (fun ω => ideal s n a ω θ) (fun ω => g (digits ω)) =
      avg (weight (endings s a θ)) g := by
  let e : Trial s n ≃ Word n s.R × (Fin n → Bool) :=
    Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin s.R) (fun _ => Bool)
  calc
    _ = ∑ z : Word n s.R × (Fin n → Bool), g z.1 *
      ideal s n a (fun k => (z.1 k,z.2 k)) θ :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum,signs_total]
      rfl

theorem digits_event (s : Schedule) (n : ℕ) (a θ : ℝ) (A : Word n s.R → Prop) :
    event (fun ω => ideal s n a ω θ) (fun ω => A (digits ω)) =
      chance (endings s a θ) A := by
  classical
  rw [event,digits_avg s n a θ (fun z => if A z then 1 else 0)]
  simp only [avg,ite_mul,one_mul,zero_mul,chance]

theorem over_probability (h : Stage m s) (hx : |wrap (θ - a)| ≤ radius m) :
    event (fun ω => ideal s (attempts m) a ω θ)
      (fun ω => Over m s (digits ω)) ≤ tailBound m := by
  rw [digits_event]
  exact ending_chance h hx

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
