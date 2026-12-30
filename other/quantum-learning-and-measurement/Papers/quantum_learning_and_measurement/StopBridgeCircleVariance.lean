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

public import Papers.quantum_learning_and_measurement.StopBridgeTuples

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


/-- `varianceOf` is given by `avg p (fun i => f i ^ 2) - avg p f ^ 2`. -/
def varianceOf (p f : Ω → ℝ) := avg p (fun i => f i ^ 2) - avg p f ^ 2

theorem variance_le (p f : Ω → ℝ) :
    varianceOf p f ≤ avg p (fun i => f i ^ 2) := sub_le_self _ (sq_nonneg _)

theorem avg_offset (hp : Distribution p) (f : Ω → ℝ) (a : ℝ) :
    avg p (fun i => a + f i) = a + avg p f := by rw [avg_add,hp.constant]

theorem avg_sq_offset (hp : Distribution p) (f : Ω → ℝ) (a : ℝ) :
    avg p (fun i => (a + f i)^2) = a^2 + 2*a*avg p f + avg p (fun i => f i ^ 2) := by
  simp only [add_sq,avg_add,hp.constant,avg_scale]

theorem mean_sq_error (hp : Distribution p) (f : Ω → ℝ) (a t : ℝ) :
    avg p (fun i => (f i / a - t)^2) =
      varianceOf p f / a^2 + (avg p f / a - t)^2 := by
  have he (i : Ω) : (f i / a - t)^2 = (-t + f i / a)^2 := by ring
  simp only [he,avg_sq_offset hp,div_pow,avg_div,varianceOf]
  ring

theorem tuple_avg {r : Fin n → Ω → ℝ} (hr : ∀ i, Distribution (r i)) (v : Fin n → Ω → ℝ) :
    avg (tuple r) (addUp v) = ∑ i, avg (r i) (v i) := by
  induction n with
  | zero => simp [tuple,addUp,avg]
  | succ n ih =>
    let p := fun i : Fin n => r i.succ
    let w := fun i : Fin n => v i.succ
    have hp : Distribution (tuple p) := .tuple fun _ => hr _
    have he := ih (r := p) (fun _ => hr _) w
    rw [avg_split r v (fun x => x),Fin.sum_univ_succ]
    change avg (r 0) (fun z => avg (tuple p) (fun ω => v 0 z + addUp w ω)) = _
    simp only [avg_offset hp,avg_add,(hr 0).constant,he]
    rfl

theorem tuple_variance {r : Fin n → Ω → ℝ} (hr : ∀ i, Distribution (r i))
    (v : Fin n → Ω → ℝ) :
    varianceOf (tuple r) (addUp v) = ∑ i, varianceOf (r i) (v i) := by
  induction n with
  | zero => simp [varianceOf,tuple,addUp,avg]
  | succ n ih =>
    let p := fun i : Fin n => r i.succ
    let w := fun i : Fin n => v i.succ
    have hp : Distribution (tuple p) := .tuple fun _ => hr _
    have he := ih (r := p) (fun _ => hr _) w
    rw [Fin.sum_univ_succ]
    change _ = varianceOf (r 0) (v 0) + ∑ i, varianceOf (p i) (w i)
    rw [← he,varianceOf,avg_split r v (fun x => x^2),avg_split r v (fun x => x)]
    have ht (z : Ω) : 2 * v 0 z * avg (tuple p) (addUp w) =
        (2*avg (tuple p) (addUp w)) * v 0 z := by ring
    change avg (r 0) (fun z => avg (tuple p) (fun ω => (v 0 z + addUp w ω)^2)) -
      avg (r 0) (fun z => avg (tuple p) (fun ω => v 0 z + addUp w ω)) ^ 2 = _
    simp only [avg_offset hp,avg_sq_offset hp,ht,avg_add,avg_scale,(hr 0).constant,varianceOf]
    ring

theorem tuple_variance_bound {r : Fin n → Ω → ℝ} (hr : ∀ i, Distribution (r i))
    (v : Fin n → Ω → ℝ) :
    varianceOf (tuple r) (addUp v) ≤ ∑ i, avg (r i) (fun z => v i z ^ 2) := by
  rw [tuple_variance hr]
  exact sum_le_sum fun i _ => variance_le _ _

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
