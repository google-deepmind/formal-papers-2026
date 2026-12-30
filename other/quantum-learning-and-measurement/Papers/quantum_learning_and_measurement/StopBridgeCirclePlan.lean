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

public import Papers.quantum_learning_and_measurement.StopBridgePulseSign

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Real
variable {G : Grid n} {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

variable {B : Multiset ℕ} {flex : Bool}
  {α : Type} [Fintype α] [DecidableEq α] {X : ℝ → Mat α}




open scoped Classical in
/-- `atom` is given by `if y = z then 1 else 0`. -/
def atom (z y : Ω) (_ : ℝ) : ℝ := if y = z then 1 else 0

open scoped Classical in
/-- `route` is given by `∑ i, ∑ b, p.signal i b θ * Q i b y θ`. -/
def route (p : Pulse G) (Q : Fin n → Bool → Ω → ℝ → ℝ) (y : Ω) (θ : ℝ) :=
  ∑ i, ∑ b, p.signal i b θ * Q i b y θ

open scoped Classical in
/-- Plan in the companion construction. -/
inductive Plan (flex : Bool) (Ω : Type) [Fintype Ω] :
    Multiset ℕ → (Ω → ℝ → ℝ) → Prop
  | finish (z : Ω) : Plan flex Ω 0 (atom z)
  | run {n : ℕ} {G : Grid n} {B : Multiset ℕ} {Q : Fin n → Bool → Ω → ℝ → ℝ}
      (p : Pulse G) (ha : Allowed flex B G)
      (next : ∀ i b, Plan flex Ω (B.erase (duration G i)) (Q i b)) :
      Plan flex Ω B (route p Q)

namespace Plan

open scoped Classical in
theorem archive (h : Plan flex Ω B P) (X : ℝ → Mat α) :
    Lab flex Ω B X (fun y θ => (X θ).trace.re * P y θ) := by
  induction h generalizing α with
  | finish z =>
    let H (y : Ω) : Mat α := if y = z then 1 else 0
    have hh : POVM H := by
      refine ⟨fun i => ?_,by simp [H]⟩
      unfold H
      split
      · exact .one
      · exact .zero
    convert Lab.finish X hh using 1
    funext i θ
    by_cases hi : i = z <;> simp [H,rp,hi,atom]
  | @run n G B Q p ha _ ih =>
    let R (i : Fin n) (b : Bool) (x : ℝ) := (meter α b).push (X x ⊗ₖ p.out i x)
    let M (i : Fin n) (b : Bool) (y : Ω) (x : ℝ) := (R i b x).trace.re * Q i b y x
    have hr (i : Fin n) : Lab flex Ω (B.erase (duration G i))
        (fun x => X x ⊗ₖ p.out i x) (marginal (M i)) :=
      .process (meter_complete α) (fun b => ih i b (R i b))
    convert Lab.step p ha hr using 1
    funext y θ
    simp only [route,Finset.mul_sum,marginal,M,R,fun i => meter_read (X θ) (p.positive i θ),
      Pulse.signal,mul_assoc]

open scoped Classical in
theorem performs (h : Plan flex Ω B P) : Performs flex B P := by
  refine ⟨Unit,inferInstance,inferInstance,1,.one,by simp,?_⟩
  simpa only [trace_one,Fintype.card_unit,Nat.cast_one,Complex.one_re,one_mul]
    using h.archive (fun _ => (1 : Mat Unit))

open scoped Classical in
theorem model (h : Plan flex Ω B P) (hc : Cap B L) : Model P (rate flex L * energy B) :=
  h.performs.model hc

open scoped Classical in
theorem mass (h : Plan flex Ω B P) (θ : ℝ) : ∑ i, P i θ = 1 :=
  (h.model (Cap.total _)).total θ

open scoped Classical in
theorem nonneg (h : Plan flex Ω B P) (i : Ω) (θ : ℝ) : 0 ≤ P i θ :=
  (h.model (Cap.total _)).nonneg i θ

end Plan
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
