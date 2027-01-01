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

public import Papers.quantum_learning_and_measurement.StopBridgeCirclePlan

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


variable {C : Multiset ℕ} {Q : Ω → ι → ℝ → ℝ}

/-- `mix` is given by `∑ z, P z x * Q z i x`. -/
def mix (P : Ω → ℝ → ℝ) (Q : Ω → ι → ℝ → ℝ) (i : ι) (x : ℝ) :=
  ∑ z, P z x * Q z i x

/-- `joint` is given by `P z.1 x * Q z.1 z.2 x`. -/
def joint (P : Ω → ℝ → ℝ) (Q : Ω → ι → ℝ → ℝ) (z : Ω × ι) (x : ℝ) :=
  P z.1 x * Q z.1 z.2 x

/-- `product` is given by `joint P (fun _ => R)`. -/
def product (P : Ω → ℝ → ℝ) (R : ι → ℝ → ℝ) := joint P (fun _ => R)

omit [Fintype ι] in
lemma mix_route (p : Pulse G) (T : Fin n → Bool → Ω → ℝ → ℝ) (Q : Ω → ι → ℝ → ℝ) :
    mix (route p T) Q = route p (fun i b => mix (T i b) Q) := by
  funext z x
  simp only [mix,route,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

namespace Plan

theorem bind (h : Plan flex Ω B P) (hq : ∀ z, Plan flex ι C (Q z)) :
    Plan flex ι (B+C) (mix P Q) := by
  induction h with
  | finish z =>
    rw [zero_add]
    convert hq z using 1
    funext i x
    classical
    simp [mix,atom,ite_mul]
  | @run n G B T p ha _ ih =>
    rw [mix_route]
    refine .run p ⟨fun i => Multiset.mem_add.mpr (.inl (ha.available i)),ha.declared⟩ ?_
    intro i b
    rw [Multiset.erase_add_left_pos _ (ha.available i)]
    exact ih i b

theorem post (h : Plan flex Ω B P) (u : Ω → ι) :
    Plan flex ι B (mix P (fun z => atom (u z))) := by
  simpa only [add_zero] using h.bind (Q := fun z => atom (u z)) (C := 0) fun _ => .finish _

theorem equiv (h : Plan flex Ω B P) (u : ι ≃ Ω) :
    Plan flex ι B (fun z => P (u z)) := by
  classical
  convert h.post u.symm using 1
  funext i x
  simp [mix,atom,mul_ite,u.eq_symm_apply]

theorem adaptive (h : Plan flex Ω B P) (hq : ∀ z, Plan flex ι C (Q z)) :
    Plan flex (Ω × ι) (B+C) (joint P Q) := by
  classical
  have hh := h.bind (C := C) (Q := fun z => mix (Q z) (fun i => atom (z,i)))
    fun z => (hq z).post (fun i => (z,i))
  convert hh using 1
  funext z x
  rcases z with ⟨z,i⟩
  simp [joint,mix,atom,mul_ite,ite_and]

theorem independent (h : Plan flex Ω B P) {R : ι → ℝ → ℝ} (hr : Plan flex ι C R) :
    Plan flex (Ω × ι) (B+C) (product P R) :=
  h.adaptive fun _ => hr

end Plan
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
