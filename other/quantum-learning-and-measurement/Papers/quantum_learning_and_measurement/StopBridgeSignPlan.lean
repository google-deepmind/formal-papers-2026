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

public import Papers.quantum_learning_and_measurement.StopBridgeRealFixed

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


theorem Plan.sine (hn : 0 < n) (a : ℝ) :
    Plan flex Bool {n} (sine n a) := by
  obtain ⟨p,hp⟩ := Rotation.single_pulse hn a
  have he (i : Fin 1) : duration (endpoint n hn) i = n := by
    fin_cases i
    rfl
  have ha : Allowed flex {n} (endpoint n hn) :=
    ⟨fun i => by rw [he]; exact Multiset.mem_singleton_self _,fun _ => rfl⟩
  have hr := Plan.run (Q := fun _ b => atom b) p ha (fun i b => by
    rw [he,Multiset.erase_singleton]
    exact .finish b)
  convert hr using 1
  funext b θ
  simp [route,atom,mul_ite,hp]

theorem Plan.cosine : Plan flex Bool {1} (fun b θ => flip (Real.cos θ) b) := by
  convert Plan.sine (flex := flex) (by decide : 0 < 1) (-(π/2)) using 1
  funext b θ
  simp [Circle.sine,Real.sin_add_pi_div_two]

theorem idle (flex : Bool) (h : Positive B) (z : Ω) : Plan flex Ω B (atom z) := by
  induction B using Multiset.induction_on with
  | empty => exact .finish _
  | cons n B ih =>
    have hn := h n (Multiset.mem_cons_self _ _)
    have hw := ih fun i hi => h i (Multiset.mem_cons_of_mem hi)
    have ht := (Plan.sine (flex := flex) hn 0).bind (Q := fun _ => atom z) (C := B)
      (fun _ => hw)
    rw [Multiset.singleton_add] at ht
    convert ht using 1
    funext y θ
    rw [mix,← Finset.sum_mul,(Plan.sine (flex := flex) hn 0).mass,one_mul]

theorem Plan.waste (hp : Plan flex Ω B P) {C : Multiset ℕ} (h : Positive C) :
    Plan flex Ω (B+C) P := by
  classical
  convert hp.bind (Q := fun z => atom z) (C := C) (fun z => idle flex h z) using 1
  funext y θ
  simp [mix,atom,mul_ite]

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
