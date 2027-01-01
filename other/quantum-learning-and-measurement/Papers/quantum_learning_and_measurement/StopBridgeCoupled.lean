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

public import Papers.quantum_learning_and_measurement.StopBridgeConsume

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

variable {v : Fin s.R → ℕ}

/-- `coupled` is given by `mix (ideal s n a) (fun ω => atom (takeOr v z F ω))`. -/
def coupled (v : Fin s.R → ℕ) (z : Ω) (F : Trial s n → Ω) (a : ℝ) :=
  mix (ideal s n a) (fun ω => atom (takeOr v z F ω))

omit [Fintype Ω] in
theorem coupled_const (z c : Ω) (F : Trial s n → Ω) (a : ℝ)
    (h : ∀ ω, takeOr v z F ω = c) :
    coupled v z F a = atom c := by
  funext i θ
  have hh := (ideal_mass s n a θ).mass
  simp only [coupled,mix,h,← Finset.sum_mul,hh,one_mul]

theorem ideal_cons (i : Record s) (ω : Trial s n) (a θ : ℝ) :
    ideal s (n+1) a (prepend i ω) θ =
      distribution s a θ i * ideal s n a ω θ := by
  rw [ideal,ideal,iid,iid,Fin.prod_univ_succ]
  simp [prepend]

theorem trial_sum (s : Schedule) (n : ℕ) (f : Trial s (n + 1) → ℝ) :
    ∑ ω, f ω = ∑ i, ∑ b, ∑ ω : Trial s n, f (prepend (i,b) ω) := by
  calc
    _ = ∑ z : Record s × Trial s n, f (prepend z.1 z.2) :=
      (Fintype.sum_equiv (split n (Record s)).symm _ _ (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type,Fintype.sum_prod_type]

omit [Fintype Ω] in
theorem coupled_step (hv : ∀ i, 0 < v i) (z : Ω) (F : Trial s (n + 1) → Ω) (a : ℝ) :
    coupled v z F a = route (pulse s a)
      (fun i b => coupled (Deck.consume v i) z (fun w => F (prepend (i,b) w)) a) := by
  funext y θ
  rw [coupled,mix,trial_sum,route]
  simp only [ideal_cons,takeOr_cons hv,coupled,mix,Finset.mul_sum,mul_assoc]
  rfl

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
