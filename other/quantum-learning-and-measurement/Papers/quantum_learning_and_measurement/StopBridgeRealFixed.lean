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

public import Papers.quantum_learning_and_measurement.StopBridgeRealInterval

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


/-- `flip` is given by `(1 + StopFilter.sign b * a) / 2`. -/
def flip (a : ℝ) (b : Bool) := (1 + StopFilter.sign b * a) / 2

theorem flip_mass (a : ℝ) : ∑ b, flip a b = 1 := by
  simp [flip,StopFilter.sign]
  ring

theorem flip_mean (a : ℝ) : ∑ b, StopFilter.sign b * flip a b = a := by
  simp [flip,StopFilter.sign]
  ring

theorem flip_second (a : ℝ) : ∑ b, StopFilter.sign b ^ 2 * flip a b = 1 := by
  simp [flip,StopFilter.sign]
  ring

theorem flip_nonneg (ha : |a| ≤ 1) (b : Bool) : 0 ≤ flip a b := by
  cases b <;> simp [flip,StopFilter.sign] <;> linarith [abs_le.mp ha]

/-- `sine` is given by `flip (Real.sin (n*(θ-a))) b`. -/
def sine (n : ℕ) (a : ℝ) (b : Bool) (θ : ℝ) := flip (Real.sin (n*(θ-a))) b

theorem rotate_sine (b : Bool) (θ : ℝ) :
    rp (Qubit.sign b) (Rotation.ray (Rotation.cx θ 1 0) (Rotation.cy θ 1 0)) =
      flip (Real.sin θ) b := by
  have hh := Real.sin_two_mul (θ/2)
  rw [mul_div_cancel₀ _ (by norm_num)] at hh
  rw [Rotation.sign_ray,flip,hh]
  simp only [Rotation.cx,Rotation.cy,mul_one,mul_zero,zero_add,sub_zero,Real.cos_sq_add_sin_sq]
  ring

theorem Rotation.only (G : Grid 1) (q : ℕ → ℝ) (θ : ℝ) :
    emitted G (by decide) q 0 0 θ =
      ray (cx (G.b 1*θ) 1 0) (cy (G.b 1*θ) 1 0) := by
  have he : (Repeat.block G (by decide)).live (controls G (by decide)) (tail 1 q) 0
      (inputs G (by decide) θ) = ray 1 0 := ray_seed.symm
  have ht := stretch he 0
  rw [G.origin,Nat.sub_zero] at ht
  exact ht

theorem Rotation.single_pulse (hn : 0 < n) (a : ℝ) :
    ∃ p : Pulse (endpoint n hn), ∀ b, p.signal 0 b = sine n a b := by
  have hq : IsLaw 1 (fun _ => 1) := ⟨fun _ _ => zero_le_one,by simp⟩
  obtain ⟨t,ht⟩ := StopFilter.exists_last hq
  obtain rfl : t = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht.lt)
  obtain ⟨p,hp⟩ := filters (endpoint n hn) ht a
  refine ⟨p,fun b => funext fun θ => ?_⟩
  rw [Pulse.signal,hp,Fin.val_zero,only,rotate_sine]
  rfl

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
