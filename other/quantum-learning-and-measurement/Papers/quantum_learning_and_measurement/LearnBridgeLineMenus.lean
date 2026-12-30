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

public import Papers.quantum_learning_and_measurement.LearnBridgeCommonBatch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The ideal and noisy experiment menus on single-line models
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

/-- Physical in the ideal and noisy experiment menus on single-line models. -/
inductive Physical (G : ℝ) : Option BinaryDevice → Menu Line where
  | ideal {H F Y : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype Y]
      (D : Setting H G) (A : Readout H F Y) : Physical G none Y (records D A)
  | read {H F : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (D : Setting H G) (A : Readout H F Bool) (B : BinaryDevice) :
      Physical G (some B) Bool (bits D A B)

/-- `access` in the ideal and noisy experiment menus on single-line models. -/
def access : Option BinaryDevice → ℝ
  | none => 1
  | some B => B.κ

theorem access_pos (d : Option BinaryDevice) : 0 < access d := by
  cases d
  · exact zero_lt_one
  exact BinaryDevice.contrast _

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

theorem weak_price (d : Option BinaryDevice) (G : ℝ)
    (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    Priced (Physical G d) (fun _ => quiet) (fun i => (u i,a))
      (fun _ => 1) (access d * (movement G*a)) := by
  intro X hX P hp
  simp only [one_mul]
  cases hp with
  | ideal D A =>
    rw [access,one_mul]
    exact (sum_le_sum fun i _ => weak_line D A (u i) a).trans (movement_le D hu ha)
  | read D A B =>
    refine (sum_le_sum fun i _ => B.contracts _ _).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ =>
      weak_line D A (u i) a).trans (movement_le D hu ha)) B.contrast.le

theorem fixed_price (d : Option BinaryDevice) (G : ℝ)
    (hu : Located u) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ b i)
    (hm : ∀ i, b i ≤ M) (hd : ∀ i, b i - a i ≤ δ) :
    Priced (Physical G d) (fun i => (u i,a i)) (fun i => (u i,b i)) a
      (access d * (δ^2/4 * growth (√M) G)) := by
  intro X hX P hp
  cases hp with
  | ideal D A =>
    rw [access,one_mul]
    exact simultaneous D A hu a b δ ha hb hm hd
  | read D A B =>
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (B.contracts _ _) (ha i)).trans ?_
    simp_rw [mul_left_comm (a _) B.κ,← mul_sum]
    exact mul_le_mul_of_nonneg_left (simultaneous D A hu a b δ ha hb hm hd) B.contrast.le

theorem noisy_price (G : ℝ) (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : 0 < B.b) :
    Priced (Physical G (some B)) (fun _ => quiet) (fun i => (u i,a))
      (fun _ => 1) (2*penalty G * B.κ * a^2 / B.ρ) := by
  intro X hX P hp
  cases hp with
  | read D A =>
    simp only [one_mul]
    exact noise_distance D A B hu ha hb

theorem known_price (d : Option BinaryDevice) (G : ℝ)
    (hn : 0 < n) (ha : 0 < a) (hb : a ≤ b) (hm : b ≤ M) :
    Priced (Physical G d) (fun _ : Unit => (n,a)) (fun _ => (n,b))
      (fun _ => 1) (access d * ((b-a)^2/4 * growth (√M) G) / a) := by
  have hu : Located (fun _ : Unit => n) := ⟨Function.injective_of_subsingleton _,fun _ => hn⟩
  intro X hX P hp
  have hh := fixed_price d G hu (fun _ => a) (fun _ => b)
    (fun _ => ha.le) (fun _ => hb) (fun _ => hm) (fun _ => le_rfl) X P hp
  rw [Fintype.sum_unique,one_mul,le_div_iff₀ ha,mul_comm]
  rwa [Fintype.sum_unique] at hh


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
