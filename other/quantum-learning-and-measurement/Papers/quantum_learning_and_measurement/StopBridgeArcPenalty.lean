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

public import Papers.quantum_learning_and_measurement.StopBridgeArcNearest

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}


namespace Arc
variable {u v s α k : ℝ}

/-- `penalty` is given by `(b-a) * log ‖f 1‖ - ∫ t in Set.Ioc a b, log ‖f (circle t)‖`. -/
def penalty (a b : ℝ) (f : ℂ → ℂ) :=
  (b-a) * log ‖f 1‖ - ∫ t in Set.Ioc a b, log ‖f (circle t)‖

/-- `scale` is given by `2 + log (3*π/α)`. -/
def scale (α : ℝ) := 2 + log (3*π/α)

theorem scale_pos (ha : 0 < α) (hp : α ≤ π) : 0 < scale α := by
  have hh := log_nonneg ((one_le_div ha).mpr (by linarith [pi_pos] : α ≤ 3*π))
  exact add_pos_of_pos_of_nonneg (by norm_num) hh

theorem root (ha : 0 ≤ a) (hb : b ≤ 2 * π) (hab : a < b) (hp : b - a ≤ π) (hz : 1 - z ≠ 0) :
    penalty a b (fun w => w - z) ≤ (b-a) * scale (b-a) := by
  obtain ⟨u,hu,he⟩ := root_ae hab.le hp hz
  have hf : inside (fun w => w - z) := fun w _ => by fun_prop
  have hi := integrable hf ha hb
  have hh := integral_mono_ae ((integrable_const _).add (log_shift a b u))
    ((integrable_const _).add hi) he
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) (log_shift a b u),
    integral_add (integrable_const _) hi,setIntegral_const,setIntegral_const,
    volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab.le),smul_eq_mul,smul_eq_mul] at hh
  rw [penalty,scale,log_div (by positivity) (sub_pos.mpr hab).ne']
  linarith only [hh,integral_shift hab hu]

theorem penalty_mul (ha : 0 ≤ a) (hb : b ≤ 2 * π) (hf : inside f) (hg : inside g)
    (hn : f 1 * g 1 ≠ 0) : penalty a b (fun z => f z * g z) =
      penalty a b f + penalty a b g := by
  have hf' := left_ne_zero_of_mul hn
  have hg' := right_ne_zero_of_mul hn
  have he : (fun t => log ‖f (circle t) * g (circle t)‖) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun t => log ‖f (circle t)‖ + log ‖g (circle t)‖ := by
    filter_upwards [nonzero hf ha hb hf',nonzero hg ha hb hg'] with t hft hgt
    rw [norm_mul,log_mul (norm_ne_zero_iff.mpr hft) (norm_ne_zero_iff.mpr hgt)]
  rw [penalty,norm_mul,log_mul (norm_ne_zero_iff.mpr hf') (norm_ne_zero_iff.mpr hg'),
    integral_congr_ae he,integral_add (integrable hf ha hb) (integrable hg ha hb),
    penalty,penalty]
  ring

theorem constant (hab : a ≤ b) (z : ℂ) : penalty a b (fun _ => z) = 0 := by
  rw [penalty,setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),
    smul_eq_mul,sub_self]

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
