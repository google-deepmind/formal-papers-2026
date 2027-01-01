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

public import Papers.quantum_learning_and_measurement.StopBridgeParseval

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

namespace Short

/-- `Length` is given by `∃ c : ℕ → ℂ, f = series n c`. -/
def Length (n : ℕ) (f : ℂ → ℂ) := ∃ c : ℕ → ℂ, f = series n c

/-- `geo` is given by `∑ j ∈ range n, z^j`. -/
def geo (n : ℕ) (z : ℂ) := ∑ j ∈ range n, z^j

theorem Length.continuous (hf : Length n f) : Continuous f := by
  obtain ⟨c,rfl⟩ := hf
  unfold series
  fun_prop

theorem Length.energy (hf : Length n f) : CircleIntegrable (fun z => ‖f z‖^2) 0 1 :=
  ContinuousOn.circleIntegrable' (hf.continuous.norm.pow 2).continuousOn

theorem Length.reflect (hf : Length n f) : CircleIntegrable (fun z => ‖f (conj z)‖^2) 0 1 :=
  ContinuousOn.circleIntegrable' ((hf.continuous.comp Complex.continuous_conj).norm.pow
      2).continuousOn

theorem Length.bound (hf : Length n f) (hz : ‖z‖ = 1) :
    ‖f z‖^2 ≤ n * circleAverage (fun w => ‖f w‖^2) 0 1 := by
  obtain ⟨c,rfl⟩ := hf
  exact evaluate_bound n c hz

theorem Length.invariant (hf : Length n f) :
    circleAverage (fun z => ‖f (conj z)‖^2) 0 1 = circleAverage (fun z => ‖f z‖^2) 0 1 := by
  obtain ⟨c,rfl⟩ := hf
  have he (z : ℂ) : ‖series n c (conj z)‖ = ‖series n (fun j => conj (c j)) z‖ := by
    rw [← Complex.norm_conj (series n c (conj z))]
    simp only [series,map_sum,map_mul,map_pow,starRingEnd_self_apply]
  simp only [he,parseval,Complex.norm_conj]

theorem geo_parseval (n : ℕ) :
    circleAverage (fun z => ‖geo n z‖^2) 0 1 = n := by
  simpa only [series,one_mul,geo,norm_one,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
    using parseval n (fun _ => 1)

theorem geo_length (hm : m ≤ n) : Length n (geo m) := by
  refine ⟨fun j => if j < m then 1 else 0,?_⟩
  funext z
  simp only [series,geo,ite_mul,one_mul,zero_mul,← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem sum_length {U : X → ℂ → ℂ} (hu : ∀ x, Length n (U x)) :
    Length n (fun z => ∑ x, U x z) := by
  choose c he using hu
  refine ⟨fun j => ∑ x, c x j,?_⟩
  funext z
  simp only [he,series,Finset.sum_mul]
  rw [sum_comm]

theorem Length.scale (hf : Length n f) (a : ℂ) : Length n (fun z => a * f z) := by
  obtain ⟨c,rfl⟩ := hf
  exact ⟨fun j => a * c j,by funext z;simp only [series,Finset.mul_sum,mul_assoc]⟩

end Short
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
