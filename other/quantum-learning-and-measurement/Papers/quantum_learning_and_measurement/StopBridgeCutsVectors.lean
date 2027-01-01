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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsUnitary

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


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}

open Phase.Certification.Finite (basis basis_pair pair_linear)

omit [DecidableEq D] in
theorem pair_left (a b : Col D) (z : ℂ) : pair (z • a) b = conj z * pair a b := by
  rw [← pair_adj,pair_scale,map_mul,pair_adj]

omit [DecidableEq D] in
theorem weight_scale (a : Col D) (z : ℂ) : weight (z • a) = ‖z‖^2 * weight a := by
  apply Complex.ofReal_injective
  rw [← pair_self,pair_left,pair_scale,← mul_assoc,Complex.conj_mul',
    Complex.ofReal_mul,Complex.ofReal_pow,pair_self]

theorem basis_weight (i : D) : weight (basis i) = 1 := by
  rw [weight,basis_pair,basis,Matrix.of_apply,Matrix.one_apply_eq,Complex.one_re]

omit [DecidableEq D] in
theorem small_entry (hd : 2 ≤ Fintype.card D) (hu : weight u = 1) :
    ∃ i, ‖u i ()‖^2 < 1 := by
  by_contra! h
  have hs := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,← weight_sum,hu] at hs
  have hh : (2:ℝ) ≤ Fintype.card D := by exact_mod_cast hd
  linarith

omit [DecidableEq D] in
theorem normalize_col (a : Col D) (ha : 0 < weight a) :
    weight ((↑(√(weight a)):ℂ)⁻¹ • a) = 1 := by
  rw [weight_scale,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    inv_pow,sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']

omit [DecidableEq D] in
theorem orthogonal (hd : 2 ≤ Fintype.card D) (hu : weight u = 1) :
    ∃ y : Col D, weight y = 1 ∧ pair u y = 0 := by
  classical
  obtain ⟨i,hi⟩ := small_entry hd hu
  let y := basis i - conj (u i ()) • u
  have ho : pair u y = 0 := by
    rw [show y = _ from rfl,pair_sub,pair_scale,pair_self,hu,
      Complex.ofReal_one,mul_one,← pair_adj,basis_pair,sub_self]
  have hy : 0 < weight y := by
    rw [show y = _ from rfl,weight_sub,basis_weight,weight_scale,Complex.norm_conj,hu,
      pair_scale,basis_pair,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
    linarith
  exact ⟨_,normalize_col y hy,by rw [pair_scale,ho,mul_zero]⟩

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
