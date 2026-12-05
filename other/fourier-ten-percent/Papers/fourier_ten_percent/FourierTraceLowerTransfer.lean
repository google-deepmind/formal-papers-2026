/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierCyclicTraceMoment
public import Papers.fourier_ten_percent.FourierPrincipalEdgeTransfer
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A lower-edge test using actual normalized traces of finite Fourier projection sums. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierTraceLowerTransfer
open Matrix Finset MeasureTheory Filter RandomDenseCompression FourierCyclicTraceMoment
open scoped Matrix Matrix.Norms.L2Operator Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem entry_le (A : Matrix I I ℂ) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  let x := EuclideanSpace.single j (1:ℂ)
  let L := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A
  have h : L x i = A i j := by
    change ((Matrix.toEuclideanLin A (WithLp.toLp 2 (Pi.single j 1))) i) = _
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp,Matrix.mulVec_single_one]
    rfl
  calc
    _ = ‖L x i‖ := by rw [h]
    _ ≤ ‖L x‖ := PiLp.norm_apply_le (L x) i
    _ ≤ ‖L‖*‖x‖ := L.le_opNorm _
    _ = _ := by simp [x,L,Matrix.cstar_norm_def]

/-- Domination by the Euclidean operator norm, with the true dimension-normalized trace. -/
theorem normalizedTrace_norm_le (A : Matrix I I ℂ) : ‖normalizedTrace A‖ ≤ ‖A‖ := by
  by_cases hn : 0 < Fintype.card I
  · have hn' : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hn
    rw [normalizedTrace,norm_div,Complex.norm_natCast,div_le_iff₀ hn']
    calc
      _ ≤ ∑ i, ‖A i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : I, ‖A‖ := sum_le_sum (fun i _ => entry_le A i i)
      _ = _ := by simp [mul_comm]
  · have hzero : Fintype.card I = 0 := by omega
    simp [normalizedTrace,hzero,norm_nonneg]

/-- The sum of the coordinate projection and its conjugate by `F`. -/
def additive (F : Matrix I I ℂ) (s : Finset I) := coordP s + Fᴴ * coordP s * F

/-- A bad principal norm forces every normalized additive moment below its scalar threshold. -/
theorem moment_le_of_principal_le [Nonempty I] (F : Matrix I I ℂ) (hF : F ∈ unitary (Matrix I I ℂ))
    (s : Finset I) {b : ℝ} (hb : 0 ≤ b) (hs : principalNorm F s ≤ b) (m : ℕ) :
    (normalizedTrace (additive F s ^ m)).re ≤ (1+b)^m := by
  refine (Complex.re_le_norm _).trans
      ((normalizedTrace_norm_le _).trans ((norm_pow_le _ _).trans ?_))
  apply pow_le_pow_left₀ (norm_nonneg _)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have hp : coordP (∅ : Finset I) = 0 := by ext i j; simp [coordP_apply]
    simp [additive,hp]; linarith
  · unfold additive
    rw [principalNorm_projection_sum F hF s hne]
    linarith

/-- Positive separation in a single true normalized additive moment bounds the one-sided
probability of a too-small principal norm. No measurability assumption on the selector is needed. -/
theorem lower_event_le_moment [Nonempty I] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : X → Finset I)
    (F : Matrix I I ℂ) (hF : F ∈ unitary (Matrix I I ℂ)) {b a : ℝ} (hb : 0 ≤ b)
    (m : ℕ) (ha : (1 + b) ^ m < a) :
    μ {x | principalNorm F (S x) ≤ b} ≤ μ {x |
      (a-(1+b)^m)/2 < |(normalizedTrace (additive F (S x)^m)).re - a|} := by
  apply measure_mono
  intro x hx
  have h := moment_le_of_principal_le F hF (S x) hb hx m
  change _ < |(normalizedTrace (additive F (S x)^m)).re-a|
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Convergence in probability of the actual finite moments, and an edge moment witness,
give the lower norm bound for a single selector in the discrete Fourier matrix. -/
theorem fourier_probability_lower_of_moments {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ : (n : ℕ) → Measure (X n)) (S : (n : ℕ) → X n → Finset (ZMod (n + 1)))
    (a : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b) (witness : ∃ m, (1 + b) ^ m < a m)
    (mom : ∀ m ε, 0 < ε → Tendsto (fun n => μ n {x |
      ε < |(normalizedTrace (additive (fourierMatrix (n + 1)) (S n x) ^ m)).re - a m|})
          atTop (𝓝 0)) :
    Tendsto (fun n => μ n {x | principalNorm (fourierMatrix (n+1)) (S n x) ≤ b}) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := witness
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (mom m _ (by linarith : 0 < (a m-(1+b)^m)/2)) (fun _ => zero_le)
    (fun n => lower_event_le_moment (μ n) (S n) _ (fourierMatrix_unitary _) hb m hm)

end FourierTraceLowerTransfer

end

end Papers.fourier_ten_percent
