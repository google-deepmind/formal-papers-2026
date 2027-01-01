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

public import Papers.quantum_learning_and_measurement.StreamSignalTests

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realizing the common scale by local tester mixtures

The new block has midpoint trace 1/(1 + u d), where d is the original
midpoint loss. Every direction of zero tester trace has relative change
u times its original contrast. Inactive sites use the tester unchanged.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

variable {m : Type} {u d : ℝ} {x : ℂ}

/-- `signalMix` is given by `(1 - u / (1 + u*d)) • F + (u / (1 + u*d)) • Z`. -/
def signalMix (F Z : Mat m) (u d : ℝ) :=
  (1 - u / (1 + u*d)) • F + (u / (1 + u*d)) • Z

variable [Fintype m] [DecidableEq m] {V : Submodule ℝ (Mat m)} {X Y C D F Z : Mat m}

theorem signalMix_cross (hf : tester V F) (hz : cross V Z)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hd : 0 ≤ d) : cross V (signalMix F Z u d) := by
  have h : u / (1 + u*d) ≤ 1 := (div_le_one (by positivity)).mpr
    (hu'.trans (le_add_of_nonneg_right (mul_nonneg hu hd)))
  exact hf.cross_self.mix hz (sub_nonneg.mpr h) (by positivity) (sub_add_cancel _ _)

/-- Normalization and relative contrast of any zero-mass direction. -/
theorem signalMix_traces (hf : tester V F) (hc : proc V C) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hC : (C * Z).trace = 1 - (d : ℂ)) (hD : (D * F).trace = 0) :
    (C * signalMix F Z u d).trace = 1 / ((1 + u*d : ℝ) : ℂ) ∧
    (D * signalMix F Z u d).trace = (u : ℂ) * (D * Z).trace / ((1 + u*d : ℝ) : ℂ) := by
  have hden : ((1 + u*d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [signalMix, mul_add, Matrix.mul_smul, trace_add, trace_smul, Complex.real_smul,
    hf.2 _ hc, hD, hC, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
  constructor
  · field_simp
    push_cast
    ring
  · ring

theorem signalMix_pair (hf : tester V F) (hx : proc V X) (hy : proc V Y)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hm : (mid X Y * Z).trace = 1 - (d : ℂ))
    (hδ : ((Y - X) * Z).trace = x) :
    (X * signalMix F Z u d).trace = (1 - (u : ℂ) * x / 2) / ((1 + u*d : ℝ) : ℂ) ∧
    (Y * signalMix F Z u d).trace = (1 + (u : ℂ) * x / 2) / ((1 + u*d : ℝ) : ℂ) := by
  have hD : ((Y-X) * F).trace = 0 := by
    rw [sub_mul, trace_sub, hf.2 _ hx, hf.2 _ hy, sub_self]
  obtain ⟨h₁,h₂⟩ := signalMix_traces hf (hx.mid hy) hd hu hm hD
  rw [mid_trace] at h₁
  rw [hδ, sub_mul, trace_sub] at h₂
  constructor
  · linear_combination h₁ - h₂/2
  · linear_combination h₁ + h₂/2

/-- A real midpoint is unchanged when the imaginary contrast is reflected. -/
theorem signal_reflection (hx : proc V X) (hy : proc V Y) (hz : cross V Z)
    (hm : (mid X Y * Z).trace = 1 - (d : ℂ)) (hδ : ((Y - X) * Z).trace = x) :
    ∃ Q, cross V Q ∧ (mid X Y * Q).trace = 1 - (d : ℂ) ∧
      ((Y-X) * Q).trace = upperPhase x := by
  unfold upperPhase
  split
  · exact ⟨Z,hz,hm,hδ⟩
  refine ⟨Zᴴ,hz.adjoint,?_,?_⟩
  · rw [trace_adj (hx.mid hy).1.isHermitian, hm, map_sub, map_one, Complex.conj_ofReal]
  · rw [trace_adj (hy.1.isHermitian.sub hx.1.isHermitian), hδ]

section Product

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {X Y F Z : ∀ i, Mat (n i)} {a : ι → ℂ} {b : ι → ℝ}

omit [DecidableEq ι] in
/-- Include any subset, with exact unit multipliers on its complement. -/
theorem signal_realized (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hf : ∀ i, tester (V i) (F i)) (hz : ∀ i, cross (V i) (Z i))
    (hb : ∀ i, 0 ≤ b i) (hm : ∀ i, (mid (X i) (Y i) * Z i).trace = 1 - (b i : ℂ))
    (hδ : ∀ i, ((Y i - X i) * Z i).trace = a i)
    (I : Finset ι) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ A : ∀ i, Mat (n i), (∀ i, cross (V i) (A i)) ∧
      ‖(∏ i, (Y i * A i).trace) - ∏ i, (X i * A i).trace‖ / 2 = signalGap I a b u := by
  classical
  let A := fun i => if i ∈ I then signalMix (F i) (Z i) u (b i) else F i
  have hA (i : ι) : cross (V i) (A i) := by
    unfold A
    split
    · exact signalMix_cross (hf i) (hz i) hu hu' (hb i)
    · exact (hf i).cross_self
  have hprod (P : ∀ i, Mat (n i)) (hp : ∀ i, proc (V i) (P i)) (z : ι → ℂ)
      (h : ∀ i, (P i * signalMix (F i) (Z i) u (b i)).trace = z i) :
      (∏ i, (P i * A i).trace) = ∏ i ∈ I, z i := by
    have hoff (i : ι) (_ : i ∈ Finset.univ) (hi : i ∉ I) : (P i * A i).trace = 1 := by
      rw [show A i = F i from ite_eq_right hi, (hf i).2 _ (hp i)]
    rw [← Finset.prod_subset (Finset.subset_univ I) hoff]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [show A i = signalMix (F i) (Z i) u (b i) from ite_eq_left hi, h]
  have htrace (i : ι) := signalMix_pair (hf i) (hx i) (hy i) (hb i) hu (hm i) (hδ i)
  refine ⟨A,hA,?_⟩
  rw [hprod X hx _ (fun i => (htrace i).1), hprod Y hy _ (fun i => (htrace i).2)]
  rfl

end Product


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
