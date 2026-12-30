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

public import Papers.quantum_learning_and_measurement.CertFiniteEvery

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From a hard-budget exponent to confidence under the full lifetime constraint
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open Integrated.Cuts
open Real
variable {d S ε η : ℝ} {k n L t : ℕ}

theorem dual_upper (hd : 0 < d) (he : 0 < ε) (hs : 0 ≤ S) {v : ℝ} (hv : 0 ≤ v)
    (hn : Resources.cost d S ε * v ≤ n) :
    v ≤ Resources.score d S ε n := by
  have ht := (max_le_iff.mp (show max (Resources.linear d ε * v)
    (Resources.quadratic d S ε * v) ≤ n by
      rw [← max_mul_of_nonneg _ _ hv]; exact hn))
  have hh : 0 < 1 + S/d := by positivity
  rw [Resources.score]
  refine le_min ?_ ?_
  · have hl := ht.1
    rw [Resources.linear] at hl
    field_simp at hl ⊢
    linarith
  · have hl := ht.2
    rw [Resources.quadratic] at hl
    field_simp at hl ⊢
    linarith

theorem saturated (hd : 0 < d) (he : 0 < ε)
    (hk : d / ε ≤ S) : Resources.score d S ε n = n*ε/d := by
  rw [Resources.score,min_eq_left]
  have hl := (div_le_iff₀ he).mp hk
  have hh : 1 ≤ ε * (1+S/d) := by
    field_simp
    nlinarith only [hl,mul_pos hd he]
  have hq := mul_le_mul_of_nonneg_left hh (show 0 ≤ n*ε/d by positivity)
  rw [mul_one] at hq
  exact hq.trans_eq (by ring)

theorem cap_recedes (hd : 0 < d) (he : 0 < ε) (hn : 0 < n)
    (h : d / ε + 1 ≤ n) (hb : S ≤ ((L - 1 : ℕ) : ℝ) * k) :
    Resources.score d (Risk.trimmed S n k) ε n = Resources.score d S ε n := by
  rcases le_total S (((n-1:ℕ):ℝ)*k) with ht|ht
  · rw [Risk.trimmed,min_eq_left ht]
  rw [Risk.trimmed,min_eq_right ht]
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    simp only [Nat.cast_zero,mul_zero] at hb ht ⊢
    rw [le_antisymm hb ht]
  · have hv : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hi : d/ε ≤ ((n-1:ℕ):ℝ)*k := by
      refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) hv)
      rw [Nat.cast_sub hn,Nat.cast_one]
      linarith only [h]
    rw [saturated hd he hi,saturated hd he (hi.trans ht)]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
