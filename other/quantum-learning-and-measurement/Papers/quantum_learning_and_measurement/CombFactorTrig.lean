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

public import Papers.quantum_learning_and_measurement.CombFactorScore
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trigonometric approximation in the disk coordinate

On the unit circle the real parts of complex polynomials form a real
algebra. This supplies the approximation used in the square-integrability
argument without invoking distributions.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Polynomial
open scoped ComplexConjugate

theorem mixed_monomial {n m : ℕ} (h : m ≤ n) (a b z : ℂ) (hz : ‖z‖ = 1) :
    a * z^n * conj (b * z^m) = (a * conj b) * z^(n-m) := by
  have hp : z * conj z = 1 := by rw [Complex.mul_conj', hz]; simp
  have he : z^n * conj z^m = z^(n-m) := by
    calc
      _ = z^(n-m) * (z * conj z)^m := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ = _ := by rw [hp, one_pow, mul_one]
  rw [map_mul, map_pow, ← he]
  ring

theorem mixed_polynomial (p q : ℂ[X]) :
    ∃ r : ℂ[X], ∀ z : ℂ, ‖z‖ = 1 → (r.eval z).re = (p.eval z * conj (q.eval z)).re := by
  induction p using Polynomial.induction_on' with
  | add p p' ih ih' =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := ih'
    exact ⟨r+s, fun z hz => by
      rw [eval_add, eval_add, add_mul, Complex.add_re, Complex.add_re, hr z hz, hs z hz]⟩
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q q' ih ih' =>
      obtain ⟨r, hr⟩ := ih
      obtain ⟨s, hs⟩ := ih'
      exact ⟨r+s, fun z hz => by
        rw [eval_add, eval_add, map_add, mul_add, Complex.add_re, Complex.add_re,
          hr z hz, hs z hz]⟩
    | monomial m b =>
      rcases le_total m n with h | h
      · exact ⟨monomial (n-m) (a * conj b), fun z hz => by
          rw [eval_monomial, eval_monomial, eval_monomial, mixed_monomial h a b z hz]⟩
      · refine ⟨monomial (m-n) (b * conj a), fun z hz => ?_⟩
        rw [eval_monomial, eval_monomial, eval_monomial, ← mixed_monomial h b a z hz,
          ← Complex.conj_re (b * z^m * _), map_mul, Complex.conj_conj, mul_comm]

/-- `Trig` is given by `∃ p : ℂ[X], ∀ z : boundary, g z = (p.eval (z : ℂ)).re`. -/
def Trig (g : boundary → ℝ) : Prop :=
  ∃ p : ℂ[X], ∀ z : boundary, g z = (p.eval (z : ℂ)).re

theorem Trig.const (c : ℝ) : Trig (fun _ => c) := ⟨C (c : ℂ), fun _ => by simp⟩

theorem Trig.add {g h : boundary → ℝ} (hg : Trig g) (hh : Trig h) :
    Trig (fun z => g z + h z) := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := hh
  exact ⟨p + q, fun z => by simp only [hp, hq, eval_add, Complex.add_re]⟩

theorem Trig.mul {g h : boundary → ℝ} (hg : Trig g) (hh : Trig h) :
    Trig (fun z => g z * h z) := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := hh
  obtain ⟨r, hr⟩ := mixed_polynomial p q
  refine ⟨C (1/2 : ℂ) * (p*q+r), fun z => ?_⟩
  dsimp only
  rw [hp, hq, eval_mul, eval_C, eval_add, eval_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re, Complex.add_re,
    hr _ (mem_boundary.mp z.property), Complex.mul_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- `trigAlgebra` in trigonometric approximation in the disk coordinate. -/
def trigAlgebra : Subalgebra ℝ C(boundary, ℝ) where
  carrier := {g | Trig g}
  zero_mem' := Trig.const 0
  one_mem' := Trig.const 1
  add_mem' hg hh := Trig.add hg hh
  mul_mem' hg hh := Trig.mul hg hh
  algebraMap_mem' c := by
    change Trig (algebraMap ℝ C(boundary, ℝ) c)
    exact Trig.const c

theorem trig_separates : trigAlgebra.SeparatesPoints := by
  let u : C(boundary, ℝ) := ⟨fun z => (z : ℂ).re, continuous_subtypeVal.re⟩
  let v : C(boundary, ℝ) := ⟨fun z => (z : ℂ).im, continuous_subtypeVal.im⟩
  have hu : u ∈ trigAlgebra := ⟨X, fun _ => by simp [u]⟩
  have hv : v ∈ trigAlgebra := ⟨C (-Complex.I) * X, fun _ => by simp [v]⟩
  intro z w h
  by_cases he : u z = u w
  · exact ⟨v, ⟨v, hv, rfl⟩, fun hi => h (Subtype.ext (Complex.ext he hi))⟩
  · exact ⟨u, ⟨u, hu, rfl⟩, he⟩

theorem trig_approx {f : ℂ → ℝ} (hf : ContinuousOn f boundary) {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℂ[X], ∀ z ∈ boundary, |(p.eval z).re - f z| < ε := by
  let _ : CompactSpace boundary := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let g : C(boundary, ℝ) :=
    ⟨boundary.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨a, ha⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    trigAlgebra trig_separates g ε he
  obtain ⟨p, hp⟩ := (show Trig a.val from a.property)
  refine ⟨p, fun z hz => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist (f := a.val) (g := g)
    (⟨z, hz⟩ : boundary)).trans_lt (by rwa [dist_eq_norm] : dist a.val g < ε)
  rw [Real.dist_eq, hp] at h
  exact h

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
