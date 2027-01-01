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

public import Papers.quantum_learning_and_measurement.CombFactorDirichlet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Correcting the sampled Fourier multipliers

For a trigonometric polynomial the triangular multipliers in kernel_sum
can be inverted. These inverses tend to one. We record joint convergence
as the index increases and the frequency tends to any fixed circle point.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology ComplexConjugate

open Polynomial

/-- `mass` is given by `(sampleCount L : ℂ) * L`. -/
def mass (L : ℕ) : ℂ := (sampleCount L : ℂ) * L

theorem mass_conj (L : ℕ) : conj (mass L) = mass L := by simp [mass]

/-- `Correctable` has type `Prop` in correcting the sampled Fourier multipliers. -/
def Correctable (f : boundary → ℂ) : Prop :=
  ∃ g : ℕ → boundary → ℂ,
    (∀ z : boundary, Tendsto (fun p : ℕ × boundary => g p.1 p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (f z))) ∧
    ∀ᶠ L in atTop, ∀ z : boundary,
      ∑ t : Fin (sampleCount L), kernel L z (sample L t) * g L (sample L t) = mass L * f z

/-- `correction` is given by `(1 - (k : ℂ) / L)⁻¹`. -/
def correction (k L : ℕ) : ℂ := (1 - (k : ℂ) / L)⁻¹

theorem correction_tendsto (k : ℕ) : Tendsto (correction k) atTop (𝓝 1) := by
  have ht : Tendsto (fun L : ℕ => (k : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun L : ℕ => (k : ℂ) / (L : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp ht
  simpa using! (hc.const_sub 1).inv₀ (by simp)

theorem correction_cancel {k L : ℕ} (h : k < L) :
    correction k L * ↑(L - k : ℕ) = (L : ℂ) := by
  have hl : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkl : (L : ℂ) - (k : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  rw [correction, Nat.cast_sub h.le, ← div_self hl, div_sub_div_same, inv_div]
  field_simp

theorem correctable_power (k : ℕ) : Correctable (fun z => (z : ℂ)^k) := by
  refine ⟨fun L z => correction k L * (z : ℂ)^k, ?_, ?_⟩
  · intro z
    have h1 := (correction_tendsto k).comp
      (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ 𝓝 z) (atTop : Filter ℕ))
    have h2 := (continuous_subtypeVal.tendsto z).comp
      (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 z) (𝓝 z))
    simpa only [Function.comp_apply, one_mul] using h1.mul (h2.pow k)
  · filter_upwards [eventually_gt_atTop k] with L hL
    intro z
    calc
      _ = correction k L *
          ∑ t : Fin (sampleCount L), kernel L z (sample L t) * (sample L t : ℂ)^k := by
        rw [Finset.mul_sum]
        exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = (sampleCount L : ℂ) * (correction k L * ↑(L-k : ℕ)) * (z : ℂ)^k := by
        rw [kernel_sum hL _ (mem_boundary.mp z.property)]
        ring
      _ = _ := by rw [correction_cancel hL, mass]

variable {f g : boundary → ℂ}

theorem Correctable.add (hf : Correctable f) (hg : Correctable g) :
    Correctable (fun z => f z + g z) := by
  obtain ⟨u, hu, heu⟩ := hf
  obtain ⟨v, hv, hev⟩ := hg
  refine ⟨fun L z => u L z + v L z, fun z => (hu z).add (hv z), ?_⟩
  filter_upwards [heu, hev] with L h h'
  intro z
  simp only [mul_add, sum_add_distrib, h z, h' z]

theorem Correctable.scale (hf : Correctable f) (c : ℂ) :
    Correctable (fun z => c * f z) := by
  obtain ⟨u, hu, heu⟩ := hf
  refine ⟨fun L z => c * u L z, fun z => (hu z).const_mul c, ?_⟩
  filter_upwards [heu] with L h
  intro z
  rw [mul_left_comm (mass L), ← h z, Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem Correctable.star (hf : Correctable f) : Correctable (fun z => conj (f z)) := by
  obtain ⟨u, hu, heu⟩ := hf
  refine ⟨fun L z => conj (u L z), fun z => (Complex.continuous_conj.tendsto _).comp (hu z), ?_⟩
  filter_upwards [heu] with L h
  intro z
  simpa only [map_sum, map_mul, kernel_real, mass_conj] using congrArg (conj : ℂ → ℂ) (h z)

theorem correctable_polynomial (p : ℂ[X]) : Correctable (fun z => p.eval (z : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a => simpa only [eval_monomial] using (correctable_power n).scale a

theorem correctable_real {u : boundary → ℝ} (h : Trig u) :
    Correctable (fun z => (u z : ℂ)) := by
  obtain ⟨p, hp⟩ := h
  have ht := correctable_polynomial p
  convert! (ht.add ht.star).scale (1/2) using 1
  funext z
  rw [hp, Complex.add_conj]
  push_cast
  ring

theorem correctable_trig (hr : Trig (fun z => (f z).re))
    (hi : Trig (fun z => (f z).im)) : Correctable f := by
  convert! (correctable_real hr).add ((correctable_real hi).scale Complex.I) using 1
  funext z
  rw [mul_comm Complex.I, Complex.re_add_im]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
