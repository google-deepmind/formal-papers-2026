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

public import Papers.quantum_learning_and_measurement.GuardedPhaseFinite

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent qubit readout

A full-strength arm pair is read immediately in the imaginary
quadrature. The product of these one-site experiments is admissible
for the joint problem. Its information is the sum of the individual
squared visible phase velocities.
-/

open Matrix Phase Phase.Stream
open Phase.Metrology (oneFisher)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase

theorem retained_one {v : ℝ} (hv : Valid v) : retained v 1 = v := by
  have h : (retained v 1)^2 = v^2 := by
    rw [retained, inv_pow, one_pow, mul_one, Real.sq_sqrt (by have := noise_pos hv; positivity),
      add_comm,noise_identity hv]
  have hp : 0 ≤ retained v 1 := inv_nonneg.mpr (Real.sqrt_nonneg _)
  nlinarith only [h,hp,hv.1]

theorem independent_bit {v : ℝ} (hv : Valid v) (d : ℝ) :
    ∃ E : Bool → Mat Wire, (∀ y, (E y).PosSemidef) ∧ tester channelSpace (∑ y, E y) ∧
      oneFisher E (channel v) (d • phaseDerivative v) = (d*v)^2 := by
  obtain ⟨Z,⟨F,G,hF,hG,hb⟩,hz,hs⟩ := phase_block hv (b := 1) ⟨zero_le_one,le_rfl⟩
  rw [retained_one hv] at hz hs
  let u := -Complex.I
  let A := quadrature F Z G u
  let B := quadrature F Z G (-u)
  let E := fun y : Bool => if y then A else B
  have ht : tester channelSpace (A+B) := by
    rw [show A+B = _ from quadrature_sum F Z G u,smul_add]
    exact hF.mix hG (by norm_num) (by norm_num) (by norm_num)
  refine ⟨E,?_,?_,?_⟩
  · intro y
    cases y
    · exact quadrature_psd hb (show (-u)*conj (-u) = 1 by simp [u])
    · exact quadrature_psd hb (show u*conj u = 1 by simp [u])
  · simpa [E] using ht
  have hx := channel_proc hv
  have hw (w : ℂ) : rp (quadrature F Z G w) (channel v) =
      (1 + (w*(v : ℂ)).re) / 2 := by
    rw [quadrature_rp (hF.rp_eq hx) (hG.rp_eq hx) hx.1.isHermitian,hz]
  have ha : rp A (channel v) = 1/2 := by rw [hw]; simp [u]
  have hb' : rp B (channel v) = 1/2 := by rw [hw]; simp [u]
  let D := d • phaseDerivative v
  have hsum : rp A D + rp B D = 0 := by
    rw [rp_comm, rp_comm B, ← rp_add, rp_comm]
    exact phase_total v d ht
  have hdif : rp A D - rp B D = d*v := by
    rw [quadrature_difference ((phase_hermitian v).smul (IsSelfAdjoint.all d)),
      Matrix.smul_mul,trace_smul,Complex.real_smul,hs]
    simp [u]
  rw [oneFisher,Fintype.sum_bool]
  change rp A D ^ 2 / rp A (channel v) + rp B D ^ 2 / rp B (channel v) = _
  rw [ha,hb',← hdif]
  nlinarith only [congrArg (fun t : ℝ => t^2) hsum]

theorem independent_lower {ι : Type} [Fintype ι] [DecidableEq ι] {v d : ι → ℝ}
    (hv : ∀ i, Valid (v i)) : (∑ i, (d i*v i)^2) ≤ unrestricted v d := by
  choose E hE ht hinfo using fun i => independent_bit (hv i) (d i)
  choose U W L hW _ _ _ using fun i => phase_gauges (hv i)
  have hx (i : ι) : proc (phaseSpaces ι i) (nominal v i) := channel_proc (hv i)
  have hX (i : ι) : nominal v i = U i * (U i)ᴴ := (hW i).gram
  let R := fun i => (d i/2) • W i
  have hD (i : ι) : velocities v d i = R i * (U i)ᴴ + U i * (R i)ᴴ :=
    rescaled_slope (hW i) (d i)
  have hr (i : ι) (F : Mat Wire) : tester (phaseSpaces ι i) F → rp F (velocities v d i) = 0 :=
    phase_total (v i) (d i)
  have htest (i : ι) : tester (phaseSpaces ι i) (∑ y, E i y) := ht i
  have he := independent_fisher (Ω := fun _ => Bool) hx hX hD hE htest (fun i => hr i _ (htest i))
  have hle := Stream.fisher_le_jAll (fun _ => channel_traceless) hx hX hD hr
    (independent_psd (Ω := fun _ => Bool) hE) (independent_normalized htest)
  rw [he] at hle
  exact (Finset.sum_congr rfl fun i _ => (hinfo i).symm).trans_le hle

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
