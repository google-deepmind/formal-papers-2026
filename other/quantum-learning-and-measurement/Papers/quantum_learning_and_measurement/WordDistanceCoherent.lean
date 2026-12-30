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

public import Papers.quantum_learning_and_measurement.WordDistanceData

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Upper bounds on the coherent design score
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open Receiver.Decision

variable {ι : Type} {n : ι → Type} [Fintype ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y Z F : ∀ i, Mat (n i)}
    {t E r : ℝ}

variable [DecidableEq ι] {A : Type} [Fintype A]
  {H : A → Mat (∀ i, n i)} {G : ∀ i, n i → Mat (n i)}

theorem fixed_gap (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hh : ∀ d, Fixed V X Y d → d.h ≤ r) :
    Gap V X Y (Real.sqrt (8*r)) := by
  intro Z hz
  let c := ‖(∏ i, (Y i * Z i).trace) - ∏ i, (X i * Z i).trace‖
  have hc : 3*c/6 ≤ c/2 := by linarith
  obtain ⟨u,H,K,h⟩ := WordBinary.readout hz hc
  have hf : Fixed V X Y (pair X Y (Stream.bitEffects H K)) :=
    Or.inr ⟨_,_,_,_,_,h,rfl⟩
  have hd := hf.valid hx hy
  have hi : (rp H (Stream.tensor Y) - rp H (Stream.tensor X))^2 ≤ 2*r :=
    (coin (p := sample X (Stream.bitEffects H K)) (q := sample Y (Stream.bitEffects H K))
      hd.1 hd.2).trans (mul_le_mul_of_nonneg_left (hh _ hf) (by norm_num))
  have ha := h.advantage hx hy
  rw [norm_sub_rev]
  change c ≤ _
  have hn : 0 ≤ c := norm_nonneg _
  have h1 := pow_le_pow_left₀ (show 0 ≤ 3*c/6 by positivity) ha 2
  rw [sq_abs] at h1
  exact Real.le_sqrt_of_sq_le (by linarith only [hi,h1])

theorem fixed_phase [∀ i, Nonempty (n i)]
    (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) (1 / 100)) (hh : ∀ d, Fixed V X Y d → d.h ≤ r) :
    Stream.rSigma V (segment X Y t) (delta X Y) ^ 2 ≤ 60*r :=
  (fixed_gap hx hy hh).sigma hv hx hy ht hr

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
