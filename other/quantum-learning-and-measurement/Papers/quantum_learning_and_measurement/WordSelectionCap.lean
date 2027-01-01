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

public import Papers.quantum_learning_and_measurement.WordSelectionWeighted

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One failed scheduling threshold bounds every normalized joint measurement
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordFamily WordArms WordContour

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable {V U : ∀ i, Mat (n i)}
    (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hU : ∀ i, Base (S i) (X i) (D i) (V i) (U i))
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    {M : ℝ}

variable [Fintype Ω] [DecidableEq ι] {A : Ω → Type} [∀ w, Fintype (A w)]
    {H : ∀ w, A w → Mat (Row n (slots w))}

include hv hx hV hU hr in
theorem cap (h : Test slots S H) (ha : α ∈ Icc (0 : ℝ) 1)
    (hM : 0 < M) (hc : ∀ w, α * ∑ i ∈ slots w, prices S V U M i ≤ 31 / 20) :
    α^2 * WordFamily.fisher slots H X D ≤ (499/50) * M^2 := by
  have hp : 0 < 1/M := by positivity
  choose W d he hk hd hf hu hb using
    fun i => price_attained (hv i) (hx i) (hV i) (hU i) hp
  obtain ⟨B,hB⟩ := factors h.total_psd
  have hb' := h.derivative_bound hV he hB
  have hm : ∀ z : ℂ, ∃ Y : ∀ i, Mat (n i), ∀ i, proc (S i) (Y i) ∧
      ((1+angular (1/M) z*prices S V U M i) • Y i -
        (V i + z • W i)*(V i + z • W i)ᴴ).PosSemidef := by
    intro z
    have hs (i : ι) : proc (S i) (V i * (V i)ᴴ) := (hV i) ▸ hx i
    have ht (i : ι) (F : Mat (n i)) (hF : tester (S i) F) :
        rp F (W i * (V i)ᴴ + V i * (W i)ᴴ) = 0 := by
      rw [← he i, hr i F hF]
    exact Classical.axiomOfChoice fun i =>
      amplitude_majorant (hv i) (hs i) (ht i) hp (hk i) (hu i) z
  suffices hh : α^2 * WordFamily.fisher slots H X D * (1 / M)^2 < 499/50 by
    field_simp at hh
    linarith only [hh]
  apply scaled_information (amplitude_entire slots B V W) (h.nominal hx hV hB W) hb'
  intro z
  let a := ((↑(α*(1/M)) : ℂ)*z)
  obtain ⟨Y,hY⟩ := hm a
  obtain ⟨p,hn,hs,hbnd⟩ := h.weighted_norm (V := V) (U := W) (Y := Y) (z := a)
    (a := fun i => 1+angular (1/M) a*prices S V U M i) hB (fun i => (hY i).1)
    (fun i => (hY i).2)
  exact hbnd.trans (scaled_products ha hp z hk hc hn hs)

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
