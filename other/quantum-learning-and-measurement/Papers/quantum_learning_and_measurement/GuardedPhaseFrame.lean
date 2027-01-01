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

public import Papers.quantum_learning_and_measurement.GuardedPhaseEnvelope
public import Papers.quantum_learning_and_measurement.StreamValues

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A joint bound from two amplitude choices

At the distinguished panel the overlap need only have variation-valued
Hermitian part. On all remaining panels the whole overlap is a Hermitian
variation. Each mixed term therefore has zero real trace against any
product-normalized tester. This gives the directional information bound
needed by the supporting functional.
-/

open Matrix Phase Phase.Stream
open Phase.Metrology (variations effects_psd)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {V : Spaces n}
  {X D U W J : ∀ i, Mat (n i)} {H : Ω → Mat (∀ i, n i)}
  {T : Mat (∀ i, n i)} {i j : ι} {d C : ι → ℝ}

/-- A Hermitian partner kills the skew-Hermitian residue in real trace. -/
theorem paired_zero (hT : T.IsHermitian) (ht : Stream.normalized V T)
    (hx : ∀ k, proc (V k) (X k)) (h : j ≠ i) {A : Mat (n i)} {B : Mat (n j)}
    (ha : A + Aᴴ ∈ variations (V i)) (hb : B ∈ variations (V j)) (hh : B.IsHermitian) :
    rp T (pairSlot X i A j B) = 0 := by
  have hz : rp T (pairSlot X i (A+Aᴴ) j B) = 0 := by
    rw [rp,ht.two_variations hx h ha hb,Complex.zero_re]
  have he := rp_conj hT (pairSlot X i A j B)
  rw [pairSlot_adj (fun k => (hx k).1.isHermitian),hh.eq] at he
  unfold pairSlot at *
  rw [slot_add,rp_add,he] at hz
  linarith only [hz]

theorem mixed_zero (hT : T.IsHermitian) (ht : Stream.normalized V T)
    (hx : ∀ k, proc (V k) (X k))
    (hs : ∀ k, J k + (J k)ᴴ ∈ variations (V k))
    (hf : ∀ k, k ≠ i → J k ∈ variations (V k) ∧ (J k).IsHermitian) :
    rp T (mixed Finset.univ X J J) = 0 := by
  rw [Stream.mixed,rp_finset_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [rp_finset_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hba := Finset.ne_of_mem_erase hb
  by_cases hbi : b = i
  · obtain ⟨ha,hh⟩ := hf a (fun h => hba (hbi.trans h.symm))
    rw [← rp_conj hT, pairSlot_adj (fun k => (hx k).1.isHermitian),
      conjTranspose_conjTranspose, hh.eq, pairSlot_swap hba]
    exact paired_zero hT ht hx hba.symm (hs b) ha hh
  · obtain ⟨hb',hh⟩ := hf b hbi
    rw [hh.eq]
    exact paired_zero hT ht hx hba (hs a) hb' hh

/-- A local derivative amplitude at a specified reciprocal cost k.
The factor two in the derivative identity is absorbed by x/2 below. -/
structure Gauge {m : Type} [Fintype m] [DecidableEq m] (V : Submodule ℝ (Mat m))
    (X D : Mat m) (k : ℝ) (U W : Mat m) : Prop where
  /-- `Gauge.gram` has type `X = U*Uᴴ`. -/
  gram : X = U*Uᴴ
  /-- `Gauge.slope` has type `W*Uᴴ + U*Wᴴ = (2 : ℝ) • D`. -/
  slope : W*Uᴴ + U*Wᴴ = (2 : ℝ) • D
  /-- `Gauge.variation` has type `D ∈ variations V`. -/
  variation : D ∈ variations V
  /-- `Gauge.energy` has type `∃ P, proc V P ∧ W*Wᴴ = k⁻¹ • P`. -/
  energy : ∃ P, proc V P ∧ W*Wᴴ = k⁻¹ • P

/-- `Gauges` is given by `∃ U W L, Gauge V X D C U W ∧ W*Uᴴ = D ∧ D.IsHermitian ∧ Gauge V X D
(C+1) U L`. -/
def Gauges {m : Type} [Fintype m] [DecidableEq m] (V : Submodule ℝ (Mat m))
    (X D : Mat m) (C : ℝ) : Prop :=
  ∃ U W L, Gauge V X D C U W ∧ W*Uᴴ = D ∧ D.IsHermitian ∧ Gauge V X D (C+1) U L

section
variable {m : Type} [Fintype m] [DecidableEq m] {S : Submodule ℝ (Mat m)}
  {A B Y Z : Mat m} {k : ℝ}

theorem rescaled_slope (h : Gauge S A B k Y Z) (x : ℝ) :
    x • B = ((x/2) • Z) * Yᴴ + Y * ((x/2) • Z)ᴴ := by
  rw [Matrix.smul_mul, conjTranspose_smul, star_trivial, Matrix.mul_smul, ← smul_add,
    h.slope, smul_smul, div_mul_cancel₀ _ (by norm_num)]

theorem rescaled_energy (h : Gauge S A B k Y Z) (x : ℝ) :
    ∃ P, proc S P ∧ ((x/2) • Z) * ((x/2) • Z)ᴴ = (x^2/k/4) • P := by
  obtain ⟨P,hp,he⟩ := h.energy
  refine ⟨P,hp,?_⟩
  rw [Matrix.smul_mul,conjTranspose_smul,star_trivial,Matrix.mul_smul,he,smul_smul,smul_smul]
  congr 1
  rw [div_eq_mul_inv (x^2)]
  ring

end

variable [Fintype Ω]

theorem directional_fisher (hH : ∀ y, (H y).PosSemidef) (ht : Stream.normalized V (∑ y, H y))
    (hx : ∀ k, proc (V k) (X k)) (hg : ∀ k, Gauge (V k) (X k) (D k) (weight C i k) (U k) (W k))
    (hf : ∀ k, k ≠ i → W k * (U k)ᴴ = D k ∧ (D k).IsHermitian) (x : ι → ℝ) :
    Stream.fisher H X (fun k => x k • D k) ≤ ∑ k, (x k)^2 / weight C i k := by
  let L := fun k => (x k / 2) • W k
  have hX : overlap U U = X := funext fun k => (hg k).gram.symm
  have hD (k : ι) : x k • D k = L k * (U k)ᴴ + U k * (L k)ᴴ :=
    rescaled_slope (hg k) (x k)
  have hs (k : ι) : overlap L U k + (overlap L U k)ᴴ ∈ variations (V k) := by
    rw [overlap,conjTranspose_mul,conjTranspose_conjTranspose,← hD,← Complex.coe_smul]
    exact (variations (V k)).smul_mem _ (hg k).variation
  have hv (k : ι) (hne : k ≠ i) :
      overlap L U k ∈ variations (V k) ∧ (overlap L U k).IsHermitian := by
    obtain ⟨he,hh⟩ := hf k hne
    rw [overlap,show L k = _ from rfl,Matrix.smul_mul,he]
    refine ⟨?_,hh.smul (IsSelfAdjoint.all _)⟩
    rw [← Complex.coe_smul]
    exact (variations (V k)).smul_mem _ (hg k).variation
  have hz := mixed_zero (effects_psd hH).isHermitian ht hx hs hv
  refine (Stream.fisher_le_energy (fun k => (hg k).gram) hD hH).trans ?_
  rw [energy_expansion,hX,rp_add,hz,add_zero,velocity,rp_finset_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  obtain ⟨P,hp,he⟩ := rescaled_energy (hg k) (x k)
  change 4 * rp (∑ y, H y) (Stream.slot X k (((x k/2) • W k)*((x k/2) • W k)ᴴ)) ≤ _
  rw [he,slot_smul_real,rp_smul,rp,ht.slot hx hp,Complex.one_re]
  linarith

theorem gauges_fisher (hH : ∀ y, (H y).PosSemidef) (ht : Stream.normalized V (∑ y, H y))
    (hx : ∀ k, proc (V k) (X k)) (hg : ∀ k, Gauges (V k) (X k) (D k) (C k))
    (i : ι) (x : ι → ℝ) :
    Stream.fisher H X (fun k => x k • D k) ≤ ∑ k, (x k)^2 / weight C i k := by
  choose U W L hW he hh hL using hg
  let Y := fun k => if k = i then L k else W k
  refine directional_fisher (U := U) (W := Y) hH ht hx ?_ ?_ x
  · intro k
    by_cases hki : k = i
    · rw [weight,ite_eq_left hki,show Y k = L k from ite_eq_left hki]
      exact hL k
    · rw [weight,ite_eq_right hki,add_zero,show Y k = W k from ite_eq_right hki]
      exact hW k
  · intro k hki
    rw [show Y k = W k from ite_eq_right hki]
    exact ⟨he k,hh k⟩

omit [∀ i, DecidableEq (n i)] in
theorem fisher_table (H : Ω → Mat (∀ i, n i)) (X D : ∀ i, Mat (n i)) (x : ι → ℝ) :
    Stream.fisher H X (fun k => x k • D k) =
      information (fun y => rp (H y) (tensor X))
        (fun y k => rp (H y) (Stream.slot X k (D k))) x := by
  simp only [Stream.fisher, Stream.tangent, slot_smul_real, rp_finset_sum, rp_smul,
    information, signal]

theorem fisher_relaxed (hH : ∀ y, (H y).PosSemidef) (ht : Stream.normalized V (∑ y, H y))
    (hx : ∀ k, proc (V k) (X k)) (hg : ∀ k, Gauges (V k) (X k) (D k) (C k))
    (hd : ∀ k, 0 ≤ d k) (hC : ∀ k, 0 < C k) :
    Stream.fisher H X (fun k => d k • D k) ≤ relaxedValue d C := by
  rw [fisher_table]
  refine information_bound hd hC (fun y => rp_nonneg (hH y)
    (tensor_psd (fun k => (hx k).1))) fun i x => ?_
  rw [← fisher_table]
  exact gauges_fisher hH ht hx hg i x

variable [∀ i, Nonempty (n i)]

/-- An unrestricted product-normalized tester with arbitrary finite
outcome space and memory is controlled by the scalar relaxation. -/
theorem joint_relaxed (hv : ∀ k, traceless (V k)) (hx : ∀ k, proc (V k) (X k))
    (hg : ∀ k, Gauges (V k) (X k) (D k) (C k)) (hd : ∀ k, 0 ≤ d k) (hC : ∀ k, 0 < C k) :
    Stream.jAll V X (fun k => d k • D k) ≤ relaxedValue d C :=
  Stream.jAll_le hv fun _ _ hH ht => fisher_relaxed hH ht hx hg hd hC

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
