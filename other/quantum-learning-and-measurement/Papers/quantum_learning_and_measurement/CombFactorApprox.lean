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

public import Papers.quantum_learning_and_measurement.CombFactorAffine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Causal polynomial approximation with an exact reference

We divide the displacement by ‖z−1‖² + ε, approximate its coordinates in
the finite real span of causal directions, and multiply back by ‖z−1‖².
This continuous regularization permits an integrable error bound on the
whole real line.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Module Filter Finset
open scoped Matrix Matrix.Norms.Frobenius Topology

variable {P : List Port} {J : Response P} {ε : ℝ}

/-- `edge` is given by `‖z - 1‖^2`. -/
def edge (z : ℂ) : ℝ := ‖z - 1‖^2

theorem edge_nonneg (z : ℂ) : 0 ≤ edge z := sq_nonneg _

theorem edge_le {z : ℂ} (hz : z ∈ boundary) : edge z ≤ 4 := by
  have h := norm_sub_le z 1
  rw [mem_boundary.mp hz, norm_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)

theorem edge_continuous : Continuous edge :=
  ((continuous_id'.sub continuous_const).norm).pow 2

theorem edge_trig : Trig (fun z : boundary => edge z) := by
  open Polynomial in
    refine ⟨C (2 : ℂ) - C (2 : ℂ) * X, fun z => ?_⟩
  dsimp only
  rw [edge, Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm,
    mem_boundary.mp z.property]
  simp
  ring

/-- `regularized` is given by `(edge z + ε)⁻¹ • (J.top z - J.top 1)`. -/
def regularized (J : Response P) (ε : ℝ) (z : ℂ) : Sq P ℂ :=
  (edge z + ε)⁻¹ • (J.top z - J.top 1)

theorem regularized_continuous (hc : ContinuousOn J.top boundary) (he : 0 < ε) :
    ContinuousOn (regularized J ε) boundary :=
  ((edge_continuous.add continuous_const).continuousOn.inv₀
    (fun z _ => (add_pos_of_nonneg_of_pos (edge_nonneg z) he).ne')).smul
      (hc.sub continuousOn_const)

theorem regularized_mem (J : Response P) (ε : ℝ) {z : ℂ} (hz : z ∈ boundary) :
    regularized J ε z ∈ variation J :=
  (variation J).smul_mem _ (variation_mem J hz)

/-- Approximate a continuous map into the span, keeping it in that span. -/
theorem span_approx (J : Response P) {g : ℂ → Sq P ℂ}
    (hg : ContinuousOn g boundary) (hm : ∀ z ∈ boundary, g z ∈ variation J)
    (he : 0 < ε) :
    ∃ A : ℂ → Sq P ℂ, TrigMatrix A ∧ Continuous A ∧
      (∀ z, A z ∈ variation J) ∧ (∀ z ∈ boundary, ‖A z - g z‖ ≤ ε) ∧
      (∀ L : Response P, L.Causal → ∀ u : ℂ → ℝ,
        (∀ M ∈ variation J, CausalDirection M) →
        ∃ K : Response P, K.Causal ∧ K.top = fun z => L.top z + u z • A z) := by
  let W := variation J
  let b := Module.finBasis ℝ W
  let v := fun i => (b i : Sq P ℂ)
  choose a ha using fun i => (b.coord i).exists_extend
  let C := ∑ i, ‖v i‖
  have hC : 0 ≤ C := sum_nonneg (fun _ _ => norm_nonneg _)
  let δ := ε / (C + 1)
  have hd : 0 < δ := div_pos he (by positivity)
  choose p hp using fun i => trig_approx ((a i).continuous_of_finiteDimensional.comp_continuousOn
      hg)
    hd
  let q := fun i z => ((p i).eval z).re
  let A := fun z => ∑ i, q i z • v i
  have hq (i) : Trig (fun z : boundary => q i z) := ⟨p i, fun _ => rfl⟩
  refine ⟨A, trig_sum univ _ (fun i => (trig_const (v i)).smul (g := q i) (hq i)),
    continuous_finsetSum _ (fun i _ => (p i).continuous.re.smul continuous_const),
    fun z => W.sum_mem (fun i _ => W.smul_mem _ (b i).property), ?_, ?_⟩
  · intro z hz
    have hs : (∑ i, a i (g z) • v i) = g z := by
      let x : W := ⟨g z, hm z hz⟩
      have hx (i) : a i (g z) = b.repr x i := DFunLike.congr_fun (ha i) x
      simp_rw [hx]
      exact (W.coe_sum _ _).symm.trans (congrArg Subtype.val (b.sum_repr x))
    calc
      _ = ‖∑ i, (q i z - a i (g z)) • v i‖ := by
        simp only [sub_smul, sum_sub_distrib, hs, A]
      _ ≤ ∑ i, δ * ‖v i‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum (fun i _ => ?_))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hp i z hz).le (norm_nonneg _)
      _ = δ * C := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ = ε := div_mul_cancel₀ ε (by positivity : C + 1 ≠ 0)
  · intro L hl u hdir
    obtain ⟨K, hk, ht⟩ := lift_sum univ v (fun i => hdir _ (b i).property)
      (fun i z => u z * q i z) hl
    exact ⟨K, hk, by simp only [A, ht, Finset.smul_sum, smul_smul]⟩

theorem regulated_polynomial (h : J.Causal) (hc : ContinuousOn J.top boundary)
    (hh : ∀ z ∈ boundary, (J.top z).IsHermitian) (he : 0 < ε) :
    ∃ K : Response P, K.Causal ∧ TrigMatrix K.top ∧ Continuous K.top ∧
      K.top 1 = J.top 1 ∧ (∀ z, (K.top z).IsHermitian) ∧
      ∀ z ∈ boundary, ‖K.top z - J.top z‖ ≤
        edge z * ε + (ε / (edge z + ε)) * ‖J.top z - J.top 1‖ := by
  obtain ⟨A, ht, ha, hm, hb, hL⟩ := span_approx J (regularized_continuous hc he)
    (fun _ hz => regularized_mem J ε hz) he
  have h1 : (1 : ℂ) ∈ boundary := mem_boundary.mpr (by simp)
  obtain ⟨L, hl, hlt⟩ := Response.sample h h1
  obtain ⟨K, hk, heq⟩ := hL L hl edge (fun _ hx => variation_causal h hh hx)
  rw [hlt] at heq
  refine ⟨K, hk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact (trig_const _).add (ht.smul (g := edge) edge_trig)
  · rw [heq]
    exact continuous_const.add (edge_continuous.smul ha)
  · simp [heq, edge]
  · intro z
    rw [heq]
    exact (hh 1 h1).add (hermitian_smul (variation_causal h hh (hm z)).hermitian _)
  · intro z hz
    have hpos := add_pos_of_nonneg_of_pos (edge_nonneg z) he
    have he' : edge z * (edge z + ε)⁻¹ + ε / (edge z + ε) = 1 := by
      field_simp
    have hid : K.top z - J.top z = edge z • (A z - regularized J ε z) -
        (ε / (edge z + ε)) • (J.top z - J.top 1) := by
      rw [heq, regularized, smul_sub, smul_smul, sub_sub, ← add_smul, he', one_smul]
      dsimp only
      abel
    rw [hid]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (edge_nonneg _),
      Real.norm_of_nonneg (div_nonneg he.le hpos.le)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb z hz) (edge_nonneg _)) le_rfl

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
