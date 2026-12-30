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

public import Papers.quantum_learning_and_measurement.PulseGate
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Polynomial vectors and cancellation at a reflected pole

The coordinate-free definition below works equally for column vectors and
matrices applied to a variable input. In frequency coordinates, reflection
across the real axis is ordinary conjugation. This avoids special cases for
a pole at infinity in the disk coordinates.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Submodule Polynomial
open scoped ComplexConjugate InnerProductSpace

lemma eval_conjugate (p : ℂ[X]) (z : ℂ) :
    eval z (p.map (conj : ℂ →+* ℂ)) = conj (eval (conj z) p) := by
  simpa only [Complex.conj_conj] using
    (eval_map_apply (p := p) (conj : ℂ →+* ℂ) (conj z))

lemma eq_of_real_eval (p q : ℂ[X]) (h : ∀ x : ℝ, p.eval (x : ℂ) = q.eval (x : ℂ)) : p = q := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
  rintro z ⟨x, rfl⟩
  exact h x

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every linear coordinate is a polynomial of degree at most n. -/
def PolyVec (n : ℕ) (v : ℂ → E) : Prop :=
  ∀ y, ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z : ℂ, ⟪y, v z⟫_ℂ = p.eval z

namespace PolyVec
variable {n : ℕ} {v w : ℂ → E}

theorem const (x : E) : PolyVec n (fun _ => x) :=
  fun y => ⟨C ⟪y, x⟫_ℂ, by simp, fun _ => by simp⟩

theorem add (hv : PolyVec n v) (hw : PolyVec n w) : PolyVec n (fun z => v z + w z) := by
  intro y
  obtain ⟨p, hp, ep⟩ := hv y
  obtain ⟨q, hq, eq⟩ := hw y
  exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun z => by
    rw [inner_add_right, ep, eq, eval_add]⟩

theorem const_of_degree_zero (hv : PolyVec 0 v) (z : ℂ) : v z = v 0 := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨p, hp, ep⟩ := hv y
  rw [ep, ep, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp), eval_C, eval_C]

theorem sum_smul {ι : Type*} [Fintype ι] (p : ι → ℂ[X]) (e : ι → E)
    (hp : ∀ i, (p i).natDegree ≤ n) :
    PolyVec n (fun z => ∑ i, (p i).eval z • e i) := by
  intro y
  refine ⟨∑ i, p i * C ⟪y, e i⟫_ℂ, natDegree_sum_le_of_forall_le _ _
    (fun i _ => (natDegree_mul_C_le _ _).trans (hp i)), ?_⟩
  intro z
  simp only [inner_sum, inner_smul_right, eval_finsetSum, eval_mul, eval_C]

variable [FiniteDimensional ℂ E]

theorem project (hv : PolyVec n v) (K : Submodule ℂ E) :
    PolyVec n (fun z => K.starProjection (v z)) := by
  intro y
  obtain ⟨p, hp, ep⟩ := hv (K.starProjection y)
  exact ⟨p, hp, fun z => by rw [← inner_starProjection_left_eq_right, ep]⟩

/-- Vector polynomial division by a known zero, including the value *at*
the removable singularity. -/
theorem divide (hv : PolyVec (n + 1) v) {a : ℂ} (ha : v a = 0) :
    ∃ u : ℂ → E, PolyVec n u ∧ ∀ z, (z - a) • u z = v z := by
  let e := stdOrthonormalBasis ℂ E
  choose p hp ep using fun i => hv (e i)
  let q := fun i => p i /ₘ (X - C a)
  have hq (i) : (q i).natDegree ≤ n := by
    unfold q
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
    exact Nat.sub_le_iff_le_add.mpr (hp i)
  have hdiv (i) : (X - C a) * q i = p i :=
    mul_divByMonic_eq_iff_isRoot.mpr (by rw [IsRoot, ← ep, ha, inner_zero_right])
  refine ⟨_, sum_smul q e hq, fun z => ?_⟩
  rw [Finset.smul_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (e.sum_repr (v z))
  rw [smul_smul, e.repr_apply_apply, ep, ← hdiv i, eval_mul, eval_sub, eval_X, eval_C]

/-- Anti-linearity in the first input becomes polynomiality after reflecting
the argument. -/
theorem reflected_pairing (hv : PolyVec n v) (hw : PolyVec n w) :
    ∃ p : ℂ[X], ∀ z : ℂ, ⟪v (conj z), w z⟫_ℂ = p.eval z := by
  let e := stdOrthonormalBasis ℂ E
  choose p _ ep using fun i => hv (e i)
  choose q _ eq using fun i => hw (e i)
  refine ⟨∑ i, (p i).map (conj : ℂ →+* ℂ) * q i, fun z => ?_⟩
  rw [← e.sum_inner_mul_inner, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_conjugate, ← ep, ← eq, inner_conj_symm]

/-- Extend a real-axis Gram identity to every complex frequency. -/
theorem reflected_identity (hv : PolyVec n v) (hw : PolyVec n w) {q : ℂ[X]} {c : ℂ}
    (h : ∀ x : ℝ, ⟪v x, w x⟫_ℂ = conj (q.eval (x : ℂ)) * q.eval (x : ℂ) * c) (z : ℂ) :
    ⟪v (conj z), w z⟫_ℂ = conj (q.eval (conj z)) * q.eval z * c := by
  obtain ⟨p, ep⟩ := hv.reflected_pairing hw
  have he : p = q.map (conj : ℂ →+* ℂ) * q * C c := by
    apply eq_of_real_eval
    intro x
    rw [← ep, eval_mul, eval_mul, eval_conjugate, eval_C, Complex.conj_ofReal, h]
  rw [ep, he, eval_mul, eval_mul, eval_conjugate, eval_C]

end PolyVec

variable [FiniteDimensional ℂ E]

/-- The pole and its reflection are removed in complementary subspaces.
The statement uses no division at singular points. -/
theorem cancel_pair {v : ℂ → E} {n : ℕ} (hv : PolyVec (n + 1) v)
    (a : ℂ) (K : Submodule ℂ E) (ha : v a ∈ K) (hb : v (conj a) ∈ Kᗮ) :
    ∃ u : ℂ → E, PolyVec n u ∧ ∀ z, v z =
      (z - a) • u z + (a - conj a) • K.starProjection (u z) := by
  obtain ⟨f, hf, ef⟩ := (hv.project K).divide ((K.starProjection_apply_eq_zero_iff).mpr hb)
  obtain ⟨g, hg, eg⟩ := (hv.project Kᗮ).divide (starProjection_orthogonal_apply_eq_zero ha)
  refine ⟨_, (hf.project K).add (hg.project Kᗮ), fun z => ?_⟩
  have ef' : (z - conj a) • K.starProjection (f z) = K.starProjection (v z) := by
    rw [← map_smul, ef, project_twice]
  have eg' : (z - a) • Kᗮ.starProjection (g z) = Kᗮ.starProjection (v z) := by
    rw [← map_smul, eg, project_twice]
  have hz : K.starProjection (Kᗮ.starProjection (g z)) = 0 :=
    (K.starProjection_apply_eq_zero_iff).mpr (Kᗮ.starProjection_apply_mem _)
  rw [map_add, project_twice, hz, add_zero]
  calc
    v z = K.starProjection (v z) + Kᗮ.starProjection (v z) :=
      (K.starProjection_add_starProjection_orthogonal _).symm
    _ = _ := by rw [← ef', ← eg']; module

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
