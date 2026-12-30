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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Real trace duality and positive extensions on complex matrices

The Riesz extension theorem supplies a positive extension because the identity
belongs to the specified subspace. Testing on rank-one outer products and
their imaginary multiples identifies the representing matrix as PSD.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

noncomputable section
namespace Phase

/-- Square complex matrices indexed by n. -/
abbrev Mat (n : Type*) := Matrix n n ℂ

variable {n : Type*} [Fintype n]

/-- Real bilinear trace pairing. -/
def rp (X Y : Mat n) : ℝ := (X * Y).trace.re

lemma rp_comm (X Y : Mat n) : rp X Y = rp Y X := by
  unfold rp
  rw [trace_mul_comm]

@[simp] lemma rp_zero (X : Mat n) : rp X 0 = 0 := by simp [rp]

@[simp] lemma rp_zero_left (X : Mat n) : rp 0 X = 0 := by simp [rp]

@[simp] lemma rp_one [DecidableEq n] (X : Mat n) : rp X 1 = X.trace.re := by simp [rp]

@[simp] lemma rp_one_left [DecidableEq n] (X : Mat n) : rp 1 X = X.trace.re := by simp [rp]

lemma rp_add (X Y Z : Mat n) : rp X (Y + Z) = rp X Y + rp X Z := by
  simp [rp, mul_add]

lemma rp_smul (X Y : Mat n) (r : ℝ) : rp X (r • Y) = r * rp X Y := by
  simp [rp]

lemma rp_conj {D : Mat n} (hd : D.IsHermitian) (X : Mat n) : rp D Xᴴ = rp D X := by
  unfold rp
  rw [← hd.eq, ← conjTranspose_mul, trace_conjTranspose, hd.eq, trace_mul_comm]
  simp

/-- Send a matrix to its real trace pairing with a second matrix. -/
def pairMap : Mat n →ₗ[ℝ] (Mat n →ₗ[ℝ] ℝ) where
  toFun X :=
    { toFun := rp X
      map_add' := rp_add X
      map_smul' := fun c Y => rp_smul X Y c }
  map_add' X Y := by
    apply LinearMap.ext
    intro Z
    change rp (X + Y) Z = rp X Z + rp Y Z
    rw [rp_comm, rp_add, rp_comm Z, rp_comm Z]
  map_smul' c X := by
    apply LinearMap.ext
    intro Z
    change rp (c • X) Z = c * rp X Z
    rw [rp_comm, rp_smul, rp_comm]

lemma rp_ext {X Y : Mat n} (h : ∀ Z, rp X Z = rp Y Z) : X = Y := by
  have hh : ((X - Y)ᴴ * (X - Y)).trace.re = 0 := by
    rw [trace_mul_comm, sub_mul, trace_sub, Complex.sub_re]
    exact sub_eq_zero.mpr (h _)
  have hn := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (X - Y)).trace_nonneg
  have he : ((X - Y)ᴴ * (X - Y)).trace = 0 := Complex.ext hh hn.2.symm
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp he)

theorem trace_representation (f : Mat n →ₗ[ℝ] ℝ) : ∃ Y : Mat n, ∀ X, rp Y X = f X := by
  have hi : Function.Injective (pairMap (n := n)) := by
    intro X Y h
    exact rp_ext (fun Z => LinearMap.congr_fun h Z)
  have hs : Function.Surjective (pairMap (n := n)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap ℝ ℝ, Module.finrank_self, mul_one])).mp hi
  obtain ⟨Y, rfl⟩ := hs f
  exact ⟨Y, fun _ => rfl⟩

lemma mem_span_of_rp {S : Set (Mat n)} {P : Mat n}
    (h : ∀ X, (∀ D ∈ S, rp D X = 0) → rp P X = 0) :
    P ∈ Submodule.span ℝ S := by
  by_contra hn
  obtain ⟨f, hne, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨Y, hy⟩ := trace_representation f
  apply hne
  rw [← hy, rp_comm]
  apply h
  intro D hd
  rw [rp_comm, hy]
  have hmem : f D ∈ Submodule.map f (Submodule.span ℝ S) :=
    ⟨D, Submodule.subset_span hd, rfl⟩
  rwa [hzero, Submodule.mem_bot] at hmem

/-- The real part of a matrix is positive in the Hermitian order. -/
def accretive (n : Type*) : PointedCone ℝ (Mat n) where
  carrier := {X | (X + Xᴴ).PosSemidef}
  zero_mem' := by simp [PosSemidef.zero]
  add_mem' := by
    intro X Y hX hY
    change (X + Xᴴ).PosSemidef at hX
    change (Y + Yᴴ).PosSemidef at hY
    change (X + Y + (X + Y)ᴴ).PosSemidef
    rw [conjTranspose_add, add_add_add_comm]
    exact hX.add hY
  smul_mem' := by
    rintro ⟨c,hc⟩ X hX
    change (X + Xᴴ).PosSemidef at hX
    change (c • X + (c • X)ᴴ).PosSemidef
    rw [conjTranspose_smul, star_trivial, ← smul_add]
    exact hX.smul hc

theorem positive_trace_representation [DecidableEq n] (S : Submodule ℝ (Mat n))
    (hI : (1 : Mat n) ∈ S) (f : Mat n →ₗ[ℝ] ℝ)
    (hf : ∀ X ∈ S, (X + Xᴴ).PosSemidef → 0 ≤ f X) :
    ∃ R : Mat n, R.PosSemidef ∧ ∀ X ∈ S, rp R X = f X := by
  have hshift (Y : Mat n) : ∃ X : S, (X : Mat n) + Y ∈ accretive n := by
    let B := Y + Yᴴ
    have hB : IsSelfAdjoint B := by
      change (Y + Yᴴ)ᴴ = _
      simp [B, add_comm]
    have hh := IsSelfAdjoint.neg_algebraMap_norm_le_self B hB
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff, sub_neg_eq_add] at hh
    refine ⟨⟨(‖B‖ / 2 : ℝ) • 1, S.smul_mem _ hI⟩, ?_⟩
    change ((‖B‖ / 2 : ℝ) • 1 + Y + ((‖B‖ / 2 : ℝ) • 1 + Y)ᴴ).PosSemidef
    rw [conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one,
      add_add_add_comm, ← add_smul, add_halves, add_comm]
    exact hh
  obtain ⟨g, hg, hpos⟩ := riesz_extension (accretive n) (f.toPMap S)
    (fun x hx => hf x x.property hx) hshift
  obtain ⟨R, hr⟩ := trace_representation g
  refine ⟨R, ?_, fun X hx => (hr X).trans (hg ⟨X,hx⟩)⟩
  rw [posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  let X := vecMulVec x (star x)
  have hx : X.PosSemidef := posSemidef_vecMulVec_self_star x
  have he : (R * X).trace = star x ⬝ᵥ (R *ᵥ x) := by
    unfold X
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [← he, Complex.nonneg_iff]
  constructor
  · change 0 ≤ rp R X
    rw [hr]
    exact hpos X (hx.add hx.conjTranspose)
  · have hskew : Complex.I • X + (Complex.I • X)ᴴ = 0 := by
      rw [conjTranspose_smul, hx.isHermitian.eq, Complex.star_def, Complex.conj_I,
        neg_smul, add_neg_cancel]
    have hs : g (Complex.I • X) = 0 := by
      apply le_antisymm
      · apply neg_nonneg.mp
        rw [← map_neg]
        apply hpos
        change (- (Complex.I • X) + (- (Complex.I • X))ᴴ).PosSemidef
        rw [conjTranspose_neg, ← neg_add, hskew, neg_zero]
        exact PosSemidef.zero
      · exact hpos _ (show (Complex.I • X + (Complex.I • X)ᴴ).PosSemidef by
          rw [hskew]; exact PosSemidef.zero)
    rw [← hr, rp, Matrix.mul_smul, trace_smul] at hs
    simpa [eq_comm] using hs

lemma trace_psd_mul {A B : Mat n} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [hU, star_eq_conjTranspose, trace_mul_cycle, trace_mul_cycle]
  exact (hb.mul_mul_conjTranspose_same U).trace_nonneg

lemma trace_re_eq {A B : Mat n} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (rp A B : ℂ) = (A * B).trace :=
  Complex.ext rfl (Complex.nonneg_iff.mp (trace_psd_mul ha hb)).2

lemma trace_re_zero {A : Mat n} (ha : A.PosSemidef) (h : A.trace.re = 0) :
    A = 0 := by
  apply ha.trace_eq_zero_iff.mp
  exact Complex.ext h (Complex.nonneg_iff.mp ha.trace_nonneg).2.symm

section
omit [Fintype n]

lemma choose_blocks (X : Mat (n ⊕ n)) :
    ∃ A B C D : Mat n, X = fromBlocks A B C D :=
  ⟨_, _, _, _, (fromBlocks_toBlocks X).symm⟩

lemma psd_corner_left {A B C D : Mat n}
    (h : (fromBlocks A B C D).PosSemidef) : A.PosSemidef :=
  h.submatrix Sum.inl

lemma psd_corner_right {A B C D : Mat n}
    (h : (fromBlocks A B C D).PosSemidef) : D.PosSemidef :=
  h.submatrix Sum.inr

lemma psd_corner_adj {A B C D : Mat n}
    (h : (fromBlocks A B C D).PosSemidef) : C = Bᴴ := by
  have hh := h.isHermitian.eq
  rw [fromBlocks_conjTranspose, fromBlocks_inj] at hh
  exact hh.2.2.1.symm

end

omit [Fintype n] in
lemma psd_swap_neg [Finite n] {P Q J : Mat n}
    (h : (fromBlocks P (-J)ᴴ (-J) Q).PosSemidef) :
    (fromBlocks Q J Jᴴ P).PosSemidef := by
  classical
  let := Fintype.ofFinite n
  have h' := h.mul_mul_conjTranspose_same
    (fromBlocks (0 : Mat n) (1 : Mat n) (-1 : Mat n) (0 : Mat n))
  simpa [fromBlocks_multiply, fromBlocks_conjTranspose] using h'


end Phase

end

end Papers.quantum_learning_and_measurement
