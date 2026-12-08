/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativePerron
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Order.Lattice

public section

/-! # Positive Perron lengths from the primitive matrix hypotheses

We construct a positive left eigenvector for the native incidence matrix.
Maximizing a minimum coordinate ratio over the standard simplex
gives a positive eigenvector of the transpose incidence matrix. Primitivity
and integrality force its eigenvalue to be at least one. The Pisot root
condition then identifies that eigenvalue with the specified real root.
-/

noncomputable section
open scoped BigOperators Matrix

namespace Papers.pisot.Pisot.CycleComparison

variable {ι : Type*} [Fintype ι]

private theorem mulVec_pos_of_pos_entries (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 < B i j)
    (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) (hpos : ∃ j, 0 < x j) (i : ι) :
    0 < B.mulVec x i := by
  obtain ⟨j, hj⟩ := hpos
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hB i k).le (hx k))
    ⟨j, Finset.mem_univ j, mul_pos (hB i j) hj⟩

private theorem continuous_mulVec_coord (A : Matrix ι ι ℝ) (i : ι) :
    Continuous (fun x : ι → ℝ ↦ A.mulVec x i) :=
  continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- A real matrix with a strictly positive power has a strictly positive
eigenvector. The construction uses the power to send every simplex point
to a vector whose coordinates can serve as denominators. -/
theorem exists_pos_eigenvector_of_positive_power [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (m : ℕ)
    (hB : ∀ i j, 0 < (A ^ m) i j) :
    ∃ (r : ℝ) (y : ι → ℝ), (∀ i, 0 < y i) ∧ A.mulVec y = r • y := by
  classical
  let B := A ^ m
  let ratio (x : ι → ℝ) (i : ι) := A.mulVec (B.mulVec x) i / B.mulVec x i
  let f (x : ι → ℝ) := Finset.univ.inf' Finset.univ_nonempty (ratio x)
  let S : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  have hcompact : IsCompact S := by
    have heq : S = Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) := by
      ext x
      simp [S, Convexity.StdSimplex.range_toFun_comp_weights]
    rw [heq]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
  have hne : S.Nonempty := by
    refine ⟨Pi.single (Classical.arbitrary ι) 1, ?_, ?_⟩
    · intro i
      simp [Pi.single_apply]
      split <;> norm_num
    · simp
  have hbpos (x : ι → ℝ) (hx : x ∈ S) (i : ι) : 0 < B.mulVec x i := by
    apply mulVec_pos_of_pos_entries B hB x hx.1 _ i
    by_contra! hn
    have hzero := Finset.sum_eq_zero (s := Finset.univ)
      (fun j _ ↦ le_antisymm (hn j) (hx.1 j))
    exact zero_ne_one (hzero.symm.trans hx.2)
  have hcont : ContinuousOn f S := by
    apply ContinuousOn.finset_inf'_apply
    intro i _
    exact ((continuous_mulVec_coord A i).comp (continuous_pi (continuous_mulVec_coord
        B))).continuousOn.div
      (continuous_mulVec_coord B i).continuousOn (fun x hx ↦ (hbpos x hx i).ne')
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn hne hcont
  let y := B.mulVec x
  let r := f x
  have hy (i : ι) : 0 < y i := hbpos x hx i
  refine ⟨r, y, hy, ?_⟩
  have hle (i : ι) : r * y i ≤ A.mulVec y i :=
    (le_div_iff₀ (hy i)).mp (Finset.inf'_le (ratio x) (Finset.mem_univ i))
  by_contra he
  let w := A.mulVec y - r • y
  have hw (i : ι) : 0 ≤ w i := sub_nonneg.mpr (hle i)
  have hwpos : ∃ j, 0 < w j := by
    by_contra! hn
    apply he
    funext j
    exact sub_eq_zero.mp (le_antisymm (hn j) (hw j))
  have hcomm : B * A = A * B := (pow_succ A m).symm.trans (pow_succ' A m)
  have hdiff : B.mulVec w = A.mulVec (B.mulVec y) - r • B.mulVec y := by
    rw [show w = A.mulVec y - r • y from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec y B A, Matrix.mulVec_mulVec y A B, hcomm]
  have hstrict (i : ι) : r * B.mulVec y i < A.mulVec (B.mulVec y) i := by
    have h := mulVec_pos_of_pos_entries B hB w hw hwpos i
    rw [hdiff] at h
    exact sub_pos.mp h
  let c := (∑ i, y i)⁻¹
  have hsum : 0 < ∑ i, y i := Finset.sum_pos (fun i _ ↦ hy i) Finset.univ_nonempty
  have hc : 0 < c := inv_pos.mpr hsum
  have hcy : c • y ∈ S := by
    refine ⟨fun i ↦ mul_nonneg hc.le (hy i).le, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum.ne'
  have hbetter : r < f (c • y) := by
    change r < Finset.univ.inf' Finset.univ_nonempty (ratio (c • y))
    rw [Finset.lt_inf'_iff]
    intro i _
    apply (lt_div_iff₀ (hbpos _ hcy i)).mpr
    simpa only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm r c] using
      (mul_lt_mul_of_pos_left (hstrict i) hc)
  exact (not_lt_of_ge (hmax hcy)) hbetter


end Papers.pisot.Pisot.CycleComparison

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- A primitive native incidence matrix has a positive length row at the
specified Pisot root. -/
theorem exists_native_perron_length (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hPisot : IsIrreduciblePisot σ β) :
    ∃ ℓ : Letter → ℝ, IsPerronLength σ β ℓ := by
  let M := (incidence σ).map (Int.castRingHom ℝ)
  let A := M.transpose
  obtain ⟨m, hm, hpow⟩ := hprim
  have hB (i j : Letter) : (1 : ℝ) ≤ (A ^ m) i j := by
    change 1 ≤ (M.transpose ^ m) i j
    rw [← Matrix.transpose_pow, Matrix.transpose_apply]
    change 1 ≤ (((incidence σ).map (Int.castRingHom ℝ)) ^ m) j i
    rw [← Matrix.map_pow, Matrix.map_apply]
    change (1 : ℝ) ≤ (((incidence σ ^ m) j i : ℤ) : ℝ)
    exact_mod_cast (show (1 : ℤ) ≤ (incidence σ ^ m) j i by have := hpow j i; omega)
  obtain ⟨r, y, hy, he⟩ := CycleComparison.exists_pos_eigenvector_of_positive_power A m
    (fun i j ↦ zero_lt_one.trans_le (hB i j))
  have hA (i j : Letter) : 0 ≤ A i j := by
    change 0 ≤ (incidence σ j i : ℝ)
    rw [incidence_eq_count]
    positivity
  have hr : 0 ≤ r := by
    have h : 0 ≤ A.mulVec y 0 := by
      change 0 ≤ ∑ i, A (0 : Letter) i * y i
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA 0 i) (hy i).le
    rw [he] at h
    exact nonneg_of_mul_nonneg_left h (hy 0)
  have hpow_y (n : ℕ) : (A ^ n).mulVec y = r ^ n • y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, he,
        smul_smul, pow_succ]
  have hyr : y 0 ≤ r ^ m * y 0 := by
    calc
      y 0 = 1 * y 0 := (one_mul _).symm
      _ ≤ (A ^ m) 0 0 * y 0 := mul_le_mul_of_nonneg_right (hB 0 0) (hy 0).le
      _ ≤ (A ^ m).mulVec y 0 := Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (zero_le_one.trans (hB 0 i)) (hy i).le) (Finset.mem_univ 0)
      _ = _ := congrFun (hpow_y m) 0
  have hr1 : 1 ≤ r := by
    have h1 : 1 ≤ r ^ m := (mul_le_mul_iff_left₀ (hy 0)).mp (by simpa using hyr)
    by_contra! h
    exact (pow_lt_one₀ hr h hm.ne').not_ge h1
  have hchar : A.charpoly = (rationalCharpoly σ).map (algebraMap ℚ ℝ) := by
    change M.transpose.charpoly = _
    rw [Matrix.charpoly_transpose, rationalCharpoly, ← Matrix.charpoly_map]
    apply congrArg Matrix.charpoly
    ext i j
    simp [M]
  have heigen : Module.End.HasEigenvalue A.mulVecLin r := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := y)
    exact ⟨Module.End.mem_eigenspace_iff.mpr he, fun hz ↦ (hy 0).ne' (congrFun hz 0)⟩
  have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.mulVecLin r).mp heigen
  rw [Matrix.charpoly_mulVecLin, hchar] at hroot
  have hreal : Polynomial.aeval r (rationalCharpoly σ) = 0 :=
    (Polynomial.eval_map_algebraMap (rationalCharpoly σ) r) ▸ hroot
  have hc : Polynomial.aeval (r : ℂ) (rationalCharpoly σ) = 0 :=
    (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) r _).trans
      ((congrArg (IsScalarTower.toAlgHom ℚ ℝ ℂ) hreal).trans (map_zero _))
  have hrβ : r = β := by
    by_contra h
    have hne : (r : ℂ) ≠ (β : ℂ) := by exact_mod_cast h
    have hlt := (hPisot.2.2.2 (r : ℂ) hc hne).2
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, not_lt_of_ge hr1] at hlt
  refine ⟨y, hy, fun j ↦ ?_⟩
  simpa [A, M, Matrix.mulVec, dotProduct, mul_comm, hrβ] using congrFun he j


end Papers.pisot.Pisot.Native
