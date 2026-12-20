module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PlantedRecSymmetry

/-!
# Counting independent descendant assignments under the new clauses
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Finset Ordinary TreeUpdate

/-- An observed tree consists of its formula and the bits on its depth boundary.
Every compatible satisfying assignment appears once in the finite fiber. -/
structure Pinned where
  /-- The countable set of observations. -/
  Sample : Type
  [count : Countable Sample]
  [space : MeasurableSpace Sample]
  [singleton : MeasurableSingletonClass Sample]
  /-- Satisfying assignments agreeing with the boundary. -/
  Config : Sample → Type
  [finite : ∀ t, Fintype (Config t)]
  /-- Root bit of the specified assignment. -/
  bit : ∀ t, Config t → Bool
  /-- Probability of one under the uniform law on this fiber. -/
  read : Sample → BitProb
  exact_count : ∀ t b, (∑ x : Config t, if bit t x = b then (1 : ℝ) else 0) =
    (Fintype.card (Config t) : ℝ) * signed (read t) b

attribute [instance] Pinned.count Pinned.space Pinned.singleton Pinned.finite

namespace Pinned

variable {d N n : ℕ}

/-- Number of compatible assignments. -/
@[expose] def total (T : Pinned) (t : T.Sample) : ℝ := Fintype.card (T.Config t)

theorem posterior_exact (T : Pinned) (t : T.Sample) (ht : Nonempty (T.Config t)) :
    (T.read t : ℝ) = (∑ x : T.Config t, if T.bit t x then (1 : ℝ) else 0) / T.total t := by
  have hp : 0 < T.total t := Nat.cast_pos.mpr Fintype.card_pos
  rw [T.exact_count t true, signed, ite_eq_left rfl]
  exact (mul_div_cancel_left₀ _ hp.ne').symm

/-- Values of the descendant roots under one assignment in every subtree. -/
@[expose] def bits (T : Pinned) (x : Fin n → T.Sample) (a : ∀ i, T.Config (x i)) :
    Assignment n := fun i ↦ T.bit (x i) (a i)

theorem project_count (T : Pinned) (x : Fin n → T.Sample) (v : Assignment n) :
    (∑ a : ∀ i, T.Config (x i), if T.bits x a = v then (1 : ℝ) else 0) =
      (∏ i, T.total (x i)) * ∏ i, signed (T.read (x i)) (v i) := by
  rw [← prod_mul_distrib]
  have h (i : Fin n) : T.total (x i) * signed (T.read (x i)) (v i) =
      ∑ y, if T.bit (x i) y = v i then (1 : ℝ) else 0 := (T.exact_count _ _).symm
  simp only [h]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [prod_boole]
  simp [bits, funext_iff]

open scoped Classical in
/-- For fixed root value, all tuples of descendant assignments satisfying the star. -/
@[expose] def extension (T : Pinned) (z : Star T.Sample d N) (b : Bool) :=
  Finset.univ.filter fun a : ∀ i, T.Config (z.1 i) ↦ accepts z.2 b (T.bits z.1 a)

theorem extension_card (T : Pinned) (z : Star T.Sample d N) (b : Bool) :
    ((T.extension z b).card : ℝ) =
      (∏ i, T.total (z.1 i)) * side (fun x ↦ (T.read x : ℝ)) b z := by
  classical
  let p := fun i ↦ bern (T.read (z.1 i)) (T.read (z.1 i)).property
  have he : (CoreLaw.draw p).pr (accepts z.2 b) =
      side (fun x ↦ (T.read x : ℝ)) b z := pr_accepts p b z.2
  rw [← he, CoreLaw.Dist.pr, mul_sum]
  have hx (v : Assignment (N * d)) :
      (∏ i, T.total (z.1 i)) * (CoreLaw.draw p).wt v =
        ∑ a : ∀ i, T.Config (z.1 i), if T.bits z.1 a = v then (1 : ℝ) else 0 :=
    (T.project_count z.1 v).symm
  simp only [hx]
  rw [sum_comm]
  simp [extension]

/-- Attach a root and a tuple of compatible descendant assignments. -/
abbrev Joint (T : Pinned) (z : Star T.Sample d N) := Σ b : Bool, ↥(T.extension z b)

theorem joint_count (T : Pinned) (z : Star T.Sample d N) :
    (Fintype.card (T.Joint z) : ℝ) =
      (∏ i, T.total (z.1 i)) * mass (fun x ↦ (T.read x : ℝ)) z := by
  rw [Fintype.card_sigma, Fintype.sum_bool, Fintype.card_coe, Fintype.card_coe, Nat.cast_add,
    T.extension_card, T.extension_card, ← mul_add, add_comm]
  rfl

theorem joint_bit (T : Pinned) (z : Star T.Sample d N) (b : Bool) :
    (∑ a : T.Joint z, if a.1 = b then (1 : ℝ) else 0) =
      (Fintype.card (T.Joint z) : ℝ) * signed (ratio (fun x ↦ (T.read x : ℝ)) z) b := by
  have ht (j : Fin N) (i : Fin d) :
      table (fun x ↦ (T.read x : ℝ)) z j i ∈ Set.Icc (0 : ℝ) 1 := (T.read _).property
  rw [T.joint_count, mul_assoc, mass, Weak.ratio, clamp_mem (posterior_bounds _ ht),
    weight_eq _ ht, Fintype.sum_sigma]
  cases b <;> simp [T.extension_card, side]

end Pinned

/-- A pinned depth-zero variable. -/
@[expose] def leaf : Pinned where
  Sample := Bool
  Config := fun _ ↦ Unit
  bit := fun b _ ↦ b
  read := fun b ↦ if b then 1 else 0
  exact_count := by intro t b; cases t <;> cases b <;> simp [TreeUpdate.signed]

/-- The transcript at a new variable, given the observation type below it. -/
@[expose] def layer (T : Pinned) (d : ℕ) : Pinned where
  Sample := Σ N, Star T.Sample d N
  singleton := by
    refine ⟨fun x ↦ MeasurableSpace.measurableSet_iInf.mpr fun n ↦ ?_⟩
    exact (Set.to_countable (Sigma.mk n ⁻¹' {x})).measurableSet
  Config z := T.Joint z.2
  bit _ a := a.1
  read z := Weak.ratio (fun t ↦ T.read t) z.2
  exact_count z b := T.joint_bit z.2 b

/-- Complete depth-`r` observations, with their satisfying assignment fibers. -/
@[expose] def tree (d : ℕ) : ℕ → Pinned
  | 0 => leaf
  | r + 1 => layer (tree d r) d

end

end

end Papers.arxiv_2611_05981.PlantedRec
