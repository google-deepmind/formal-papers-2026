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

public import Papers.arxiv_2611_05981.PlantedRecAtoms

/-!
# Rewriting planted densities as uniform spins and satisfying signs
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Ordinary TreeUpdate Comparison

/-- Number of sign patterns consistent with any given assignment on a clause. -/
@[expose] def patterns (d : ℕ) := (2 : ℝ) ^ (d + 1) - 1

theorem patterns_pos (d : ℕ) : 0 < patterns d :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero d))

open scoped Classical in
theorem patterns_card {d : ℕ} (b : Bool) (x : Assignment d) :
    (Fintype.card {s : Signs d // saves s b x} : ℝ) = patterns d := by
  classical
  have he : (fun s : Signs d ↦ saves s b x) = fun s ↦ s ≠ (b, x) := by
    funext s
    simp [saves, Prod.ext_iff, ne_eq, eq_comm (a := x)]
  have ht : (Fintype.card {s : Signs d // saves s b x} : ℝ) =
      ((Finset.univ.erase (b, x)).card : ℝ) := by
    rw [Fintype.card_subtype]
    have ha : Finset.univ.filter (fun s ↦ saves s b x) = Finset.univ.erase (b, x) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact congrFun he s |>.to_iff
    rw [ha]
  rw [ht, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have h : 1 ≤ Fintype.card (Signs d) := Fintype.card_pos
  rw [Nat.cast_sub h]
  simp [patterns, Signs, pow_succ, mul_comm]

/-- A fair root spin, the planted Poisson degree, and the mass of one allowed
sign pattern at every incident clause. -/
@[expose] def localMass (d : ℕ) (L : ℝ) (N : ℕ) :=
  1 / 2 * pois (patterns d * L) N * (patterns d)⁻¹ ^ N

theorem local_nonneg (d : ℕ) {L : ℝ} (hl : 0 ≤ L) (N : ℕ) : 0 ≤ localMass d L N :=
  mul_nonneg (mul_nonneg (by norm_num) (pois_nonneg (mul_nonneg (patterns_pos d).le hl) _))
    (pow_nonneg (inv_nonneg.mpr (patterns_pos d).le) _)

theorem local_degree {d N : ℕ} (L : ℝ) (s : Fin N → Signs d) :
    pois (rate d L) N * (exp L / 2) * (iid (literals d) N).wt s = localMass d L N := by
  have he : (Fintype.card (Signs d) : ℝ) = (2 : ℝ) ^ (d + 1) := by
    simp [Signs, pow_succ, mul_comm]
  rw [signs_uniform, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, he, localMass,
    pois, pois, show -(patterns d * L) = -(rate d L) + L by unfold patterns rate; ring,
    exp_add, rate, mul_pow, mul_pow]
  have hp := (patterns_pos d).ne'
  rw [inv_pow]
  field_simp

namespace Pinned

variable (T : Pinned) (μ : ProbabilityMeasure T.Sample) {d N : ℕ} {L : ℝ}

theorem local_atoms (hl : 0 ≤ L) (z : Star T.Sample d N) :
    atom (T.liftLaw μ d hl) (T.grow z) =
      localMass d L N * mass (fun x ↦ (T.read x : ℝ)) z * ∏ i, atom μ (z.1 i) := by
  rw [T.atom_lift μ hl z, ← local_degree L z.2, Weak.likelihood]
  have he : mass value (T.summarize z) = mass (fun x ↦ (T.read x : ℝ)) z := rfl
  rw [he]
  ring

theorem joint_atoms {p : T.Sample → ℝ} (ha : ∀ t, atom μ t = p t * T.total t)
    (hl : 0 ≤ L) (z : Star T.Sample d N) :
    atom (T.liftLaw μ d hl) (T.grow z) =
      localMass d L N * (∏ i, p (z.1 i)) * (layer T d).total (T.grow z) := by
  have he : (layer T d).total (T.grow z) =
      (∏ i, T.total (z.1 i)) * mass (fun x ↦ (T.read x : ℝ)) z := T.joint_count z
  rw [T.local_atoms μ hl z, he]
  simp only [ha, Finset.prod_mul_distrib]
  ring

end Pinned

end

end

end Papers.arxiv_2611_05981.PlantedRec
