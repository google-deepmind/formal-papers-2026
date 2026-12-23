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

public import Papers.arxiv_2611_05981.PlantedRecDegree

/-!
# The joint planted tree law and its conditional probabilities
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

/-- The law of a planted observation, together with the joint point probability
of the observation and any one compatible planted assignment. -/
structure Process (T : Pinned) where
  /-- Law of the tree formula together with the boundary spins. -/
  law : ProbabilityMeasure T.Sample
  /-- Probability of any one complete realization with this observation. -/
  joint : T.Sample → ℝ
  nonneg : ∀ t, 0 ≤ joint t
  atoms : ∀ t, atom law t = joint t * T.total t

namespace Process

variable {T : Pinned} (P : Process T)

/-- Joint mass on the disjoint union of the assignment fibers. -/
@[expose] def full (a : Σ t, T.Config t) := P.joint a.1

theorem sum_atoms : HasSum (atom P.law) 1 := by
  have he := integral_countable (μ := (P.law : Measure T.Sample))
    (integrable_const (1 : ℝ))
  have ht : ∑' t, atom P.law t = 1 := by simpa [atom] using he.symm
  have hs : Summable (atom P.law) := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at ht
    exact zero_ne_one ht
  exact ht ▸ hs.hasSum

theorem fiber_sum (t : T.Sample) :
    HasSum (fun x : T.Config t ↦ P.full ⟨t, x⟩) (atom P.law t) := by
  have he : atom P.law t = ∑ _ : T.Config t, P.joint t := by
    simp [P.atoms, Pinned.total, mul_comm]
  rw [he]
  exact hasSum_fintype _

theorem total_full : HasSum P.full 1 := by
  refine P.sum_atoms.sigma_of_hasSum P.fiber_sum
    ((summable_sigma_of_nonneg (fun a ↦ P.nonneg a.1)).mpr
      ⟨fun t ↦ (P.fiber_sum t).summable, ?_⟩)
  have he (t : T.Sample) : (∑' _ : T.Config t, P.joint t) = atom P.law t :=
    (P.fiber_sum t).tsum_eq
  simpa only [he] using P.sum_atoms.summable

theorem has_solution {t : T.Sample} (h : 0 < atom P.law t) : Nonempty (T.Config t) := by
  by_contra he
  have hf : Fintype.card (T.Config t) = 0 := by
    have : IsEmpty (T.Config t) := not_nonempty_iff.mp he
    exact Fintype.card_eq_zero
  simp [P.atoms, Pinned.total, hf] at h

theorem conditional (t : T.Sample) (h : 0 < atom P.law t) :
    (T.read t : ℝ) =
      (∑ x : T.Config t, if T.bit t x then P.full ⟨t, x⟩ else 0) / atom P.law t := by
  have he : (∑ x : T.Config t, if T.bit t x then P.full ⟨t, x⟩ else 0) =
      P.joint t * ∑ x : T.Config t, if T.bit t x = true then (1 : ℝ) else 0 := by
    simp only [Finset.mul_sum, full, mul_ite, mul_one, mul_zero]
  rw [he, T.exact_count, ← mul_assoc, ← show atom P.law t =
    P.joint t * Fintype.card (T.Config t) from P.atoms t, mul_div_cancel_left₀ _ h.ne']
  rfl

/-- Attach a Poisson list of clauses to independent subtrees, with a fair
planted spin and independent uniform satisfying sign patterns. -/
@[expose] def extend (d : ℕ) {L : ℝ} (hl : 0 ≤ L) : Process (layer T d) where
  law := T.liftLaw P.law d hl
  joint z := localMass d L z.1 * ∏ i, P.joint (z.2.1 i)
  nonneg _ := mul_nonneg (local_nonneg _ hl _) (Finset.prod_nonneg fun _ _ ↦ P.nonneg _)
  atoms z := T.joint_atoms P.law P.atoms hl z.2

theorem joint_step (d : ℕ) {L : ℝ} (hl : 0 ≤ L) {N : ℕ} (z : Star T.Sample d N)
    (a : T.Joint z) :
    (P.extend d hl).full ⟨T.grow z, a⟩ =
      localMass d L N * ∏ i, P.full ⟨z.1 i, a.2.val i⟩ := rfl

/-- Law of the boundary-conditioned root marginal. -/
@[expose] def rootLaw := T.observed P.law

theorem step (d : ℕ) {L : ℝ} (hl : 0 ≤ L) :
    (P.extend d hl).rootLaw = planted P.rootLaw d hl := T.observed_lift P.law d hl

end Process

end

end

end Papers.arxiv_2611_05981.PlantedRec
