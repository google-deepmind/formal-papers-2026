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

public import Papers.arxiv_2611_05981.SoftFieldPolygon
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Equivalence of the two test orders in the soft-field comparison
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Filter
open scoped Topology

variable {L R : Law} {β β' C : ℝ} {f ψ : ℝ → ℝ}

/-- The posterior order defined using continuous concave observables on [0,1]. -/
@[expose] def PosteriorOrder (L R : Law) :=
  ∀ ψ, Utility ψ → L.pair (score ψ) ≤ R.pair (score ψ)

private theorem pair_limit {I : Type} {l : Filter I} {g : I → ℝ → ℝ}
    (h : Regular L) (hg : ∀ i z, g i z ∈ Set.Icc 0 (cosh z * C))
    (hf : ∀ z, ∀ᶠ i in l, g i z = f z) :
    Tendsto (fun i ↦ L.pair (g i)) l (𝓝 (L.pair f)) := by
  unfold Law.pair
  refine tendsto_tsum_of_dominated_convergence (h.cosh.mul_right C) (fun x ↦ ?_)
    (Eventually.of_forall fun i x ↦ ?_)
  · exact tendsto_const_nhds.congr' ((hf (L.value x)).mono fun _ he ↦
      congrArg (L.mass x * ·) he.symm)
  rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg _) (hg i _).1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg i _).2 (h.nonneg _)

theorem Precedes.posterior (h : Precedes L R) (hl : Regular L) (hr : Regular R) :
    PosteriorOrder L R := by
  intro ψ hψ
  obtain ⟨C, _, hC⟩ := hψ.bound
  let g (n : ℕ) (z : ℝ) := min (score ψ z) n
  have hg (n : ℕ) (z : ℝ) : g n z ∈ Set.Icc 0 (cosh z * C) :=
    ⟨(hψ.clip (Nat.cast_nonneg n)).nonneg z,
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hC z) (cosh_pos _).le)⟩
  have hf (z : ℝ) : ∀ᶠ n : ℕ in atTop, g n z = score ψ z :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (score ψ z)).mono fun _ he ↦ min_eq_left he
  exact le_of_tendsto_of_tendsto' (pair_limit hl hg hf) (pair_limit hr hg hf)
    fun n ↦ h _ (hψ.clip (Nat.cast_nonneg n))

private theorem polygon_limit (hf : Test f) (hC : ∀ z, f z ≤ C) :
    ∃ g : ℕ × Finset ℝ → ℝ → ℝ, (∀ i, Utility (g i)) ∧
      (∀ i z, score (g i) z ∈ Set.Icc 0 (cosh z * C)) ∧
      ∀ z, ∀ᶠ i in atTop, score (g i) z = f z := by
  classical
  choose g hg hb hl hu using
    fun i : ℕ × Finset ℝ ↦ hf.polygon hC i.1 i.2
  refine ⟨g, hg, fun i z ↦ ⟨mul_nonneg (cosh_pos _).le ((hg i).nonneg (Square.q_mem _)),
    mul_le_mul_of_nonneg_left (hb i _) (cosh_pos _).le⟩, fun z ↦ ?_⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 (tent_enough hf hC z)
  filter_upwards [eventually_ge_atTop (n, ({z} : Finset ℝ))] with i hi
  have hz : z ∈ i.2 := hi.2 (Finset.mem_singleton_self _)
  exact le_antisymm (hu i z hz) ((min_eq_right (hn i.1 hi.1)).symm.trans_le (hl i z))

theorem PosteriorOrder.precedes (h : PosteriorOrder L R) (hl : Regular L) (hr : Regular R) :
    Precedes L R := by
  classical
  intro f hf
  obtain ⟨_, hC⟩ := hf.bound
  obtain ⟨g, hg, hb, he⟩ := polygon_limit hf hC
  exact le_of_tendsto_of_tendsto'
    (pair_limit (g := fun i ↦ score (g i)) hl hb he)
    (pair_limit (g := fun i ↦ score (g i)) hr hb he)
    fun i ↦ h _ (hg i)

theorem PosteriorOrder.update_le (h : PosteriorOrder L R) (hl : Regular L) (hr : Regular R)
    (hb : 0 ≤ β) (he : β ≤ β') : PosteriorOrder (update β L) (update β' R) :=
  ((h.precedes hl hr).update_le hl hr hb he).posterior
    (update_regular hl hb) (update_regular hr (hb.trans he))

theorem PosteriorOrder.contraction (h : PosteriorOrder L R)
    (hl : Regular L) (hr : Regular R) (hb : 0 ≤ β) :
    0 ≤ (update β R).h - (update β L).h ∧
    (update β R).h - (update β L).h ≤ β * exp R.h * (R.h - L.h) :=
  (h.precedes hl hr).contraction hl hr hb

theorem posterior_depth (γ : ℝ) {r s : ℕ} (hrs : r ≤ s) :
    PosteriorOrder (fields γ r) (fields γ s) :=
  (fields_depth γ hrs).posterior (fields_regular _ _) (fields_regular _ _)

theorem posterior_parameter {γ γ' : ℝ} (h : γ ≤ γ') (r : ℕ) :
    PosteriorOrder (fields γ' r) (fields γ r) :=
  (fields_parameter h r).posterior (fields_regular _ _) (fields_regular _ _)

end

end

end Papers.arxiv_2611_05981.SoftField
