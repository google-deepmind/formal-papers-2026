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

public import Papers.arxiv_2611_05981.GraphDensity

/-!
# Upper bounds under successive limits
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter
open scoped Topology

variable {A B : Type} {l : Filter A} {r : Filter B} {f g : A → ℝ} {a b : ℝ}

/-- Eventual upper bounds valid even for sequences without a limit. -/
@[expose] def UpperLimit (l : Filter A) (f : A → ℝ) (a : ℝ) :=
  ∀ c : ℝ, a < c → ∀ᶠ i in l, f i < c

namespace UpperLimit

theorem of_tendsto (h : Tendsto f l (𝓝 a)) : UpperLimit l f a :=
  (tendsto_order.mp h).2

theorem max_tendsto (h : UpperLimit l f a) :
    Tendsto (fun i ↦ max (f i) a) l (𝓝 a) := by
  refine tendsto_order.mpr ⟨fun c hc ↦ Eventually.of_forall fun i ↦
    hc.trans_le (le_max_right _ _), fun c hc ↦ ?_⟩
  exact (h c hc).mono fun _ he ↦ max_lt he hc

theorem of_le (h : UpperLimit l g a) (he : f ≤ᶠ[l] g) : UpperLimit l f a := by
  intro c hc
  filter_upwards [h c hc, he] with i h₁ h₂ using h₂.trans_lt h₁

theorem of_le_of_tendsto (h : Tendsto g l (𝓝 a)) (he : ∀ i, f i ≤ g i) :
    UpperLimit l f a := (of_tendsto h).of_le (Eventually.of_forall he)

theorem mono (h : UpperLimit l f a) (hab : a ≤ b) : UpperLimit l f b :=
  fun c hc ↦ h c (hab.trans_lt hc)

theorem const (l : Filter A) (a : ℝ) : UpperLimit l (fun _ ↦ a) a :=
  of_tendsto tendsto_const_nhds

theorem comp (h : UpperLimit l f a) {u : B → A} (hu : Tendsto u r l) :
    UpperLimit r (fun i ↦ f (u i)) a := fun c hc ↦ hu.eventually (h c hc)

theorem add (h : UpperLimit l f a) (hg : UpperLimit l g b) :
    UpperLimit l (fun i ↦ f i + g i) (a + b) :=
  of_le_of_tendsto (h.max_tendsto.add hg.max_tendsto) fun _ ↦
    add_le_add (le_max_left _ _) (le_max_left _ _)

theorem mul (h : UpperLimit l f a) (hg : Tendsto g l (𝓝 b)) (hp : ∀ i, 0 ≤ g i) :
    UpperLimit l (fun i ↦ g i * f i) (b * a) :=
  of_le_of_tendsto (hg.mul h.max_tendsto) fun i ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (hp i)

theorem scale (h : UpperLimit l f a) (hb : 0 ≤ b) : UpperLimit l (fun i ↦ b * f i) (b * a) :=
  h.mul tendsto_const_nhds (fun _ ↦ hb)

theorem sum {J : Type} {u : J → A → ℝ} {v : J → ℝ} (s : Finset J)
    (h : ∀ j ∈ s, UpperLimit l (u j) (v j)) :
    UpperLimit l (fun i ↦ ∑ j ∈ s, u j i) (∑ j ∈ s, v j) :=
  of_le_of_tendsto (tendsto_finsetSum s fun j hj ↦ (h j hj).max_tendsto)
    fun _ ↦ sum_le_sum fun _ _ ↦ le_max_left _ _

theorem close [r.NeBot] {u : B → ℝ} (hu : Tendsto u r (𝓝 a))
    (h : ∀ᶠ j in r, UpperLimit l f (u j)) : UpperLimit l f a := by
  intro c hc
  obtain ⟨j, h₁, h₂⟩ := (h.and (hu.eventually (gt_mem_nhds hc))).exists
  exact h₁ c h₂

theorem zero (h : UpperLimit l f 0) (hp : ∀ i, 0 ≤ f i) : Tendsto f l (𝓝 0) :=
  tendsto_order.mpr ⟨fun _ hc ↦ Eventually.of_forall fun i ↦ hc.trans_le (hp i), h⟩

theorem bounded (ha : ∀ i, f i ≤ a) : UpperLimit l f (limsup f l) :=
  fun _ hc ↦ eventually_lt_of_limsup_lt hc
    (isBoundedUnder_of_eventually_le (Eventually.of_forall ha))

theorem limsup_le [l.NeBot] (h : UpperLimit l f a) (hp : ∀ i, b ≤ f i) : limsup f l ≤ a := by
  apply le_of_forall_gt
  intro c hc
  obtain ⟨x, hx, hy⟩ := exists_between hc
  exact lt_of_le_of_lt (limsup_le_of_le (isCoboundedUnder_le_of_le l hp)
    ((h x hx).mono fun _ hh ↦ hh.le)) hy

end UpperLimit

end

end

end Papers.arxiv_2611_05981.GraphLaw
