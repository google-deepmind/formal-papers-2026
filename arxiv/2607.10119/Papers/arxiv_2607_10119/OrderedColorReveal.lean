module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.Coloring
import Mathlib.Logic.Equiv.Fintype

/-!
# The ordered color reveal at the WSK endpoint

At time `q - 2`, the ordered color prefix determines the revealed classes. Its two
unrevealed colors form a uniform pair, and the posterior is the WSK color-pair update.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability.PMF
open scoped BigOperators ENNReal

variable {V C : Type*} {G : SimpleGraph V} [Fintype C] [DecidableEq C]

private def permuteColorPair (p : Equiv.Perm C) (S : WSKColorPair C) : WSKColorPair C :=
  ⟨S.val.map p.toEmbedding, by simp [S.property]⟩

private theorem uniform_permuteColorPair [Fintype (WSKColorPair C)] [Nonempty (WSKColorPair C)]
    (initial : WSKColorPair C) :
    (uniformOfFintype (Equiv.Perm C)).map (fun p ↦ permuteColorPair p initial) =
      uniformOfFintype (WSKColorPair C) := by
  classical
  let U := uniformOfFintype (Equiv.Perm C)
  let μ := U.map (fun p ↦ permuteColorPair p initial)
  have hsame (S T : WSKColorPair C) : μ S = μ T := by
    obtain ⟨e, he⟩ :=
      Equiv.Perm.exists_map_finset_eq S.val T.val (S.property.trans T.property.symm)
    have hiff (p : Equiv.Perm C) :
        T = permuteColorPair (Equiv.mulLeft e p) initial ↔ S = permuteColorPair p initial := by
      rw [← Subtype.val_inj, ← Subtype.val_inj, ← he]
      change S.val.map e.toEmbedding = initial.val.map (Equiv.mulLeft e p).toEmbedding ↔
        S.val = initial.val.map p.toEmbedding
      rw [← show (p.toEmbedding.trans e.toEmbedding) = (Equiv.mulLeft e p).toEmbedding from rfl,
        ← Finset.map_map]
      exact (Finset.map_injective e.toEmbedding).eq_iff
    calc
      μ S = (U.map (fun p ↦ permuteColorPair (Equiv.mulLeft e p) initial)) T := by
        simp only [μ, PMF.map_apply]
        apply tsum_congr
        intro p
        by_cases h : S = permuteColorPair p initial
        · simp only [h, (hiff p).mpr h, ite_true]
        · simp only [h, (hiff p).not.mpr h, ite_false]
      _ = μ T := by
        change (U.map ((fun p ↦ permuteColorPair p initial) ∘ Equiv.mulLeft e)) T = μ T
        rw [← PMF.map_comp, show U.map (Equiv.mulLeft e) = U from uniformOfFintype_map_equiv _]
  ext S
  change μ S = uniformOfFintype (WSKColorPair C) S
  rw [uniformOfFintype_apply]
  have hsum : ∑ T, μ T = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  simp only [fun T ↦ hsame T S, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card (WSKColorPair C) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hfinite := ENNReal.natCast_ne_top (Fintype.card (WSKColorPair C))
  exact (ENNReal.mul_right_inj hcard hfinite).mp
    (hsum.trans (ENNReal.mul_inv_cancel hcard hfinite).symm)

/-- The first `q - 2` entries in the randomly permuted color order. -/
@[expose] def orderedColorRevealPrefix
    (order : Fin (Fintype.card C) ≃ C) (p : Equiv.Perm C) : Fin (Fintype.card C - 2) → C :=
  fun i ↦ p (order ⟨i, i.isLt.trans_le (Nat.sub_le _ _)⟩)

/-- The observed classes indexed by their positions in the prefix. -/
def orderedColorRevealClass (order : Fin (Fintype.card C) ≃ C) (p : Equiv.Perm C)
    (σ : G.Coloring C) (i : Fin (Fintype.card C - 2)) : Set V :=
  colorReveal (Finset.univ.image (orderedColorRevealPrefix order p)) σ
    ⟨orderedColorRevealPrefix order p i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- At a fixed ordered prefix, equality of the observed classes is equivalently equality
of the class data indexed by the set of colors in the prefix. -/
theorem orderedColorRevealPrefix_classes_eq_iff (order : Fin (Fintype.card C) ≃ C)
    (p : Equiv.Perm C) (σ τ : G.Coloring C) :
    orderedColorRevealClass order p τ = orderedColorRevealClass order p σ ↔
      colorReveal (Finset.univ.image (orderedColorRevealPrefix order p)) τ =
        colorReveal (Finset.univ.image (orderedColorRevealPrefix order p)) σ := by
  constructor
  · intro h
    funext c
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp c.property
    have hc : c = ⟨orderedColorRevealPrefix order p i,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ := Subtype.ext hi.symm
    rw [hc]
    exact congrFun h i
  · intro h
    funext i
    exact congrFun h _

private def lastColorPair (hq : 2 ≤ Fintype.card C) (order : Fin (Fintype.card C) ≃ C) :
    WSKColorPair C :=
  ⟨{order ⟨Fintype.card C - 2, by omega⟩, order ⟨Fintype.card C - 1, by omega⟩},
    Finset.card_pair (fun h ↦ by
      have he : Fintype.card C - 2 = Fintype.card C - 1 := congrArg Fin.val (order.injective h)
      omega)⟩

private theorem image_orderedColorRevealPrefix (hq : 2 ≤ Fintype.card C)
    (order : Fin (Fintype.card C) ≃ C) (p : Equiv.Perm C) :
    Finset.univ.image (orderedColorRevealPrefix order p) =
      (permuteColorPair p (lastColorPair hq order)).valᶜ := by
  ext c
  obtain ⟨j, rfl⟩ := (order.trans p).surjective c
  change p (order j) ∈ _ ↔ p (order j) ∈ _
  simp only [Finset.mem_image, Finset.mem_univ, true_and, orderedColorRevealPrefix,
    p.injective.eq_iff, order.injective.eq_iff, permuteColorPair, lastColorPair, Finset.map_insert,
    Finset.map_singleton, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩ (h | h)
    · have he : i.val = Fintype.card C - 2 := congrArg Fin.val h
      omega
    · have he : i.val = Fintype.card C - 1 := congrArg Fin.val h
      omega
  · intro hn
    have hj : j.val < Fintype.card C - 2 := by
      by_contra! h
      apply hn
      have hj := j.isLt
      rcases (show j.val = Fintype.card C - 2 ∨ j.val = Fintype.card C - 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    exact ⟨⟨j, hj⟩, rfl⟩

variable [Fintype V]

/-- Sample the ordered prefix and resample uniformly from its revealed color classes. -/
noncomputable def orderedColorwiseDownUpKernel
    (order : Fin (Fintype.card C) ≃ C) (σ : G.Coloring C) : PMF (G.Coloring C) :=
  (uniformOfFintype (Equiv.Perm C)).bind fun p ↦
    colorRevealKernel σ (Finset.univ.image (orderedColorRevealPrefix order p))

/-- Lemma 3.2. The ordered colorwise down–up step at `q - 2` is WSK. -/
theorem orderedColorwiseDownUpKernel_eq_wskKernel (hq : 2 ≤ Fintype.card C)
    (order : Fin (Fintype.card C) ≃ C) (σ : G.Coloring C) :
    orderedColorwiseDownUpKernel order σ = wskKernel hq σ := by
  let : Fintype (WSKColorPair C) := Fintype.ofFinite _
  let : Nonempty (WSKColorPair C) := ⟨lastColorPair hq order⟩
  have hkernel : (uniformOfFintype (WSKColorPair C)).bind (wskColorPairKernel σ) =
      wskKernel hq σ := by
    ext τ
    simp only [PMF.bind_apply, wskKernel_apply, uniformOfFintype_apply, Nat.card_eq_fintype_card]
  unfold orderedColorwiseDownUpKernel
  rw [← hkernel, ← uniform_permuteColorPair (lastColorPair hq order), PMF.bind_map]
  congr 1
  funext p
  rw [image_orderedColorRevealPrefix]
  exact colorRevealKernel_compl_eq σ (permuteColorPair p (lastColorPair hq order))

end

end Papers.arxiv_2607_10119
