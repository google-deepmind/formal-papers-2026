/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.FrustumFaces
public import Papers.arxiv_2612_40165.ConeSeven.Seven

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The first ray and every attainable multiple on it

The horizontal directions contribute the six-cube counts on each layer.
Each of the `t+1` gaps occurs at two layers. Counts are obtained by summing
the exact incident-direction formula, without using the cone theorem.
-/

open Set Cubical.ConeSeven
open PolytopeGeometry
open PolytopeGeometry.BoxFaces

noncomputable section

namespace Cubical.ConeSeven.Frusta

variable {t : ℕ}

/-- The gaps immediately above or below a layer, when present. -/
def gaps (r : Layer t) : Finset (Gap t) :=
  Finset.univ.filter fun i => r = i.castSucc ∨ r = i.succ

/-- Encode directions within one layer. -/
def horizontal (t : ℕ) : Finset (Fin 6) ↪ Finset (Dir t) where
  toFun A := (∅ : Finset (Gap t)).disjSum A
  inj' := fun _ _ h => by simpa only [Finset.toRight_disjSum] using congrArg Finset.toRight h

/-- Encode a gap together with directions parallel to its bounding layers. -/
def crossing (t : ℕ) : Gap t × Finset (Fin 6) ↪ Finset (Dir t) where
  toFun x := ({x.1} : Finset (Gap t)).disjSum x.2
  inj' := by
    intro x y he
    exact Prod.ext (by simpa using congrArg Finset.toLeft he)
      (by simpa using congrArg Finset.toRight he)

/-- Candidate direction sets for faces through a corner in layer `r`. -/
def possible (r : Layer t) (k : ℕ) : Finset (Finset (Dir t)) :=
  ((Finset.univ.powersetCard k).map (horizontal t)) ∪
    (((gaps r).product (Finset.univ.powersetCard (k - 1))).map (crossing t))

theorem card_possible (r : Layer t) (k : ℕ) :
    (possible r k).card = Nat.choose 6 k + (gaps r).card * Nat.choose 6 (k - 1) := by
  unfold possible
  rw [Finset.card_union_of_disjoint]
  · simp [Finset.card_product]
  · apply Finset.disjoint_left.mpr
    intro A h1 h2
    obtain ⟨B, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨⟨j, C⟩, _, he⟩ := Finset.mem_map.mp h2
    change ({j} : Finset (Gap t)).disjSum C = (∅ : Finset (Gap t)).disjSum B at he
    have hbad := congrArg Finset.toLeft he
    rw [Finset.toLeft_disjSum, Finset.toLeft_disjSum] at hbad
    exact (Finset.singleton_nonempty j).ne_empty hbad

private theorem proper_of_horizontal {z : Fin 7 → ℝ} {s : Corner} {A : Finset (Fin 6)}
    (ha : A ≠ Finset.univ) (h : ∀ x : Label t, x ∈ winners point z → x.2 ∈ box s A) :
    winners (point (t := t)) z ≠ Set.univ := by
  intro hall
  obtain ⟨i, _, hi⟩ := Finset.exists_of_ssubset ((Finset.subset_univ A).ssubset_of_ne ha)
  have he := h (0, fun j => !s j) (hall.symm.subset (Set.mem_univ _)) i hi
  simp at he

/-- At each corner every incident edge or square is horizontal, or crosses
one of the one or two gaps incident with the layer. -/
theorem directions_eq (r : Layer t) (s : Corner) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2) :
    directions ((stack t).lab (code t)) (code t (r, s)) k = possible r k := by
  ext B
  rw [mem_directions, Configuration.realized_iff, possible, Finset.mem_union]
  have hsmall (A : Finset (Fin 6)) (h : A.card ≤ k) : A ≠ Finset.univ := by
    rintro rfl
    simp at h
    omega
  constructor
  · rintro ⟨hcard, z, hz, he⟩
    have hm := he.symm.subset (mem_box _ _)
    obtain ⟨x, hx, hx'⟩ := hm
    have hxr := (code t).injective hx'
    subst x
    change code t '' winners point z = _ at he
    change (r, s) ∈ winners point z at hx
    rcases classified z hz with ⟨j, u, A, ha⟩ | ⟨i, u, A, _, ha⟩
    · rw [ha, image_level] at he
      have hb := free_eq_of_box_eq he
      have hc : A.card = k := by simpa using (congrArg Finset.card hb).trans hcard
      exact Or.inl (Finset.mem_map.mpr ⟨A, by simp [hc], hb⟩)
    · rw [ha, image_pair] at he
      rw [ha] at hx
      have hb := free_eq_of_box_eq he
      have hc : 1 + A.card = k := by simpa using (congrArg Finset.card hb).trans hcard
      have hg : i ∈ gaps r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩
      exact Or.inr (Finset.mem_map.mpr
        ⟨(i, A), Finset.mem_product.mpr ⟨hg, by simp; omega⟩, hb⟩)
  · rintro (hb | hb)
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hb
      have hc := (Finset.mem_powersetCard.mp hA).2
      have hn := hsmall A hc.le
      obtain ⟨z, he⟩ := expose_level r s A hn
      refine ⟨by simp [horizontal, hc], z,
        proper_of_horizontal hn (fun x hx => (he.subset hx).2), ?_⟩
      exact (congrArg (Set.image (code t)) he).trans (image_level r s A)
    · obtain ⟨⟨i, A⟩, hA, rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨hi, ha⟩ := Finset.mem_product.mp hA
      have hc : A.card = k - 1 := (Finset.mem_powersetCard.mp ha).2
      have hn := hsmall A (by omega)
      obtain ⟨z, he⟩ := expose_pair i s A hn
      have hmem : (r, s) ∈ winners point z := he.symm.subset
        ⟨(Finset.mem_filter.mp hi).2, mem_box _ _⟩
      have him := (congrArg (Set.image (code t)) he).trans (image_pair i s A)
      have hbox := him.subset (Set.mem_image_of_mem _ hmem)
      have hkcard : (({i} : Finset (Gap t)).disjSum A).card = k := by
        rw [Finset.card_disjSum, Finset.card_singleton]
        omega
      refine ⟨hkcard, z, ?_, him.trans (box_eq_of_mem hbox).symm⟩
      exact proper_of_horizontal hn (fun x hx => (he.subset hx).2)

/-- Each gap has two distinct endpoints. -/
theorem sum_gaps (t : ℕ) : ∑ r : Layer t, (gaps r).card = (t + 1) * 2 := by
  have he (r : Layer t) : (gaps r).card = ∑ i : Gap t,
      if r = i.castSucc ∨ r = i.succ then 1 else 0 := by
    rw [Finset.sum_boole]
    rfl
  have hp (i : Gap t) : (∑ r : Layer t, if r = i.castSucc ∨ r = i.succ then 1 else 0) = 2 := by
    have hx : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
    have hf : Finset.univ.filter (fun r : Layer t => r = i.castSucc ∨ r = i.succ) =
        {i.castSucc, i.succ} := by ext r; simp
    rw [Finset.sum_boole, hf]
    simp [hx]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp [hp, Gap]

theorem count_incidence (t : ℕ) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2) :
    faceNumber (stack t).poly k * 2 ^ k =
      ((t + 2) * Nat.choose 6 k + (t + 1) * 2 * Nat.choose 6 (k - 1)) * 64 := by
  have he := (stack t).incidence (code t) (boundary t) (by rw [dimension]; decide)
    (k := k) (by rw [dimension]; omega)
  rw [← he, Fintype.sum_prod_type]
  simp_rw [directions_eq _ _ hk hk', card_possible]
  have hc : Fintype.card Corner = 64 := by simp [Corner, Bits]
  simp only [Finset.sum_const, Finset.card_univ, hc, smul_eq_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, sum_gaps]
  simp [Layer, mul_comm 64]

theorem edges (t : ℕ) : faceNumber (stack t).poly 1 = 448 + 256 * t := by
  have he := count_incidence t (by decide : 1 ≤ 1) (by decide)
  norm_num [Nat.choose] at he
  omega

theorem squares (t : ℕ) : faceNumber (stack t).poly 2 = 672 + 432 * t := by
  have he := count_incidence t (by decide : 1 ≤ 2) (by decide)
  norm_num [Nat.choose] at he
  omega

/-- The actual vector of the configuration with `t + 2` layers. -/
theorem vector (t : ℕ) : gSeven (stack t).poly = ((64 : ℝ) * t) • axis 0 := by
  ext i
  fin_cases i <;> simp [vertices, edges, squares, axis_apply] <;> ring

/-- All the listed lattice points of the first ray occur. -/
theorem first_axis_point (t : ℕ) : ((64 : ℝ) * t) • axis 0 ∈ cubicalGeneratorsSeven :=
  ⟨7, (stack t).poly, cubical t, dimension t, vector t⟩

/-- In particular the first unit vector belongs to the closed cone. -/
theorem first_axis : axis 0 ∈ cubicalConeSeven :=
  axis_mem_of_multiple (by norm_num : (0 : ℝ) < 64 * (1 : ℕ)) (first_axis_point 1)

end Cubical.ConeSeven.Frusta

end
end Papers.arxiv_2612_40165
