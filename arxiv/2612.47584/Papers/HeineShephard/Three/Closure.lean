/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Three.Zonotope

/-!
# Compactness for a fixed number of generators

Absorb each column sum into its segment, leaving coefficients in the unit
interval. The area of the total sum bounds every pairwise determinant.
In coordinates taken from a pair with largest absolute determinant, all first
coordinates are bounded by one and all second coordinates by twice the total
area. This gives a compact set of witnesses even when a column vanishes or
every segment lies on one line.
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory Filter Topology
namespace Papers.HeineShephard.Planar

namespace SegmentDirections

open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarCorner

variable {n d : ℕ} {B : Mat n}

theorem generator_entry (u : Fin (d + 1) → Point) (k l : Fin (d + 1)) :
    mixedMatrix (segmentBody ∘ u) k l = |determinant (u k) (u l)| / 2 := by
  rw [mixedMatrix_apply, Function.comp_apply, Function.comp_apply]
  linarith only [mixedArea_segments (u k) (u l)]

private theorem generator_smul (u : Fin (d + 1) → Point) (c : Vec (d + 1)) (hc : ∀ k, 0 ≤ c k)
    (k l : Fin (d + 1)) :
    mixedMatrix (segmentBody ∘ fun i => c i • u i) k l =
      c k * mixedMatrix (segmentBody ∘ u) k l * c l := by
  rw [generator_entry, generator_entry]
  have h : determinant (c k • u k) (c l • u l) = c k * determinant (u k) (u l) * c l := by
    simp only [determinant, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h, abs_mul, abs_mul, abs_of_nonneg (hc k), abs_of_nonneg (hc l)]
  ring

private theorem normalize (h : SegmentDirections B d) :
    ∃ (u : Fin (d + 1) → Point) (X : Fin n → Vec (d + 1)),
      (∀ i j, 0 ≤ X i j ∧ X i j ≤ 1) ∧
      (∀ k l, |determinant (u k) (u l)| ≤ 2 * ∑ i, ∑ j, B i j) ∧
      B = gram (mixedMatrix (segmentBody ∘ u)) X := by
  obtain ⟨v, V, hv, hB⟩ := h
  let c (k : Fin (d + 1)) := ∑ i, V i k
  let X (i : Fin n) (k : Fin (d + 1)) := V i k / c k
  have hc (k) : 0 ≤ c k := sum_nonneg fun i _ => hv i k
  have hle (i k) : V i k ≤ c k := single_le_sum (f := fun j => V j k)
    (fun j _ => hv j k) (mem_univ i)
  have he (i k) : X i k * c k = V i k := by
    rcases (hc k).eq_or_lt with hz | hp
    · rw [← hz, mul_zero, le_antisymm ((hle i k).trans_eq hz.symm) (hv i k)]
    · exact div_mul_cancel₀ _ hp.ne'
  refine ⟨fun k => c k • v k, X, fun i k => ⟨div_nonneg (hv i k) (hc k), ?_⟩, ?_, ?_⟩
  · rcases (hc k).eq_or_lt with hz | hp
    · simp [X, ← hz]
    · exact (div_le_one hp).mpr (hle i k)
  · intro k l
    let D := mixedMatrix (segmentBody ∘ v)
    have hd (a b) : 0 ≤ D a b := by
      rw [show D a b = _ from generator_entry v a b]
      positivity
    have entry (i j) : V i k * D k l * V j l ≤ B i j := by
      erw [hB, gram_apply, pairing_sum]
      have hterm (a b) : 0 ≤ V i a * D a b * V j b :=
        mul_nonneg (mul_nonneg (hv i a) (hd a b)) (hv j b)
      exact (single_le_sum (f := fun b => V i k * D k b * V j b)
        (fun b _ => hterm k b) (mem_univ l)).trans
        (single_le_sum (f := fun a => ∑ b, V i a * D a b * V j b)
          (fun a _ => sum_nonneg fun b _ => hterm a b) (mem_univ k))
    have ht := sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => entry i j
    simp only [← mul_sum, ← sum_mul] at ht
    have hbound : c k * D k l * c l ≤ ∑ i, ∑ j, B i j := ht
    have hscale := generator_smul v c hc k l
    rw [generator_entry] at hscale
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (hscale.trans_le hbound) |>.trans_eq
      (mul_comm _ _)
  · ext i j
    erw [hB, gram_apply, gram_apply, pairing_sum, pairing_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [generator_smul v c hc]
    calc
      _ = X i k * c k * mixedMatrix (segmentBody ∘ v) k l * (X j l * c l) := by rw [he, he]
      _ = _ := by ring

private theorem rescale (v : Fin (d + 1) → Point) {M : ℝ}
    (hv : ∀ i j, |determinant (v i) (v j)| ≤ M) :
    ∃ u : Fin (d + 1) → Point, (∀ i, |(u i).1| ≤ 1 ∧ |(u i).2| ≤ M) ∧
      mixedMatrix (segmentBody ∘ u) = mixedMatrix (segmentBody ∘ v) := by
  let D (i j : Fin (d + 1)) := determinant (v i) (v j)
  obtain ⟨⟨p, q⟩, _, hmax⟩ := univ.exists_max_image (fun z : Fin (d + 1) × Fin (d + 1) =>
    |D z.1 z.2|) univ_nonempty
  have h (i j) : |D i j| ≤ |D p q| := hmax (i, j) (mem_univ _)
  by_cases hz : D p q = 0
  · have hM : 0 ≤ M := (abs_nonneg _).trans (hv p q)
    refine ⟨fun _ => 0, fun _ => ?_, ?_⟩
    · simp [hM]
    · ext i j
      have hd : |determinant (v i) (v j)| = 0 :=
        le_antisymm (by simpa only [hz, abs_zero] using h i j) (abs_nonneg _)
      rw [generator_entry, generator_entry, hd]
      simp [determinant]
  · refine ⟨fun i => (D i q / D p q, D p i), fun i => ⟨?_, hv p i⟩, ?_⟩
    · change |D i q / D p q| ≤ 1
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hz)).mpr (h i q)
    · ext i j
      rw [generator_entry, generator_entry]
      congr 2
      have hd : D i q * D p j - D p i * D j q = D i j * D p q := by
        unfold D determinant
        ring
      change D i q / D p q * D p j - D p i * (D j q / D p q) = D i j
      field_simp
      linarith only [hd]

/-- The area of the total sum bounds a compact set of witnesses. -/
private theorem compact_cover (n : ℕ) (M : ℝ) :
    ∃ S : Set (Mat n), IsCompact S ∧ (∀ A ∈ S, SegmentDirections A d) ∧
      ∀ A : Mat n, SegmentDirections A d → 2 * ∑ i, ∑ j, A i j ≤ M → A ∈ S := by
  let U := Set.Icc (fun _ : Fin (d + 1) => (-1, -M) : Fin (d + 1) → Point) (fun _ => (1, M))
  let V := Set.Icc (0 : Fin n → Vec (d + 1)) (fun _ _ => 1)
  let F (z : (Fin (d + 1) → Point) × (Fin n → Vec (d + 1))) :=
    gram (mixedMatrix (segmentBody ∘ z.1)) z.2
  have hc : Continuous F := by
    refine continuous_matrix fun i j => ?_
    simp only [F, gram_apply, pairing_sum, generator_entry, determinant]
    fun_prop
  refine ⟨F '' (U ×ˢ V), (isCompact_Icc.prod isCompact_Icc).image hc, ?_, ?_⟩
  · rintro _ ⟨⟨u, X⟩, h, rfl⟩
    exact ⟨u, Matrix.of X, fun i j => h.2.1 i j, rfl⟩
  · intro A hA hM
    obtain ⟨v, X, hx, hv, he⟩ := hA.normalize
    obtain ⟨u, hu, hd⟩ := rescale v (fun i j => (hv i j).trans hM)
    refine ⟨(u, X), ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · exact ⟨(abs_le.mp (hu i).1).1, (abs_le.mp (hu i).2).1⟩
    · exact ⟨(abs_le.mp (hu i).1).2, (abs_le.mp (hu i).2).2⟩
    · exact fun i j => (hx i j).1
    · exact fun i j => (hx i j).2
    · change gram (mixedMatrix (segmentBody ∘ u)) X = A
      rw [hd, he]

/-- Passing to the limit preserves the bound on common directions. -/
theorem of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {A : α → Mat n}
    (hlim : Tendsto A l (𝓝 B)) (ha : ∀ᶠ x in l, SegmentDirections (A x) d) :
    SegmentDirections B d := by
  let total (D : Mat n) := 2 * ∑ i, ∑ j, D i j
  have hc : Continuous total := by unfold total; fun_prop
  obtain ⟨S, hS, hdir, hmem⟩ := compact_cover (d := d) n (total B + 1)
  refine hdir B (hS.isClosed.mem_of_tendsto hlim ?_)
  have ht := (hc.continuousAt.tendsto.comp hlim).eventually
    (gt_mem_nhds (lt_add_one (total B)))
  filter_upwards [ha, ht] with x hx hxt
  exact hmem _ hx (le_of_lt hxt)

end SegmentDirections

theorem FourDirections.of_tendsto {n : ℕ} {B : Mat n} {α : Type*} {l : Filter α} [l.NeBot]
    {A : α → Mat n} (hlim : Tendsto A l (𝓝 B)) (ha : ∀ᶠ x in l, FourDirections (A x)) :
    FourDirections B :=
  SegmentDirections.of_tendsto hlim ha

end Papers.HeineShephard.Planar

end

end
