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

public import Papers.HeineShephard.Five.FaceCodes
public import Papers.HeineShephard.Five.Substitutions
public import Papers.HeineShephard.Five.BoundedTests

/-!
# Size of the actual rows produced by face enumeration

The computation removes repeated differences. This allows counting
distinct rows inside a single lattice box. For every sample we control
both projected and ambient volumes in the same bit budget.
-/

namespace Papers.HeineShephard

@[expose] public section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials BodySupport

namespace GridAlgorithm

variable {d : ℕ}

open Approximation.Program

variable {s n : ℕ}

theorem face_bounds (C : FaceCode d) (hc : C ∈ faceList d s) :
    C.rows.length ≤ (2 * (2 * gridRadius d s) + 1)^d ∧
    ∀ x ∈ C.rows, ∃ v : LatticeBox d (2 * gridRadius d s), latticePoint v = latticeCast d x := by
  obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hc
  let L := zonotope d s
  have hh : V.Sublist L :=
    List.mem_sublists.mp (List.mem_filter.mp (List.mem_dedup.mp hV)).1
  let W := (differences V L).dedup
  have hb (x : Fin d → ℤ) (hx : x ∈ W) :
      ∃ v : LatticeBox d (2 * gridRadius d s), latticePoint v = latticeCast d x := by
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hx)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    refine ⟨fun i => ⟨y i - z i, ?_⟩, rfl⟩
    have hu := abs_le.mp (zonotope_bound (hh.subset hy) i)
    have hv := abs_le.mp (zonotope_bound hz i)
    constructor <;> omega
  refine ⟨?_, hb⟩
  choose v hv using fun i : Fin W.length => hb (W.get i) (List.get_mem W i)
  have hi : Function.Injective v := by
    intro i j he
    have hu := hv i
    rw [he, hv] at hu
    apply (show W.Nodup from List.nodup_dedup _).get_inj_iff.mp
    ext a
    have := congrFun hu.symm a
    simpa using this
  change W.length ≤ _
  simpa only [Fintype.card_fin, lattice_card] using Fintype.card_le_of_injective v hi

theorem sample_bound (z : Sample (n + (arrays d s).length) d) :
    BoundedHull (sampleBody d s z : Set (Space d)) (2 ^ (d + gridBits d s)) := by
  let y (i : Fin (arrays d s).length) := z.val (Fin.natAdd n i)
  have hz := z.property
  rw [Fin.sum_univ_add] at hz
  refine (BoundedHull.weighted (testBody d s) (testBody_bound (d := d) (s := s)) y).mono ?_
  rw [pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans
    (hz.trans (Nat.lt_two_pow_self (n := d)).le))

theorem FaceCode.bounds {Q : Fan d} (C : FaceCode d) {F : Q.Face}
    (hc : C.Represents F) {b : ℕ} {P : Body d} {L : Points d} (ht : Q.IsTest P)
    (hb : BoundedHull (P : Set (Space d)) (2 ^ b)) (hL : (P : Set (Space d)) = intHull L) :
    Small (2 ^ volumeBits d b) (integerVolume L) ∧ Small (2 ^ volumeBits d b) (C.mass L) ∧
      ∃ v : LatticeBox d (2 ^ b), latticePoint v = latticeCast d (C.piece L) := by
  have hnL : L ≠ [] := by
    have hh := P.nonempty
    rw [hL] at hh
    intro he
    simp [he, intHull] at hh
  have hn := selection_nonempty hc.2.1 hL ht
  have he := selected_hull hc.2.1 hL ht
  have hj : C.chart.dim ≤ d := by
    have hp := F.j_pos
    rw [← hc.1, FaceCode.j] at hp
    omega
  have hv := hb.exposed F.normal
  have hx := hv.image C.chart.proj.toLinearMap (fun i => ⟨C.chart.axis i, fun _ => rfl⟩)
  obtain ⟨q, hq, hq'⟩ := hb.volume_bits P.nonempty (le_refl d)
  obtain ⟨r, hr, hr'⟩ := hx.volume_bits ((exposed_nonempty P F.normal).image _) hj
  have h₁ : integerVolume L = q := by
    apply Rat.cast_injective (α := ℝ)
    rw [integerVolume_correct hnL, ← hq, hL]
    rfl
  have h₂ : C.mass L = r := by
    apply Rat.cast_injective (α := ℝ)
    rw [FaceCode.mass, Chart.content_correct _ hn, he]
    exact hr
  refine ⟨h₁.symm ▸ hq', h₂.symm ▸ hr', ?_⟩
  have hm : C.piece L ∈ select C.rows L := by
    unfold FaceCode.piece
    change select C.rows L ≠ [] at hn
    cases hv' : select C.rows L with
    | nil => exact False.elim (hn hv')
    | cons => simp
  have hp := ((mem_selection hc.2.1 hL ht _).mp hm).2
  exact mem_lattice_box ⟨_, rfl⟩ (hv.bound _ hp)

theorem sample_bounds (hd : 0 < d) (hs : 0 < s) (C : FaceCode d) {F : (gridFan d hs).Face}
    (hc : C.Represents F) (z : Sample (n + (arrays d s).length) d) :
    let b := d + gridBits d s
    let L := samplePoints d s z
    Small (2 ^ volumeBits d b) (integerVolume L) ∧ Small (2 ^ volumeBits d b) (C.mass L) ∧
      ∃ v : LatticeBox d (2 ^ b), latticePoint v = latticeCast d (C.piece L) := by
  exact C.bounds hc (sampleBody_test hd hs z) (sample_bound z) (sampleBody_eq z)

end GridAlgorithm

end Comparison

end

end Papers.HeineShephard
