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

public import Papers.HeineShephard.Five.RationalFaces
public import Papers.HeineShephard.Five.Retained

/-!
# The finite system in §5.3

The only variables besides the coefficients are point coordinates,
normals, widths and support values. The equations involving a test
polytope are linear, with its projected face volumes and supporting
points fixed in advance. The products of unknowns occur in the
support constraints of `RetainedData`.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport CoeffSpace

variable {n m d s : ℕ} {Q : Fan d}

/-- Integer substitutions with total weight at most the degree. -/
abbrev Sample (n d : ℕ) := {z : Fin n → ℕ // (∑ i, z i) ≤ d}

instance (n d : ℕ) : Fintype (Sample n d) :=
  Set.Finite.fintype ((Set.finite_range (fun z : Fin n → Fin (d + 1) => fun i => (z i).val)).subset
    (show {z : Fin n → ℕ | (∑ i, z i) ≤ d} ⊆ _ from fun z hz =>
      ⟨fun i => ⟨z i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := z)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hz)⟩, rfl⟩))

/-- The constants occurring in the equation at one substitution. -/
structure TestData (Q : Fan d) where
  /-- Ambient volume. -/
  volume : ℚ
  /-- Face volumes in the chosen coordinate units. -/
  face : Q.Face → ℚ
  /-- A single linear piece of the support function on each cone. -/
  point : Q.Face → Space d
  /-- These linear forms have rational coefficients. -/
  rational : ∀ F, RationalVector (point F)

/-- A rational linear equation in the coefficients, normals and support values. -/
def TestData.equation (T : TestData Q) (x : Fin n → ℕ) (c : Coefficients n d)
    (A : Atoms Q n) (H : Fin n → Slot Q n → ℝ) : Prop :=
  evaluate c (fun i => (x i : ℝ)) - (T.volume : ℝ) =
    ∑ F : Q.Face, ∑ α : MultiIndex n (F.j - 1),
      weight (fun i => (x i : ℝ)) α * (T.face F : ℝ) *
        ∑ j, ((∑ i, (x i : ℝ) * H i ⟨F, α, j⟩) - A F α j (T.point F))

/-- A volume, projected face volumes and linear support pieces of one test. -/
def TestData.Represents (T : TestData Q) (P : Body d) : Prop :=
  bodyVolume P = (T.volume : ℝ) ∧ (∀ F, F.faceVolume P = T.face F) ∧
    ∀ F, ∀ u ∈ F.cone, support P u = u (T.point F)

theorem TestData.Represents.equation_iff {P : Body d} {T : TestData Q}
    (ht : T.Represents P) (x : Fin n → ℕ) (c : Coefficients n d)
    (v : Fin n → Label Q n → Space d) (A : Atoms Q n) (w : Fin n → Fin d → ℝ)
    (H : Fin n → Slot Q n → ℝ) (hd : RetainedData v A w H) (hA : InCones Q A) :
    T.equation x c A H ↔ Matches (fun i => retained (v i)) c A (fun i => (x i : ℝ)) P := by
  obtain ⟨hq, hr, hs⟩ := ht
  unfold TestData.equation Matches comparisonSum
  rw [hq]
  apply iff_of_eq
  congr 1
  refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun α _ => ?_
  rw [hr]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [supportGap, support_weighted _ (fun i => Nat.cast_nonneg (x i)), hs _ _ (hA F α j)]
  exact congrArg (· - A F α j (T.point F)) (Finset.sum_congr rfl fun i _ =>
    congrArg ((x i : ℝ) * ·) (hd.support_eq i ⟨F, α, j⟩).symm)

theorem exists_test_data {P : Body d} (ht : Q.IsTest P)
    (h : RationalHull (P : Set (Space d))) : ∃ T : TestData Q, T.Represents P := by
  obtain ⟨q, hq⟩ := h.rational_volume P.nonempty
  choose r hr using fun F : Q.Face => rational_face_volume F h
  choose p hp hs using fun F : Q.Face => rational_piece F ht h
  exact ⟨⟨q, r, p, hp⟩, hq, hr, hs⟩

/-- The data of a rational test can be chosen independently of all the unknowns. -/
theorem test_data {P : Body d} (ht : Q.IsTest P) (h : RationalHull (P : Set (Space d))) :
    ∃ T : TestData Q, ∀ {n : ℕ} (x : Fin n → ℕ) (c : Coefficients n d)
      (v : Fin n → Label Q n → Space d) (A : Atoms Q n) (w : Fin n → Fin d → ℝ)
      (H : Fin n → Slot Q n → ℝ), RetainedData v A w H → InCones Q A →
        (T.equation x c A H ↔
          Matches (fun i => retained (v i)) c A (fun i => (x i : ℝ)) P) := by
  obtain ⟨T, hT⟩ := exists_test_data ht h
  exact ⟨T, fun {_} => hT.equation_iff⟩

/-- Feasibility of the finite equations and inequalities, with no quantification
over bodies, test polytopes or real weights. -/
def Feasible (C : Q.Face → ConeData d) (T : Sample (n + m) d → TestData Q)
    (c : Coefficients n d) : Prop :=
  InSimplex c ∧
    ∃ (v : Fin n → Label Q n → Space d) (A : Atoms Q n) (w : Fin n → Fin d → ℝ)
      (H : Fin n → Slot Q n → ℝ), RetainedData v A w H ∧
        (∀ F α j, (C F).accepts (A F α j)) ∧
          ∀ z, (T z).equation (fun i => z.val (Fin.castAdd m i)) c A H

/-- The retained points and the integer substitutions suffice even before
changing coordinates and choosing rational representatives. -/
theorem retained_criterion {hs : 0 < s} {B : Fin m → Body d}
    (hB : Spanning (gridFan d hs) B) (c : Coefficients n d) :
    c ∈ level n d hs ↔ InSimplex c ∧
      ∃ (v : Fin n → Label (gridFan d hs) n → Space d) (A : Atoms (gridFan d hs) n)
        (w : Fin n → Fin d → ℝ) (H : Fin n → Slot (gridFan d hs) n → ℝ),
        RetainedData v A w H ∧ InCones (gridFan d hs) A ∧ ∀ z : Sample (n + m) d,
          Matches (fun i => retained (v i)) c A (fun i => (z.val (Fin.castAdd m i) : ℝ))
            (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ))) := by
  constructor
  · rintro ⟨K, h⟩
    obtain ⟨v, A, w, H, _, hv, hA, he⟩ := h.retain
    refine ⟨h.simplex, v, A, w, H, hv, hA, fun z => ?_⟩
    exact he _ (fun _ => Nat.cast_nonneg _) _ (Fan.IsTest.weighted hB.test
      (fun _ => Nat.cast_nonneg _))
  · rintro ⟨hc, v, A, w, H, hv, hA, he⟩
    exact ⟨fun i => retained (v i), hc, fun i => hv.zero i ▸ mem_retained (v i) none,
      hv.inner, (hB.hasComparison_iff _ _).mpr ⟨A, hA, fun z hz => he ⟨z, hz⟩⟩⟩

/-- A spanning family and the corresponding finite numerical data suffice
for the exact criterion. -/
theorem criterion_of_data {hs : 0 < s} {C : (gridFan d hs).Face → ConeData d}
    {T : Sample (n + m) d → TestData (gridFan d hs)}
    {B : Fin m → Body d} (hB : Spanning (gridFan d hs) B)
    (hC : ∀ F u, u ∈ F.cone ↔ (C F).accepts u)
    (hT : ∀ z, (T z).Represents (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ))))
    (c : Coefficients n d) : c ∈ level n d hs ↔ Feasible C T c := by
  rw [retained_criterion hB]
  constructor
  · rintro ⟨hc, v, A, w, H, hv, hA, he⟩
    exact ⟨hc, v, A, w, H, hv, fun F α j => (hC F _).mp (hA F α j),
      fun z => ((hT z).equation_iff _ c v A w H hv hA).mpr (he z)⟩
  · rintro ⟨hc, v, A, w, H, hv, ha, he⟩
    have hA : InCones _ A := fun F α j => (hC F _).mpr (ha F α j)
    exact ⟨hc, v, A, w, H, hv, hA, fun z => ((hT z).equation_iff _ c v A w H hv hA).mp (he z)⟩

/-- §5.3. One fixed list of rational constants works for every coefficient vector.
The test family has size at most the number of supporting halfspaces. -/
theorem finite_criterion (n : ℕ) (hd : 0 < d) {D : Rays d} (hs : 0 < s)
    (hD : Displays (gridFan d hs).body D.u) :
    ∃ (m : ℕ) (C : (gridFan d hs).Face → ConeData d)
      (T : Sample (n + m) d → TestData (gridFan d hs)), m ≤ D.count ∧
        ∀ c : Coefficients n d, c ∈ level n d hs ↔ Feasible C T c := by
  obtain ⟨m, B, hm, hr, hB⟩ := rational_tests hd hs hD
  choose C hC using rational_cone (rational_gridFan d hs)
  let y (z : Sample (n + m) d) (i : Fin m) : ℝ := z.val (Fin.natAdd n i)
  have hy (z : Sample (n + m) d) : RationalHull (weightedSum B (y z) : Set (Space d)) := by
    simpa only [Rat.cast_natCast, y] using RationalHull.weighted hr
      (fun i => (z.val (Fin.natAdd n i) : ℚ))
  choose T hT using fun z => exists_test_data
    (Fan.IsTest.weighted hB.test (show ∀ i, 0 ≤ y z i from fun _ => Nat.cast_nonneg _)) (hy z)
  exact ⟨m, C, T, hm, criterion_of_data hB hC hT⟩

end Papers.HeineShephard.Comparison

end
