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

public import Papers.HeineShephard.Forcing.ExtremeBars
public import Papers.HeineShephard.Forcing.Rectangles

/-!
# Counting the vertices in Proposition 6.1
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

variable {n : ℕ}

private def pattern (k : Bool × Fin n) (i : Fin n) : Bool :=
  if i < k.2 then k.1 else !k.1

private theorem pattern_injective : Function.Injective (pattern (n := n)) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ he
  have eq : b = c := by simpa [pattern] using congrFun he (max i j)
  subst c
  rcases lt_trichotomy i j with hij | hij | hij
  · have hi := congrFun he i
    cases b <;> simp [pattern, hij] at hi
  · exact congrArg (Prod.mk _) hij
  · have hj := congrFun he j
    cases b <;> simp [pattern, hij] at hj

private def tilted (w : Fin n → ℝ) (t : ℝ) (i : Fin n) : P2 :=
  w i • (locations n t i, 1)

private theorem separate {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (t : ℝ) (k : Bool × Fin n) :
    ∃ l : L2, ∀ i, if pattern k i then 0 < l (tilted w t i) else l (tilted w t i) < 0 := by
  let f := (t + (k.2.val : ℝ) - 1 / 2) • yAxis - xAxis
  have ef (i : Fin n) : f (tilted w t i) = w i * ((k.2.val : ℝ) - i.val - 1 / 2) := by
    rw [tilted, map_smul]
    rw [smul_eq_mul]
    congr 1
    simp [f, locations]
    ring
  refine ⟨if k.1 then f else -f, fun i => ?_⟩
  by_cases hi : i < k.2
  · have hi' : (i.val : ℝ) + 1 ≤ k.2.val := by exact_mod_cast hi
    have hf : 0 < f (tilted w t i) := by
      rw [ef]
      exact mul_pos (hw i) (by linarith)
    cases hb : k.1 <;> simp [pattern, hb, hi, hf]
  · have hi' : (k.2.val : ℝ) ≤ i.val := by exact_mod_cast le_of_not_gt hi
    have hf : f (tilted w t i) < 0 := by
      rw [ef]
      exact mul_neg_of_pos_of_neg (hw i) (by linarith)
    cases hb : k.1 <;> simp [pattern, hb, hi, hf]

private theorem oriented_cover {w : Fin n → ℝ} (hn : 0 < n) (hw : ∀ i, 0 < w i)
    (t : ℝ) {l : L2} (hl : l (1, 0) ≤ 0) :
    ∃ k : Bool × Fin n, ∀ i,
      if pattern k i then 0 ≤ l (tilted w t i) else l (tilted w t i) ≤ 0 := by
  classical
  let v (i : Fin n) := l (locations n t i, 1)
  have he (i : Fin n) : l (tilted w t i) = w i * v i := by
    rw [tilted, map_smul]
    rfl
  by_cases hex : ∃ i, v i ≤ 0
  · let S := Finset.univ.filter fun i => v i ≤ 0
    have hS : S.Nonempty := by simpa [S, Finset.Nonempty] using hex
    let j := S.min' hS
    have hj : v j ≤ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
    refine ⟨(true, j), fun i => ?_⟩
    by_cases hij : i < j
    · have hpos : 0 < v i := by
        by_contra! h
        exact hij.not_ge (S.min'_le i (by simp [S, h]))
      simpa [pattern, hij, he] using (mul_pos (hw i) hpos).le
    · have hle : (j.val : ℝ) ≤ i.val := by exact_mod_cast le_of_not_gt hij
      have dh : v i - v j = ((i.val : ℝ) - j.val) * l (1, 0) := by
        change l _ - l _ = _
        rw [← map_sub, ← smul_eq_mul, ← map_smul]
        congr 1
        ext <;> simp [locations]
      have hnon : v i ≤ 0 := by linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) hl]
      simpa [pattern, hij, he] using mul_nonpos_of_nonneg_of_nonpos (hw i).le hnon
  · push Not at hex
    refine ⟨(false, ⟨0, hn⟩), fun i => ?_⟩
    have hi : ¬ i < (⟨0, hn⟩ : Fin n) := by simp [Fin.lt_def]
    simpa [pattern, hi, he] using (mul_pos (hw i) (hex i)).le

private theorem cover_tilted {w : Fin n → ℝ} (hn : 0 < n) (hw : ∀ i, 0 < w i)
    (t : ℝ) (l : L2) :
    ∃ k : Bool × Fin n, ∀ i,
      if pattern k i then 0 ≤ l (tilted w t i) else l (tilted w t i) ≤ 0 := by
  rcases le_total (l (1, 0)) 0 with h | h
  · exact oriented_cover hn hw t h
  obtain ⟨⟨b, j⟩, hj⟩ := oriented_cover hn hw t (l := -l) (by simpa using h)
  refine ⟨(!b, j), fun i => ?_⟩
  specialize hj i
  cases b <;> by_cases hij : i < j <;> simpa [pattern, hij] using hj

/-- A planar polytope with exactly the prescribed number of vertices. -/
def Polygon (N : ℕ) (Z : K2) : Prop :=
  IsFiniteHull (Z : Set P2) ∧ ((Z : Set P2).extremePoints ℝ).ncard = N

/-- The two chains contribute n edges each, including when n = 2. -/
theorem polygon_zonogon {w : Fin n → ℝ} (hn : 0 < n) (hw : ∀ i, 0 < w i) (t : ℝ) :
    Polygon (2 * n) (zonogon w (locations n t)) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hv := Bars.count pattern_injective (separate hw t) (cover_tilted hn hw t)
  have he : zonogon w (locations n t) = ∑ i, bar (tilted w t i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tilted, bar_scale, abs_of_pos (hw i)]
  rw [he]
  simpa [Polygon] using hv

/-- The exceptional square has four distinct extreme points. -/
theorem square_vertices : Polygon 4 (rectangle 1) := by
  let e : Fin 2 → P2 := ![(1, 0), (0, 1)]
  have strict (s : Fin 2 → Bool) :
      ∃ l : L2, ∀ i, if s i then 0 < l (e i) else l (e i) < 0 := by
    refine ⟨(if s 0 then xAxis else -xAxis) + (if s 1 then yAxis else -yAxis), ?_⟩
    intro i
    fin_cases i <;> cases h : s 0 <;> cases g : s 1 <;> norm_num [e, h, g]
  have cover (l : L2) : ∃ s : Fin 2 → Bool, ∀ i,
      if s i then 0 ≤ l (e i) else l (e i) ≤ 0 := by
    refine ⟨fun i => decide (0 ≤ l (e i)), fun i => ?_⟩
    by_cases h : 0 ≤ l (e i)
    · simp [h]
    · simp [h, (lt_of_not_ge h).le]
  have hv := Bars.count (s := id) Function.injective_id strict cover
  simpa [e, Fin.sum_univ_two, rectangle, Polygon] using hv

end Papers.HeineShephard.Arithmetic.Forcing
