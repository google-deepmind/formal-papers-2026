/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.GeometryMismatch
import Mathlib.Tactic.Linarith

public section

/-! # Small approximate periods of a finite-gap marked observation are exact

The mark may be a full vector of integer label multiplicities. Position
and mark are both preserved by the period obtained below.
-/

namespace Papers.pisot.Pisot.Observation

open Set

/-- The translated sites match nearby sites with equal marks, and every site lies near a
translate. -/
@[expose] def ApproxMarkedPeriod {A : Type*} (x : ℤ → ℝ) (mark : ℤ → A) (ε t : ℝ) : Prop :=
  (∀ n, ∃ m, dist (x m) (x n + t) < ε ∧ mark m = mark n) ∧
    (∀ m, ∃ n, dist (x m) (x n + t) < ε)

theorem strictMono_surjective_int_succ {f : ℤ → ℤ} (hm : StrictMono f)
    (hs : Function.Surjective f) (n : ℤ) : f (n + 1) = f n + 1 := by
  have hinc := hm (show n < n + 1 by omega)
  obtain ⟨k, hk⟩ := hs (f n + 1)
  by_cases hkn : k ≤ n
  · have := hm.monotone hkn
    omega
  · have := hm.monotone (show n + 1 ≤ k by omega)
    omega

theorem constant_of_int_succ {A : Type*} (f : ℤ → A)
    (h : ∀ n, f (n + 1) = f n) (n : ℤ) : f n = f 0 := by
  refine Int.inductionOn' n 0 rfl ?_ ?_
  · intro k _ ih
    exact (h k).trans ih
  · intro k _ ih
    have hpred := h (k - 1)
    rw [sub_add_cancel] at hpred
    exact hpred.symm.trans ih

/-- A threshold is chosen from the separation of all endpoints and the
finite set of possible adjacent gaps. It is uniform in the test translation. -/
theorem finite_gap_marked_rigidity {A : Type*} (x : ℤ → ℝ) (mark : ℤ → A)
    (hx : StrictMono x) {w : ℝ} (hw : 0 < w)
    (hsep : ∀ n m, n ≠ m → w ≤ dist (x n) (x m))
    (hg : (Set.range (fun n : ℤ => x (n + 1) - x n)).Finite) :
    ∃ ε > 0, ∀ t, ε < t → ApproxMarkedPeriod x mark ε t →
      ∃ k : ℤ, 0 < k ∧ ∀ n, x (n + k) = x n + (x k - x 0) ∧ mark (n + k) = mark n := by
  classical
  let gap := fun n : ℤ => x (n + 1) - x n
  let D := Set.image2 (fun a b : ℝ => a - b) (range gap) (range gap)
  have hfin : D.Finite := hg.image2 _ hg
  obtain ⟨r, hr, hgapSep⟩ := Papers.pisot.Pisot.Geometry.exists_spacing_of_finite_offsets hfin
      zero_lt_one
  let ε := min w r / 4
  have he : 0 < ε := by dsimp [ε]; positivity
  have hwe : 2 * ε < w := by
    dsimp [ε]
    linarith [min_le_left w r]
  have hre : 2 * ε < 2 * r := by
    dsimp [ε]
    linarith [min_le_right w r]
  refine ⟨ε, he, ?_⟩
  intro t ht hperiod
  choose p hnear hmark using hperiod.1
  have herr (n) : -ε < x (p n) - (x n + t) ∧ x (p n) - (x n + t) < ε :=
    abs_lt.mp (by simpa [Real.dist_eq] using hnear n)
  have hpmono : StrictMono p := by
    intro n m hnm
    have hspan : w ≤ x m - x n := by
      simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hx hnm).le), neg_sub] using
        hsep n m hnm.ne
    apply hx.lt_iff_lt.mp
    linarith [(herr n).2, (herr m).1]
  have hpsurj : Function.Surjective p := by
    intro m
    obtain ⟨n, hn⟩ := hperiod.2 m
    refine ⟨n, ?_⟩
    by_contra hne
    have htriangle := dist_triangle (x (p n)) (x n + t) (x m)
    rw [dist_comm (x n + t) (x m)] at htriangle
    linarith [hsep (p n) m hne, hnear n]
  have hsucc := strictMono_surjective_int_succ hpmono hpsurj
  have hgap (n : ℤ) : gap (p n) = gap n := by
    by_contra hne
    have hmem : gap (p n) - gap n ∈ D := ⟨_, ⟨p n, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    have hb := hgapSep _ _ hne (fun _ => hmem)
    have hdist : dist (gap (p n)) (gap n) < 2 * ε := by
      rw [Real.dist_eq, abs_lt]
      dsimp [gap]
      rw [← hsucc]
      constructor <;> linarith [(herr n).1, (herr n).2, (herr (n + 1)).1, (herr (n + 1)).2]
    linarith
  have hpidx (n : ℤ) : p n = n + p 0 := by
    have hs (k : ℤ) : p (k + 1) - (k + 1) = p k - k := by rw [hsucc]; omega
    have h := constant_of_int_succ (fun k => p k - k) hs n
    omega
  have hdisp (n : ℤ) : x (p n) - x n = x (p 0) - x 0 := by
    apply constant_of_int_succ (fun m => x (p m) - x m)
    intro k
    have h := hgap k
    dsimp [gap] at h
    rw [hsucc]
    linarith
  refine ⟨p 0, hx.lt_iff_lt.mp (by linarith [(herr 0).1]), ?_⟩
  intro n
  rw [← hpidx]
  exact ⟨by linarith [hdisp n], hmark n⟩

end Papers.pisot.Pisot.Observation
