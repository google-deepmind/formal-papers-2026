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

public import Papers.arxiv_2611_05981.LooseLoop

/-!
# Algorithm for reversing a requested variable
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {d e f : Plan n m} {R : Index n m} {b q : ℕ}
  {D : ℕ} {w : List (Fin n)}

/-- Logarithmic attachment bound computed with integers. -/
@[expose] def rounds (n k : ℕ) := Nat.log k (n ^ 16)

/-- Degree cutoff. The factor four leaves slack for the union bound. -/
@[expose] def cap (n : ℕ) := 4 * (Nat.log 2 n + 1)

/-- Uniform bound on the lengths of incidence lists. -/
@[expose] def Low (F : Formula n m) (D : ℕ) : Prop :=
  ∀ v, (incidentClauses F univ v).card ≤ D

/-- Reject excessive degrees before running any local explorations. -/
@[expose] def degreeCheck (R : Index n m) (D : ℕ) :=
  (List.finRange n).all fun v ↦ decide (R[v.val].length ≤ D)

/-- The requested variable and the integer tree size limit are explicit inputs. -/
@[expose] def runAt (b D q : ℕ) (F : Formula n m) (x : Assignment n) (v : Fin n) :
    Option (List (Fin n)) :=
  let R := build F
  if degreeCheck R D then (explore F x R b q (base m v)).map Plan.flips else none

/-- The deterministic path algorithm for Part (a) of Theorem 1.3. -/
@[expose] def run (k b : ℕ) (F : Formula n m) (x : Assignment n) (v : Fin n) :=
  runAt b (cap n) (rounds n k) F x v

theorem degreeCheck_iff : degreeCheck (build F) D = true ↔ Low F D := by
  simp [degreeCheck, Low, List.mem_finRange, row_length]

theorem runAt_correct (hx : Satisfies F univ x) (h : runAt b D q F x v = some w) :
    w.length ≤ 1 + q * max 1 b ∧ ∃ y, SatisfyingPath F univ x y w ∧ y v ≠ x v := by
  simp only [runAt] at h
  split at h
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa only [zero_add] using (Ready.start F x v b).correct hx he
  contradiction

theorem Good.succeeds (h : Good k F x v q) (hd : Low F D) :
    ∃ w, runAt (LocalRepair.cutoff k) D q F x v = some w := by
  have he : Good k F x v (0 + q) := by simpa only [zero_add]
  obtain ⟨e, ha⟩ := he.finish (Ready.start F x v _) (Border.start k F x v)
  exact ⟨e.flips, by simp only [runAt, degreeCheck_iff.mpr hd, ↓reduceIte, ha, Option.map_some]⟩

theorem Good.reversal (h : Good k F x v (rounds n k)) (hd : Low F (cap n))
    (hx : Satisfies F univ x) :
    ∃ w, run k (LocalRepair.cutoff k) F x v = some w ∧ (w.length : ℝ) ≤ sizeLimit n k ∧
      ∃ y, SatisfyingPath F univ x y w ∧ y v ≠ x v := by
  obtain ⟨w, hw⟩ := h.succeeds hd
  obtain ⟨hl, hy⟩ := runAt_correct hx hw
  refine ⟨w, hw, ?_, hy⟩
  have hb : (max 1 (LocalRepair.cutoff k) : ℕ) ≤ LocalRepair.cutoff k := by
    refine max_le ((LocalRepair.cutoff_spec k 1).mpr ?_) le_rfl
    simpa only [Nat.cast_one] using min_size h.scale
  have he := Nat.cast_le (α := ℝ) |>.mpr hl
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at he
  refine he.trans (le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans h.size))
  gcongr
  exact (LocalRepair.cutoff_spec k _).mp hb

end

end

end Papers.arxiv_2611_05981.Looseness
