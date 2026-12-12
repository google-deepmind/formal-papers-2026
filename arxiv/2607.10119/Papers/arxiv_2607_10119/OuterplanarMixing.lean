module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing
import Papers.arxiv_2607_10119.OuterplanarEarACTE
public import Papers.arxiv_2607_10119.Mixing

import Papers.arxiv_2607_10119.ChordalMixing
import Papers.arxiv_2607_10119.CycleACTEFinal
import Papers.arxiv_2607_10119.OuterplanarVertex
import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Degeneracy

/-!
# Mixing on outerplanar graphs

Cycle ears and pendant or isolated vertices preserve the entropy tensorization
bound. The WSK inequality then gives an explicit logarithmic mixing bound.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open SimpleGraph
open Cslib.Probability.PMF (uniformOfFintype)

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Every finite outerplanar graph has proper colorings from any palette of size at least three. -/
theorem outerplanar_colorable [Finite V] {C : Type*} [Fintype C] (hG : G.IsOuterplanar)
    (hq : 3 ≤ Fintype.card C) :
    Nonempty (G.Coloring C) := by
  classical
  obtain ⟨σ, -⟩ := hG.hasListColoring_three (L := fun _ ↦ (Finset.univ : Finset C))
    (fun _ ↦ by simpa only [Finset.card_univ] using hq)
  exact ⟨σ⟩

private theorem one_le_outerplanarACTEConstant : 1 ≤ 1 / (1 - Real.log 2) := by
  have h := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
  have hpos : 0 < 1 - Real.log 2 := by linarith
  rw [le_div_iff₀ hpos]
  linarith [Real.log_nonneg (show 1 ≤ (2 : ℝ) by norm_num)]

variable [Fintype V]

/-- Lemma 4.5. Outerplanar graphs satisfy colorwise tensorization of entropy
with constant `1 / (1 - log 2)`. -/
theorem acte_outerplanar {q : ℕ} (hG : G.IsOuterplanar) (hq : 3 ≤ q) :
    letI : Nonempty (G.Coloring (Fin q)) := outerplanar_colorable hG
      (by simpa only [Fintype.card_fin] using hq)
    ACTE (uniformOfFintype (G.Coloring (Fin q))) (fun x w ↦ x w) (1 / (1 - Real.log 2)) := by
  classical
  have hqFin : 3 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  let := outerplanar_colorable hG hqFin
  let K : ℝ := 1 / (1 - Real.log 2)
  let P (W : Type u) [Fintype W] (H : SimpleGraph W) := ∀ [Nonempty (H.Coloring (Fin q))],
    ACTE (uniformOfFintype (H.Coloring (Fin q))) (fun x w ↦ x w) K
  have hK : 1 ≤ K := one_le_outerplanarACTEConstant
  have hP := outerplanar_induction P ?_ ?_ ?_ hG
  · exact hP
  · intro W _ H hn hne
    have hSub := Fintype.card_le_one_iff_subsingleton.mp hn
    have hEmpty : H = ⊥ := by
      ext v w
      exact iff_false_intro (fun hadj ↦ hadj.ne (Subsingleton.elim _ _))
    have hC := acte_chordal (G := H) (hEmpty ▸ isChordal_bot) hq
    refine ⟨by positivity, fun f hf ↦ (hC.2 f hf).trans ?_⟩
    have hnonneg := (entropy_nonneg _ hf).trans (hC.2 f hf)
    rw [one_mul] at hnonneg ⊢
    exact le_mul_of_one_le_left hnonneg hK
  · intro W _ H v hv heb hne
    let : Nonempty ((H.induce (retainedVertices v)).Coloring (Fin q)) :=
      Nonempty.map (deleteVertexColoring v) hne
    exact acte_deleteVertex_of_subsingleton_neighbors v hv hqFin hK heb
  · intro W _ H e heb hne
    let : Nonempty ((H.induce e.retained).Coloring (Fin q)) :=
      Nonempty.map e.restrictColoring hne
    apply e.acte_attach heb
    intro τ _
    exact acte_pinned_cycle (n := e.lengthOffset) hqFin (τ.valid e.retained_boundary_adj)

/-- An explicit bound at total variation distance one quarter with order
$O(q^2(\log n+\log\log q))$ for at least three colors. -/
noncomputable def outerplanarMixingTimeBound (n q : ℕ) : ℕ∞ :=
  (Nat.ceil (Real.log (8 * (max 1 n : ℝ) * Real.log q) /
    (2 / ((1 / (1 - Real.log 2)) * (q : ℝ) * ((q : ℝ) - 1)))) : ℕ∞)

/-- Theorem 1.12. The WSK dynamics on outerplanar graphs mix within the explicit
logarithmic bound at total variation distance `1/4`. -/
theorem wsk_mixingTime_outerplanar {q : ℕ} (hG : G.IsOuterplanar) (hq : 3 ≤ q) :
    letI : Nonempty (G.Coloring (Fin q)) := outerplanar_colorable hG
      (by simpa only [Fintype.card_fin] using hq)
    (wskMarkovChain G (C := Fin q) (by simpa only [Fintype.card_fin] using
      (show 2 ≤ q by omega))).mixingTime (uniformOfFintype (G.Coloring (Fin q))) (1 / 4) ≤
      outerplanarMixingTimeBound (Fintype.card V) q := by
  let : Nonempty (G.Coloring (Fin q)) := outerplanar_colorable hG
    (by simpa only [Fintype.card_fin] using hq)
  have hqFin : 3 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  simpa only [Fintype.card_fin, outerplanarMixingTimeBound] using
    wsk_mixingTime_le hqFin (acte_outerplanar hG hq)

/-- An explicit bound on outerplanar WSK mixing at the strict threshold `1/4`. -/
noncomputable def outerplanarStrictMixingTimeBound (n q : ℕ) : ℕ∞ :=
  (Nat.ceil (Real.log (16 * (max 1 n : ℝ) * Real.log q) /
    (2 / ((1 / (1 - Real.log 2)) * (q : ℝ) * ((q : ℝ) - 1)))) : ℕ∞)

/-- Theorem 1.12 with the strict total variation threshold of Section 2.3. -/
theorem wsk_strictMixingTime_outerplanar {q : ℕ} (hG : G.IsOuterplanar) (hq : 3 ≤ q) :
    letI : Nonempty (G.Coloring (Fin q)) := outerplanar_colorable hG
      (by simpa only [Fintype.card_fin] using hq)
    strictMixingTime (wskMarkovChain G (C := Fin q) (by simpa only [Fintype.card_fin] using
      (show 2 ≤ q by omega))) (uniformOfFintype (G.Coloring (Fin q))) (1 / 4) ≤
      outerplanarStrictMixingTimeBound (Fintype.card V) q := by
  let : Nonempty (G.Coloring (Fin q)) := outerplanar_colorable hG
    (by simpa only [Fintype.card_fin] using hq)
  have hqFin : 3 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  simpa only [Fintype.card_fin, outerplanarStrictMixingTimeBound] using
    wsk_strictMixingTime_le hqFin (acte_outerplanar hG hq)

end

end Papers.arxiv_2607_10119
