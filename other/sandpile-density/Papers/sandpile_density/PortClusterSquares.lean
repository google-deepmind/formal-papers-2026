module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortClusterMeans
public import Papers.sandpile_density.PortClusterBridge
public import Papers.sandpile_density.PortClusterDegree

/-!
# Open lattice squares connected to infinity

First expose the four bonds of a square. The event that some corner
starts an infinite ray leaving the square at once depends only on other
bonds. The isolation estimate for this union accounts for the factor
multiplying the usual open-square probability.
-/

namespace Papers.sandpile_density

@[expose] public section

open Set MeasureTheory MeasurableSpace ProbabilityTheory Sandpile.Density

namespace Sandpile.ClusterExpansion

open Sandpile.Density.Shell

variable {d : ℕ}

open scoped Classical in
/-- The four positive-direction bonds are open and the base point
belongs to an infinite cluster. -/
def cycleSquare (x : Site d) (i j : Fin d) : Set (Shell.Bond d → Bool) :=
  {ω | ω (shellBond (x,i)) = true ∧ ω (shellBond (x,j)) = true ∧
    ω (shellBond (x+unitVec i,j)) = true ∧ ω (shellBond (x+unitVec j,i)) = true ∧
    ω ∈ Shell.infiniteReach Shell.opens Set.univ x}

open scoped Classical in
theorem cycleSquare_measurable (x : Site d) (i j : Fin d) :
    MeasurableSet (cycleSquare x i j) := by
  have h : bondField (opens (I := Shell.Bond d)) univ ≤
      (inferInstance : MeasurableSpace (Shell.Bond d → Bool)) := by
    apply generateFrom_le
    rintro _ ⟨e, _, rfl⟩
    exact measurable_opens e
  have hx := h _ (measurable_infiniteReach opens univ univ x (fun _ _ _ _ _ _ => mem_univ _))
  exact (measurable_opens (shellBond (x,i))).inter
    ((measurable_opens (shellBond (x,j))).inter
      ((measurable_opens (shellBond (x+unitVec i,j))).inter
        ((measurable_opens (shellBond (x+unitVec j,i))).inter hx)))

open scoped Classical in
private theorem percolates_step {x : Site d} {i : Fin d} {ω : Shell.Bond d → Bool}
    (ho : ω (shellBond (x, i)) = true) :
    ω ∈ infiniteReach opens univ x ↔ ω ∈ infiniteReach opens univ (x+unitVec i) := by
  have h₁ : linked opens ω univ x (x+unitVec i) :=
    ⟨mem_univ _, shellBond (x, i), rfl, ho⟩
  have h₂ : linked opens ω univ (x+unitVec i) x :=
    ⟨mem_univ _, shellBond (x, i), Sym2.eq_swap, ho⟩
  exact ⟨fun h => Set.Infinite.mono (fun _ hz => Relation.ReflTransGen.head h₂ hz) h,
    fun h => Set.Infinite.mono (fun _ hz => Relation.ReflTransGen.head h₁ hz) h⟩

open scoped Classical in
theorem cycleSquare_percolating {x : Site d} {i j : Fin d} {ω : Shell.Bond d → Bool}
    (h : ω ∈ cycleSquare x i j) {y : Site d}
    (hy : y ∈ ({x, x+unitVec i, x+unitVec j, x+unitVec i+unitVec j} : Finset (Site d))) :
    ω ∈ Shell.infiniteReach Shell.opens Set.univ y := by
  obtain ⟨hi, hj, hij, _, hx⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact hx
  · exact (percolates_step hi).mp hx
  · exact (percolates_step hj).mp hx
  · exact (percolates_step hij).mp ((percolates_step hi).mp hx)

open scoped Classical in
private def corners (x : Site d) (i j : Fin d) : Finset (Site d) :=
  {x, x+unitVec i, x+unitVec j, x+unitVec i+unitVec j}

open scoped Classical in
private noncomputable def sides (x : Site d) (i j : Fin d) : Finset (Shell.Bond d) :=
  {shellBond (x,i), shellBond (x,j), shellBond (x+unitVec i,j), shellBond (x+unitVec j,i)}

open scoped Classical in
private theorem unit_ne (x : Site d) (i : Fin d) : x ≠ x + unitVec i := by
  intro h
  have := congrFun h i
  simp at this

open scoped Classical in
private theorem corners_card (x : Site d) {i j : Fin d} (hij : i ≠ j) :
    (corners x i j).card = 4 := by
  have h₁ : x ≠ x + unitVec i + unitVec j := by
    intro h
    have := congrFun h i
    simp [unitVec_ne hij] at this
  have h₂ : x + unitVec i ≠ x + unitVec j := by
    intro h
    have := congrFun h i
    simp [unitVec_ne hij] at this
  have h₃ : x + unitVec j ≠ x + unitVec i + unitVec j := by
    rw [add_right_comm]
    exact unit_ne _ _
  have hi := unit_ne x i
  have hj := unit_ne x j
  have hij' := unit_ne (x + unitVec i) j
  unfold corners
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;> grind

open scoped Classical in
private theorem sides_card (x : Site d) {i j : Fin d} (hij : i ≠ j) :
    (sides x i j).card = 4 := by
  have hinj {u v : Sandpile.ClusterExpansion.Bond d} :
      shellBond u = shellBond v ↔ u = v := (shellBondEquiv d).injective.eq_iff
  have hu (k : Fin d) : unitVec k ≠ 0 := by
    intro h
    have := congrFun h k
    simp at this
  unfold sides
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hinj, hij, hij.symm, hu]

open scoped Classical in
private theorem side_corners (x : Site d) (i j : Fin d) {e : Shell.Bond d}
    (he : e ∈ sides x i j) {z : Site d} (hz : z ∈ e.val) : z ∈ corners x i j := by
  simp only [sides, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp only [shellBond, bondLo, bondHi, Sym2.mem_iff] at hz
  · rcases hz with rfl | rfl <;> simp [corners]
  · rcases hz with rfl | rfl <;> simp [corners]
  · rcases hz with rfl | rfl <;> simp [corners]
  · rw [add_right_comm] at hz
    rcases hz with rfl | rfl <;> simp [corners]

open scoped Classical in
private theorem field_mono {E F : Set (Shell.Bond d)} (h : E ⊆ F) :
    bondField opens E ≤ bondField opens F := by
  apply generateFrom_le
  rintro _ ⟨e, he, rfl⟩
  exact measurableSet_generateFrom ⟨e, h he, rfl⟩

open scoped Classical in
private theorem exits_percolate (x : Site d) (i j : Fin d) :
    ((⋂ e ∈ sides x i j, opens e) ∩
      (⋃ y ∈ corners x i j, infiniteReach opens (corners x i j : Set (Site d))ᶜ y)) ⊆
      cycleSquare x i j := by
  rintro ω ⟨h, hg⟩
  have ho : ∀ e ∈ sides x i j, ω e = true := fun e he => Set.mem_iInter₂.mp h e he
  have hi := ho (shellBond (x,i)) (by simp [sides])
  have hj := ho (shellBond (x,j)) (by simp [sides])
  have hij := ho (shellBond (x+unitVec i,j)) (by simp [sides])
  refine ⟨hi, hj, hij, ho _ (by simp [sides]), ?_⟩
  obtain ⟨y, hy, hv⟩ := Set.mem_iUnion₂.mp hg
  have hfull : ω ∈ infiniteReach opens univ y := by
    obtain ⟨v, h₀, h₁, hs⟩ := (infiniteReach_iff_ray _ _ _ _).mp hv
    exact (infiniteReach_iff_ray _ _ _ _).mpr
      ⟨v, h₀, h₁, fun n => ⟨Set.mem_univ _, (hs n).2⟩⟩
  simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact hfull
  · exact (percolates_step hi).mpr hfull
  · exact (percolates_step hj).mpr hfull
  · exact (percolates_step hi).mpr ((percolates_step hij).mpr hfull)

open scoped Classical in
/-- Applying the last-exit bound to the four corners improves the
probability of an open square attached to the infinite cluster. -/
theorem cycleSquare_lower (p : unitInterval) (hp : 0 < (p : ℝ)) (x : Site d)
    {i j : Fin d} (hij : i ≠ j) :
    (p : ℝ)^4 * theta d p * (1 - (1 - 1 / 4) * (1 - (p : ℝ)) ^ (2*d))⁻¹ ≤
      (Shell.iidBonds (Shell.Bond d) p).real (cycleSquare x i j) := by
  let Q := corners x i j
  let E := sides x i j
  let μ := iidBonds (Shell.Bond d) p
  let F : Site d → Set (Shell.Bond d → Bool) := infiniteReach opens (Q : Set (Site d))ᶜ
  let U := {e : Shell.Bond d | ∃ z ∈ e.val, z ∉ Q}
  have hQ : Q.card = 4 := corners_card x hij
  have hE : E.card = 4 := sides_card x hij
  have hd : 1 ≤ d := by omega
  have hF (r : Site d) (_ : r ∈ Q) : MeasurableSet[bondField opens (exitBonds Q r)] (F r) := by
    have h : outward Q r ⊆ exitBonds Q r := by
      intro e he z hz hne hmem
      exact (he.1 z hmem).elim hne (fun hn => hn hz)
    exact field_mono h _ (measurable_last_exit Q r)
  have he := (isolation_exit_bound hd p hp Q (by omega) F hF (fun _ hx => last_exit Q hx)).1
  rw [hQ, Nat.cast_ofNat, ← theta_eq_escape] at he
  have hdis : Disjoint (E : Set (Shell.Bond d)) U := by
    refine Set.disjoint_left.mpr ?_
    rintro e he ⟨z, hz, hn⟩
    exact hn (side_corners x i j he hz)
  have hop : MeasurableSet[bondField opens (E : Set (Shell.Bond d))] (⋂ e ∈ E, opens e) :=
    E.measurableSet_biInter fun e he => measurableSet_generateFrom ⟨e, he, rfl⟩
  have hG : MeasurableSet[bondField opens U] (⋃ r ∈ Q, F r) := by
    apply Q.measurableSet_biUnion
    intro r _
    have h : outward Q r ⊆ U := fun _ h => h.2
    exact field_mono h _ (measurable_last_exit Q r)
  have hind := prob_inter measurable_opens (iidBonds_indep (Shell.Bond d) p) hdis hop hG
  have hprob : μ.real (⋂ e ∈ E, opens e) = (p : ℝ)^4 := by
    rw [← hE]
    exact prob_open (iidBonds_indep (Shell.Bond d) p) (iidBonds_prob (Shell.Bond d) p) E
  rw [hprob] at hind
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg hp.le 4)).trans ?_
  rw [← hind]
  exact measureReal_mono (exits_percolate x i j)

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
