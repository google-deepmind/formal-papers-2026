module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.RSMeasureProperties
public import Papers.arxiv_2610_40510.HardcoreFiniteGraph

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Root Cavity Surgery and Combinatorial Counting for Regular Graphs

Formalizes the two-root cavity surgery (`cavityGraph`, `cavityInverse`, `IsCavityMarked`,
`validPerms`, `validBC`) and exact fiber/cardinality counting lemmas supporting Lemma 4.7 of
Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking
Threshold* (arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 3. Two-Root Cavity Coupling and Lemma 4.7 (`lem:cavity-increment-comparison`) -/

section CavitySurgery

/-- Predicate asserting that vertices `a, a'` have graph distance at least `4` in `G`. -/
@[expose] def DistGeFour {V : Type*} (G : SimpleGraph V) (a a' : V) : Prop :=
  a ≠ a' ∧ ¬ G.Adj a a' ∧ (∀ b, G.Adj a b → ¬ G.Adj b a') ∧
    (∀ b c, G.Adj a b → G.Adj a' c → ¬ G.Adj b c)

/-- Marked graph pair `(H, e)` belonging to `A_m` (Section 4.1, Lemma 4.7): `H` is simple
`d`-regular on `Fin m`, each `e i = (b_i, c_i)` is a directed edge of `H`, all `2d` endpoints
are pairwise distinct, and no cross-edge `b_i c_j` (`i ≠ j`) lies in `H`. -/
@[expose] def IsCavityMarked {d m : ℕ} (H : SimpleGraph (Fin m))
    (e : Fin d → Fin m × Fin m) : Prop :=
  H ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin m => d) ∧
    (∀ i : Fin d, H.Adj (e i).1 (e i).2) ∧
    Function.Injective (Sum.elim (fun i : Fin d => (e i).1) (fun i : Fin d => (e i).2)) ∧
    (∀ i j : Fin d, i ≠ j → ¬ H.Adj (e i).1 (e j).2)

/-- First cavity root index `n - 2` in `Fin n` (for `n ≥ 2`). -/
@[expose] def cavRoot1 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨n - 2, by omega⟩

/-- Second cavity root index `n - 1` in `Fin n` (for `n ≥ 2`). -/
@[expose] def cavRoot2 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

/-- Canonical embedding `Fin (n - 2) ↪ Fin n` onto the non-root coordinates `{0, …, n - 3}`. -/
@[expose] def cavEmb (n : ℕ) : Fin (n - 2) ↪ Fin n :=
  ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Forward cavity surgery graph `G'` on `Fin (n - 2)` obtained from `G` by applying permutation
`τ : Perm (Fin n)` (placing roots at `n - 2, n - 1`), deleting the two roots, and adding the
matching edges `{(B i, C i) | i : Fin d}`. -/
@[expose] def cavityGraph {d n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (B C : Fin d → Fin (n - 2)) : SimpleGraph (Fin (n - 2)) where
  Adj x y := x ≠ y ∧ (G.Adj (τ (cavEmb n x)) (τ (cavEmb n y)) ∨
    ∃ i : Fin d, (x = B i ∧ y = C i) ∨ (x = C i ∧ y = B i))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun h => .inl h.symm)
    (fun ⟨i, hi⟩ => .inr ⟨i, hi.elim (fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩)
      (fun ⟨h1, h2⟩ => .inl ⟨h2, h1⟩)⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Inverse cavity surgery graph on `Fin n` constructed from a marked graph `(H, e)` on
`Fin (n - 2)` by removing the matching edges `e` and attaching roots `n - 2, n - 1` to the left
and right endpoints of `e`. -/
@[expose] def cavityInverse {d n : ℕ} (hn : 2 ≤ n) (H : SimpleGraph (Fin (n - 2)))
    (e : Fin d → Fin (n - 2) × Fin (n - 2)) : SimpleGraph (Fin n) where
  Adj x y :=
    if hx : x.1 < n - 2 then
      if hy : y.1 < n - 2 then
        H.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ ∧
          ¬ ∃ i : Fin d, (⟨x.1, hx⟩ = (e i).1 ∧ ⟨y.1, hy⟩ = (e i).2) ∨
            (⟨x.1, hx⟩ = (e i).2 ∧ ⟨y.1, hy⟩ = (e i).1)
      else if y = cavRoot1 hn then ∃ i : Fin d, (e i).1 = ⟨x.1, hx⟩
      else ∃ i : Fin d, (e i).2 = ⟨x.1, hx⟩
    else if hy : y.1 < n - 2 then
      if x = cavRoot1 hn then ∃ i : Fin d, (e i).1 = ⟨y.1, hy⟩
      else ∃ i : Fin d, (e i).2 = ⟨y.1, hy⟩
    else False
  symm := ⟨by
    intro x y h
    by_cases hx : x.1 < n - 2 <;> by_cases hy : y.1 < n - 2
    · simp only [hx, hy, ↓reduceDIte] at h ⊢
      refine ⟨h.1.symm, fun ⟨i, hi⟩ => h.2 ⟨i, hi.elim (fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ => .inl ⟨h2, h1⟩)⟩⟩
    · simp only [hx, hy, ↓reduceDIte] at h ⊢; exact h
    · simp only [hx, hy, ↓reduceDIte] at h ⊢; exact h
    · simp only [hx, hy, ↓reduceDIte] at h⟩
  loopless := ⟨by
    intro x h
    by_cases hx : x.1 < n - 2
    · simp only [hx, ↓reduceDIte] at h; exact H.loopless.irrefl _ h.1
    · simp only [hx, ↓reduceDIte] at h⟩

/-- Valid permutations `τ : Perm (Fin n)` placing two distance-`≥ 4` roots of `G` at
`n - 2, n - 1`. -/
@[expose] noncomputable def validPerms {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  open scoped Classical in
  Finset.univ.filter fun τ => DistGeFour G (τ (cavRoot1 hn)) (τ (cavRoot2 hn))

/-- Valid neighbor orderings `(B, C)` of the two roots `τ (n - 2), τ (n - 1)` in `Fin (n - 2)`
coordinates. -/
@[expose] noncomputable def validBC {d n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (τ : Equiv.Perm (Fin n)) : Finset ((Fin d → Fin (n - 2)) × (Fin d → Fin (n - 2))) :=
  open scoped Classical in
  Finset.univ.filter fun p =>
    Function.Injective p.1 ∧ (∀ x : Fin (n - 2), G.Adj (τ (cavRoot1 hn)) (τ (cavEmb n x)) ↔
      ∃ i, p.1 i = x) ∧
    Function.Injective p.2 ∧ (∀ x : Fin (n - 2), G.Adj (τ (cavRoot2 hn)) (τ (cavEmb n x)) ↔
      ∃ i, p.2 i = x)

/-- Directed edges `{(u, v) | H.Adj u v}` of a graph `H` on `Fin m`. -/
@[expose] noncomputable def dirEdges {m : ℕ} (H : SimpleGraph (Fin m)) :
    Finset (Fin m × Fin m) :=
  open scoped Classical in Finset.univ.filter fun p => H.Adj p.1 p.2

/-- Marked `d`-tuples of directed edges of `H` lying in `A_m`. -/
@[expose] noncomputable def cavityMarkedTuples (d : ℕ) {m : ℕ} (H : SimpleGraph (Fin m)) :
    Finset (Fin d → Fin m × Fin m) :=
  open scoped Classical in Finset.univ.filter fun e => IsCavityMarked H e

/-- Expectation under the two-root cavity coupling on `(G, τ, B, C)`. -/
@[expose] noncomputable def cavityCoupledExpect {d n : ℕ} (hn : 2 ≤ n)
    (Φ : SimpleGraph (Fin n) → Equiv.Perm (Fin n) → (Fin d → Fin (n - 2)) →
      (Fin d → Fin (n - 2)) → ℝ) : ℝ :=
  (1 / (#(regGraphs d n) : ℝ)) * ∑ G ∈ regGraphs d n,
    (1 / (#(validPerms hn G) : ℝ)) * ∑ τ ∈ validPerms hn G,
      (1 / ((d.factorial : ℝ) ^ 2)) * ∑ p ∈ validBC hn G τ, Φ G τ p.1 p.2

/-- Pushforward PMF `𝕄_n(H, e)` of `(G', e)` under the two-root cavity coupling. -/
@[expose] noncomputable def cavityCoupledPMF {d n : ℕ} (hn : 2 ≤ n)
    (H : SimpleGraph (Fin (n - 2))) (e : Fin d → Fin (n - 2) × Fin (n - 2)) : ℝ :=
  open scoped Classical in
  cavityCoupledExpect hn fun G τ B C =>
    if cavityGraph G τ B C = H ∧ (fun i => (B i, C i)) = e then 1 else 0

/-- Marginal PMF `𝕄_n^\star(H) = ∑_e 𝕄_n(H, e)` of the cavity graph `G'` on `Fin (n - 2)`. -/
@[expose] noncomputable def cavityMarginalPMF {d n : ℕ} (hn : 2 ≤ n)
    (H : SimpleGraph (Fin (n - 2))) : ℝ :=
  ∑ e : Fin d → Fin (n - 2) × Fin (n - 2), cavityCoupledPMF hn H e

/-- Reference PMF `ℝ_m(H, e)`: `H ~ 𝒢_{m,d}` and `e` consists of `d` i.i.d. uniform directed edges
of `H`. -/
@[expose] noncomputable def cavityRefPMF (d m : ℕ) (H : SimpleGraph (Fin m))
    (e : Fin d → Fin m × Fin m) : ℝ :=
  open scoped Classical in
  if H ∈ regGraphs d m ∧ ∀ i : Fin d, H.Adj (e i).1 (e i).2 then
    1 / ((#(regGraphs d m) : ℝ) * ((d * m : ℝ) ^ d))
  else 0

/-- Expectation under the reference law `ℝ_m` on `(H, e)`. -/
@[expose] noncomputable def cavityRefExpect (d m : ℕ)
    (Ψ : SimpleGraph (Fin m) → (Fin d → Fin m × Fin m) → ℝ) : ℝ :=
  ∑ H : SimpleGraph (Fin m), ∑ e : Fin d → Fin m × Fin m, cavityRefPMF d m H e * Ψ H e

private lemma cavRoot_ne {n : ℕ} (hn : 2 ≤ n) : cavRoot1 hn ≠ cavRoot2 hn := by
  intro h; have := congrArg Fin.val h; simp [cavRoot1, cavRoot2] at this; omega

private lemma cavEmb_val {n : ℕ} (x : Fin (n - 2)) : (cavEmb n x).1 = x.1 := rfl

private lemma cavEmb_ne_roots {n : ℕ} (hn : 2 ≤ n) (x : Fin (n - 2)) :
    cavEmb n x ≠ cavRoot1 hn ∧ cavEmb n x ≠ cavRoot2 hn := by
  constructor
  · intro h; have := congrArg Fin.val h; simp only [cavEmb_val, cavRoot1] at this; omega
  · intro h; have := congrArg Fin.val h; simp only [cavEmb_val, cavRoot2] at this; omega

private lemma eq_cavRoot2_of_not_lt {n : ℕ} (hn : 2 ≤ n) {x : Fin n} (h1 : ¬ x.1 < n - 2)
    (h2 : x ≠ cavRoot1 hn) : x = cavRoot2 hn := by
  apply Fin.ext; simp only [cavRoot2]
  have hx1 : x.1 ≠ n - 2 := fun h => h2 (Fin.ext h)
  omega

/-- Membership in `regGraphs d m` is equivalent to every vertex having degree `d`. -/
theorem mem_regGraphs_iff_card {d m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] :
    H ∈ regGraphs d m ↔ ∀ v : Fin m, (H.neighborFinset v).card = d := by
  rw [mem_regGraphs, SimpleGraph.mem_prescribedDegreeSet]
  refine forall_congr' fun v => ?_
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]

/-- A simple `d`-regular graph on `Fin m` has `d * m` directed edges. -/
theorem card_dirEdges_eq {d m : ℕ} {H : SimpleGraph (Fin m)} (hH : H ∈ regGraphs d m) :
    #(dirEdges H) = d * m := by
  classical
  have hdeg := mem_regGraphs_iff_card.mp hH
  have heq : dirEdges H = Finset.univ.biUnion fun u : Fin m =>
      (H.neighborFinset u).image fun v => (u, v) := by
    ext ⟨u, v⟩; simp [dirEdges, SimpleGraph.mem_neighborFinset]
  rw [heq, Finset.card_biUnion (fun u _ w _ huw => Finset.disjoint_left.mpr fun p hp1 hp2 => by
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
    exact huw (Prod.mk.inj h).1.symm)]
  simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hdeg,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Any valid coupled tuple `(G, τ, B, C)` maps to a marked pair `(G', e)` in `A_{n-2}`. -/
theorem isCavityMarked_of_valid {d n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G ∈ regGraphs d n) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ validPerms hn G)
    {B C : Fin d → Fin (n - 2)} (hBC : (B, C) ∈ validBC hn G τ) :
    IsCavityMarked (cavityGraph G τ B C) (fun i => (B i, C i)) := by
  classical
  have hdegG := mem_regGraphs_iff_card.mp hG
  have hdist : DistGeFour G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) := (Finset.mem_filter.mp hτ).2
  rcases (Finset.mem_filter.mp hBC).2 with ⟨hBinj, hBiff, hCinj, hCiff⟩
  have hdisj : ∀ i j : Fin d, B i ≠ C j := fun i j hij => by
    have h1 : G.Adj (τ (cavRoot1 hn)) (τ (cavEmb n (B i))) := (hBiff (B i)).mpr ⟨i, rfl⟩
    have h2 : G.Adj (τ (cavRoot2 hn)) (τ (cavEmb n (B i))) := hij ▸ (hCiff (C j)).mpr ⟨j, rfl⟩
    exact hdist.2.2.1 _ h1 h2.symm
  have hno_cross : ∀ i j : Fin d, ¬ G.Adj (τ (cavEmb n (B i))) (τ (cavEmb n (C j))) := fun i j =>
    hdist.2.2.2 _ _ ((hBiff (B i)).mpr ⟨i, rfl⟩) ((hCiff (C j)).mpr ⟨j, rfl⟩)
  have hsum_inj : Function.Injective (Sum.elim B C) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hBinj h)
    · exact False.elim (hdisj i j h)
    · exact False.elim (hdisj j i h.symm)
    · exact congrArg Sum.inr (hCinj h)
  have hadj_e : ∀ i : Fin d, (cavityGraph G τ B C).Adj (B i) (C i) := fun i =>
    ⟨hdisj i i, .inr ⟨i, .inl ⟨rfl, rfl⟩⟩⟩
  have hcross_e : ∀ i j : Fin d, i ≠ j → ¬ (cavityGraph G τ B C).Adj (B i) (C j) := by
    intro i j hij ⟨_, h⟩
    rcases h with hGadj | ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hno_cross i j hGadj
    · exact hij ((hBinj h1).trans (hCinj h2).symm)
    · exact hdisj i k h1
  have hreg : cavityGraph G τ B C ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin (n - 2) => d) := by
    rw [← mem_regGraphs, mem_regGraphs_iff_card]; intro x
    set H := cavityGraph G τ B C
    have hdeg_x : (G.neighborFinset (τ (cavEmb n x))).card = d := hdegG _
    have hmap : ∀ y : Fin (n - 2), G.Adj (τ (cavEmb n x)) (τ (cavEmb n y)) →
        H.Adj x y := fun y hxy =>
      ⟨fun h => G.loopless.irrefl _ (h ▸ hxy), .inl hxy⟩
    by_cases hB : ∃ i, B i = x
    · rcases hB with ⟨i, rfl⟩
      have hroot1 : τ (cavRoot1 hn) ∈ G.neighborFinset (τ (cavEmb n (B i))) :=
        (G.mem_neighborFinset _ _).mpr ((hBiff (B i)).mpr ⟨i, rfl⟩).symm
      have hroot2 : τ (cavRoot2 hn) ∉ G.neighborFinset (τ (cavEmb n (B i))) := fun hm =>
        hdist.2.2.1 _ ((hBiff (B i)).mpr ⟨i, rfl⟩) ((G.mem_neighborFinset _ _).mp hm)
      have hbij : ((H.neighborFinset (B i)).erase (C i)).card =
          ((G.neighborFinset (τ (cavEmb n (B i)))).erase (τ (cavRoot1 hn))).card := by
        refine Finset.card_nbij (fun y => τ (cavEmb n y)) ?_
          (fun _ _ _ _ h => (cavEmb n).injective (τ.injective h)) ?_
        · intro y hy
          rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
          rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          refine ⟨fun h => (cavEmb_ne_roots hn y).1 (τ.injective h), ?_⟩
          rcases hy.2.2 with hGadj | ⟨k, ⟨hk1, hk2⟩ | ⟨hk1, _⟩⟩
          · exact hGadj
          · exact False.elim (hy.1 (hk2.trans (congrArg C (hBinj hk1).symm)))
          · exact False.elim (hdisj i k hk1)
        · intro w hw
          rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
          have hw1 : τ.symm w ≠ cavRoot1 hn := fun h =>
            hw.1 (by simpa [h] using (τ.apply_symm_apply w).symm)
          have hw2 : τ.symm w ≠ cavRoot2 hn := fun h => hroot2 (by
            have : w = τ (cavRoot2 hn) := by rw [← h, τ.apply_symm_apply]
            exact this ▸ (G.mem_neighborFinset _ _).mpr hw.2)
          have hlt : (τ.symm w).1 < n - 2 := by
            by_contra hge
            exact hw2 (eq_cavRoot2_of_not_lt hn hge hw1)
          have heq_w : τ (cavEmb n ⟨(τ.symm w).1, hlt⟩) = w := by
            have : cavEmb n ⟨(τ.symm w).1, hlt⟩ = τ.symm w := Fin.ext rfl
            rw [this, τ.apply_symm_apply]
          refine ⟨⟨(τ.symm w).1, hlt⟩, ?_, heq_w⟩
          have hGadj : G.Adj (τ (cavEmb n (B i))) (τ (cavEmb n ⟨(τ.symm w).1, hlt⟩)) :=
            heq_w.symm ▸ hw.2
          rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨fun heq => hno_cross i i (heq ▸ hGadj), hmap _ hGadj⟩
      have hCi_mem : C i ∈ H.neighborFinset (B i) := (H.mem_neighborFinset _ _).mpr (hadj_e i)
      rw [Finset.card_erase_of_mem hCi_mem, Finset.card_erase_of_mem hroot1, hdeg_x] at hbij
      have hpos : 1 ≤ (H.neighborFinset (B i)).card := Finset.card_pos.mpr ⟨C i, hCi_mem⟩
      have hposd : 1 ≤ d := hdeg_x ▸ Finset.card_pos.mpr ⟨_, hroot1⟩
      omega
    · by_cases hC : ∃ i, C i = x
      · rcases hC with ⟨i, rfl⟩
        have hroot2 : τ (cavRoot2 hn) ∈ G.neighborFinset (τ (cavEmb n (C i))) :=
          (G.mem_neighborFinset _ _).mpr ((hCiff (C i)).mpr ⟨i, rfl⟩).symm
        have hroot1 : τ (cavRoot1 hn) ∉ G.neighborFinset (τ (cavEmb n (C i))) := fun hm =>
          hdist.2.2.1 _ ((G.mem_neighborFinset _ _).mp hm).symm
            ((hCiff (C i)).mpr ⟨i, rfl⟩).symm
        have hbij : ((H.neighborFinset (C i)).erase (B i)).card =
            ((G.neighborFinset (τ (cavEmb n (C i)))).erase (τ (cavRoot2 hn))).card := by
          refine Finset.card_nbij (fun y => τ (cavEmb n y)) ?_
            (fun _ _ _ _ h => (cavEmb n).injective (τ.injective h)) ?_
          · intro y hy
            rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
            rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
            refine ⟨fun h => (cavEmb_ne_roots hn y).2 (τ.injective h), ?_⟩
            rcases hy.2.2 with hGadj | ⟨k, ⟨hk1, _⟩ | ⟨hk1, hk2⟩⟩
            · exact hGadj
            · exact False.elim (hdisj k i hk1.symm)
            · exact False.elim (hy.1 (hk2.trans (congrArg B (hCinj hk1).symm)))
          · intro w hw
            rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
            have hw2 : τ.symm w ≠ cavRoot2 hn := fun h =>
              hw.1 (by simpa [h] using (τ.apply_symm_apply w).symm)
            have hw1 : τ.symm w ≠ cavRoot1 hn := fun h => hroot1 (by
              have : w = τ (cavRoot1 hn) := by rw [← h, τ.apply_symm_apply]
              exact this ▸ (G.mem_neighborFinset _ _).mpr hw.2)
            have hlt : (τ.symm w).1 < n - 2 := by
              by_contra hge; exact hw2 (eq_cavRoot2_of_not_lt hn hge hw1)
            have heq_w : τ (cavEmb n ⟨(τ.symm w).1, hlt⟩) = w := by
              have : cavEmb n ⟨(τ.symm w).1, hlt⟩ = τ.symm w := Fin.ext rfl
              rw [this, τ.apply_symm_apply]
            refine ⟨⟨(τ.symm w).1, hlt⟩, ?_, heq_w⟩
            have hGadj : G.Adj (τ (cavEmb n (C i))) (τ (cavEmb n ⟨(τ.symm w).1, hlt⟩)) :=
              heq_w.symm ▸ hw.2
            rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
            exact ⟨fun heq => hno_cross i i (heq ▸ hGadj).symm, hmap _ hGadj⟩
        have hBi_mem : B i ∈ H.neighborFinset (C i) :=
          (H.mem_neighborFinset _ _).mpr (hadj_e i).symm
        rw [Finset.card_erase_of_mem hBi_mem, Finset.card_erase_of_mem hroot2, hdeg_x] at hbij
        have hpos : 1 ≤ (H.neighborFinset (C i)).card := Finset.card_pos.mpr ⟨B i, hBi_mem⟩
        have hposd : 1 ≤ d := hdeg_x ▸ Finset.card_pos.mpr ⟨_, hroot2⟩
        omega
      · have hbij : (H.neighborFinset x).card = (G.neighborFinset (τ (cavEmb n x))).card := by
          refine Finset.card_nbij (fun y => τ (cavEmb n y)) ?_
            (fun _ _ _ _ h => (cavEmb n).injective (τ.injective h)) ?_
          · intro y hy
            rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢
            rcases hy.2 with hGadj | ⟨k, ⟨hk1, _⟩ | ⟨hk1, _⟩⟩
            · exact hGadj
            · exact False.elim (hB ⟨k, hk1.symm⟩)
            · exact False.elim (hC ⟨k, hk1.symm⟩)
          · intro w hw
            rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
            have hw1 : τ.symm w ≠ cavRoot1 hn := fun h => hB ((hBiff x).mp (by
              have : w = τ (cavRoot1 hn) := by rw [← h, τ.apply_symm_apply]
              exact (this ▸ hw).symm))
            have hw2 : τ.symm w ≠ cavRoot2 hn := fun h => hC ((hCiff x).mp (by
              have : w = τ (cavRoot2 hn) := by rw [← h, τ.apply_symm_apply]
              exact (this ▸ hw).symm))
            have hlt : (τ.symm w).1 < n - 2 := by
              by_contra hge; exact hw2 (eq_cavRoot2_of_not_lt hn hge hw1)
            have heq_w : τ (cavEmb n ⟨(τ.symm w).1, hlt⟩) = w := by
              have : cavEmb n ⟨(τ.symm w).1, hlt⟩ = τ.symm w := Fin.ext rfl
              rw [this, τ.apply_symm_apply]
            refine ⟨⟨(τ.symm w).1, hlt⟩, ?_, heq_w⟩
            rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
            exact hmap _ (heq_w.symm ▸ hw)
        rw [hbij, hdeg_x]
  exact ⟨hreg, hadj_e, hsum_inj, hcross_e⟩

/-- Applying `cavityInverse` to a marked pair `(H, e) ∈ A_{n-2}` and relabeling by `τ.symm`
yields a valid coupled tuple `(G, τ, B, C)` whose forward cavity graph recovers `H`. -/
theorem cavityInverse_valid {d n : ℕ} (hn : 2 ≤ n) {H : SimpleGraph (Fin (n - 2))}
    {e : Fin d → Fin (n - 2) × Fin (n - 2)} (hM : IsCavityMarked H e) (τ : Equiv.Perm (Fin n)) :
    let G := (cavityInverse hn H e).comap τ.symm
    G ∈ regGraphs d n ∧ τ ∈ validPerms hn G ∧
      (fun i => (e i).1, fun i => (e i).2) ∈ validBC hn G τ ∧
      cavityGraph G τ (fun i => (e i).1) (fun i => (e i).2) = H := by
  classical
  rcases hM with ⟨hHreg, hadj, hinj, hcross⟩
  have hdegH := mem_regGraphs_iff_card.mp (mem_regGraphs.mpr hHreg)
  have hBinj : Function.Injective (fun i => (e i).1) := fun i j h => Sum.inl.inj (hinj h)
  have hCinj : Function.Injective (fun i => (e i).2) := fun i j h => Sum.inr.inj (hinj h)
  have hBCne : ∀ i j : Fin d, (e i).1 ≠ (e j).2 := fun i j h => by
    have := hinj (a₁ := Sum.inl i) (a₂ := Sum.inr j) h; cases this
  set G0 := cavityInverse hn H e
  have hG0_reg : G0 ∈ regGraphs d n := by
    rw [mem_regGraphs_iff_card]; intro x
    by_cases hx : x.1 < n - 2
    · set u : Fin (n - 2) := ⟨x.1, hx⟩
      by_cases hB : ∃ i, (e i).1 = u
      · rcases hB with ⟨i, hi⟩
        have hr1 : cavRoot1 hn ∈ G0.neighborFinset x := by
          rw [SimpleGraph.mem_neighborFinset]
          have hnr1 : ¬ (cavRoot1 hn).1 < n - 2 := by simp [cavRoot1]
          simp only [G0, cavityInverse, hx, hnr1, ↓reduceDIte, ↓reduceIte]
          exact ⟨i, hi⟩
        have hC_mem : (e i).2 ∈ H.neighborFinset u :=
          (H.mem_neighborFinset _ _).mpr (hi ▸ hadj i)
        have hbij : ((G0.neighborFinset x).erase (cavRoot1 hn)).card =
            ((H.neighborFinset u).erase (e i).2).card := by
          refine Finset.card_nbij
            (fun y => if hy : y.1 < n - 2 then ⟨y.1, hy⟩ else (e i).2) ?_ ?_ ?_
          · intro y hy
            rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
            by_cases hy_lt : y.1 < n - 2
            · simp only [hy_lt, ↓reduceDIte, Finset.mem_coe, Finset.mem_erase,
                SimpleGraph.mem_neighborFinset]
              have hxy := hy.2; simp only [G0, cavityInverse, hx, hy_lt, ↓reduceDIte] at hxy
              exact ⟨fun heq => hxy.2 ⟨i, .inl ⟨hi.symm, heq⟩⟩, hxy.1⟩
            · have hy_r2 : y = cavRoot2 hn := eq_cavRoot2_of_not_lt hn hy_lt hy.1
              have hxy := hy.2
              simp only [G0, cavityInverse, hx, hy_lt, ↓reduceDIte] at hxy
              simp only [hy_r2, (cavRoot_ne hn).symm, ↓reduceIte] at hxy
              rcases hxy with ⟨j, hj⟩; exact False.elim (hBCne i j (hi.trans hj.symm))
          · intro y₁ hy₁ y₂ hy₂ heq
            rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
            have h1 : y₁.1 < n - 2 := by
              by_contra hge
              have hr2 := eq_cavRoot2_of_not_lt hn hge hy₁.1
              have hxy := hy₁.2
              simp only [G0, cavityInverse, hx, hge, ↓reduceDIte] at hxy
              simp only [hr2, (cavRoot_ne hn).symm, ↓reduceIte] at hxy
              rcases hxy with ⟨j, hj⟩; exact hBCne i j (hi.trans hj.symm)
            have h2 : y₂.1 < n - 2 := by
              by_contra hge
              have hr2 := eq_cavRoot2_of_not_lt hn hge hy₂.1
              have hxy := hy₂.2
              simp only [G0, cavityInverse, hx, hge, ↓reduceDIte] at hxy
              simp only [hr2, (cavRoot_ne hn).symm, ↓reduceIte] at hxy
              rcases hxy with ⟨j, hj⟩; exact hBCne i j (hi.trans hj.symm)
            simp only [h1, h2, ↓reduceDIte] at heq
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro v hv
            rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hv
            have hv_lt : (cavEmb n v).1 < n - 2 := v.2
            refine ⟨cavEmb n v, ?_, by simp only [hv_lt, ↓reduceDIte]; exact Fin.ext rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
            refine ⟨(cavEmb_ne_roots hn v).1, ?_⟩
            simp only [G0, cavityInverse, hx, hv_lt, ↓reduceDIte]
            have hv_eq : (⟨(cavEmb n v).1, hv_lt⟩ : Fin (n - 2)) = v := Fin.ext rfl
            rw [hv_eq]
            refine ⟨hv.2, fun ⟨j, hj⟩ => ?_⟩
            rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, _⟩
            · exact hv.1 (hj2.trans (congrArg (Prod.snd ∘ e) (hBinj (hj1.symm.trans hi.symm))))
            · exact hBCne i j (hi.trans hj1)
        rw [Finset.card_erase_of_mem hr1, Finset.card_erase_of_mem hC_mem, hdegH u] at hbij
        have hpos1 : 1 ≤ (G0.neighborFinset x).card := Finset.card_pos.mpr ⟨_, hr1⟩
        have hposd : 1 ≤ d := hdegH u ▸ Finset.card_pos.mpr ⟨_, hC_mem⟩
        omega
      · by_cases hC : ∃ i, (e i).2 = u
        · rcases hC with ⟨i, hi⟩
          have hr2 : cavRoot2 hn ∈ G0.neighborFinset x := by
            rw [SimpleGraph.mem_neighborFinset]
            have hnr2 : ¬ (cavRoot2 hn).1 < n - 2 := by simp [cavRoot2]; omega
            simp only [G0, cavityInverse, hx, hnr2, ↓reduceDIte, (cavRoot_ne hn).symm, ↓reduceIte]
            exact ⟨i, hi⟩
          have hB_mem : (e i).1 ∈ H.neighborFinset u :=
            (H.mem_neighborFinset _ _).mpr (hi ▸ hadj i).symm
          have hbij : ((G0.neighborFinset x).erase (cavRoot2 hn)).card =
              ((H.neighborFinset u).erase (e i).1).card := by
            refine Finset.card_nbij
              (fun y => if hy : y.1 < n - 2 then ⟨y.1, hy⟩ else (e i).1) ?_ ?_ ?_
            · intro y hy
              rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
              by_cases hy_lt : y.1 < n - 2
              · simp only [hy_lt, ↓reduceDIte, Finset.mem_coe, Finset.mem_erase,
                  SimpleGraph.mem_neighborFinset]
                have hxy := hy.2; simp only [G0, cavityInverse, hx, hy_lt, ↓reduceDIte] at hxy
                exact ⟨fun heq => hxy.2 ⟨i, .inr ⟨hi.symm, heq⟩⟩, hxy.1⟩
              · have hy_r1 : y = cavRoot1 hn := by
                  by_contra hne; exact hy.1 (eq_cavRoot2_of_not_lt hn hy_lt hne)
                have hxy := hy.2
                simp only [G0, cavityInverse, hx, hy_lt, ↓reduceDIte] at hxy
                simp only [hy_r1, ↓reduceIte] at hxy
                rcases hxy with ⟨j, hj⟩; exact False.elim (hBCne j i (hj.trans hi.symm))
            · intro y₁ hy₁ y₂ hy₂ heq
              rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
              have h1 : y₁.1 < n - 2 := by
                by_contra hge
                have hr1 : y₁ = cavRoot1 hn := by
                  by_contra hne; exact hy₁.1 (eq_cavRoot2_of_not_lt hn hge hne)
                have hxy := hy₁.2
                simp only [G0, cavityInverse, hx, hge, ↓reduceDIte] at hxy
                simp only [hr1, ↓reduceIte] at hxy
                rcases hxy with ⟨j, hj⟩; exact hBCne j i (hj.trans hi.symm)
              have h2 : y₂.1 < n - 2 := by
                by_contra hge
                have hr1 : y₂ = cavRoot1 hn := by
                  by_contra hne; exact hy₂.1 (eq_cavRoot2_of_not_lt hn hge hne)
                have hxy := hy₂.2
                simp only [G0, cavityInverse, hx, hge, ↓reduceDIte] at hxy
                simp only [hr1, ↓reduceIte] at hxy
                rcases hxy with ⟨j, hj⟩; exact hBCne j i (hj.trans hi.symm)
              simp only [h1, h2, ↓reduceDIte] at heq
              exact Fin.ext (by simpa using congrArg Fin.val heq)
            · intro v hv
              rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hv
              have hv_lt : (cavEmb n v).1 < n - 2 := v.2
              refine ⟨cavEmb n v, ?_, by simp only [hv_lt, ↓reduceDIte]; exact Fin.ext rfl⟩
              rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
              refine ⟨(cavEmb_ne_roots hn v).2, ?_⟩
              simp only [G0, cavityInverse, hx, hv_lt, ↓reduceDIte]
              have hv_eq : (⟨(cavEmb n v).1, hv_lt⟩ : Fin (n - 2)) = v := Fin.ext rfl
              rw [hv_eq]
              refine ⟨hv.2, fun ⟨j, hj⟩ => ?_⟩
              rcases hj with ⟨hj1, _⟩ | ⟨hj1, hj2⟩
              · exact hBCne j i (hj1.symm.trans hi.symm)
              · exact hv.1 (hj2.trans
                  (congrArg (Prod.fst ∘ e) (hCinj (hj1.symm.trans hi.symm))))
          rw [Finset.card_erase_of_mem hr2, Finset.card_erase_of_mem hB_mem, hdegH u] at hbij
          have hpos1 : 1 ≤ (G0.neighborFinset x).card := Finset.card_pos.mpr ⟨_, hr2⟩
          have hposd : 1 ≤ d := hdegH u ▸ Finset.card_pos.mpr ⟨_, hB_mem⟩
          omega
        · have hbij : (G0.neighborFinset x).card = (H.neighborFinset u).card := by
            refine Finset.card_nbij (fun y => if hy : y.1 < n - 2 then ⟨y.1, hy⟩ else u) ?_ ?_ ?_
            · intro y hy
              rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy
              by_cases hy_lt : y.1 < n - 2
              · simp only [hy_lt, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
                simp only [G0, cavityInverse, hx, hy_lt, ↓reduceDIte] at hy; exact hy.1
              · simp only [G0, cavityInverse, hx, hy_lt, ↓reduceDIte] at hy
                split_ifs at hy
                · exact False.elim (hB hy)
                · exact False.elim (hC hy)
            · intro y₁ hy₁ y₂ hy₂ heq
              rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
              have h1 : y₁.1 < n - 2 := by
                by_contra hge; simp only [G0, cavityInverse, hx, hge, ↓reduceDIte] at hy₁
                split_ifs at hy₁
                · exact hB hy₁
                · exact hC hy₁
              have h2 : y₂.1 < n - 2 := by
                by_contra hge; simp only [G0, cavityInverse, hx, hge, ↓reduceDIte] at hy₂
                split_ifs at hy₂
                · exact hB hy₂
                · exact hC hy₂
              simp only [h1, h2, ↓reduceDIte] at heq
              exact Fin.ext (by simpa using congrArg Fin.val heq)
            · intro v hv
              rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv
              have hv_lt : (cavEmb n v).1 < n - 2 := v.2
              refine ⟨cavEmb n v, ?_, by simp only [hv_lt, ↓reduceDIte]; exact Fin.ext rfl⟩
              rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
              simp only [G0, cavityInverse, hx, hv_lt, ↓reduceDIte]
              have hv_eq : (⟨(cavEmb n v).1, hv_lt⟩ : Fin (n - 2)) = v := Fin.ext rfl
              rw [hv_eq]
              refine ⟨hv, fun ⟨j, hj⟩ => ?_⟩
              rcases hj with ⟨hj1, _⟩ | ⟨hj1, _⟩
              · exact hB ⟨j, hj1.symm⟩
              · exact hC ⟨j, hj1.symm⟩
          rw [hbij, hdegH u]
    · by_cases hx1 : x = cavRoot1 hn
      · subst hx1
        have hEq : G0.neighborFinset (cavRoot1 hn) = Finset.univ.image fun i : Fin d =>
            cavEmb n (e i).1 := by
          ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ,
            true_and]
          have hnr1 : ¬ (cavRoot1 hn).1 < n - 2 := by simp [cavRoot1]
          simp only [G0, cavityInverse, hnr1, ↓reduceDIte]
          by_cases hy : y.1 < n - 2
          · simp only [hy, ↓reduceDIte, ↓reduceIte]
            exact ⟨fun ⟨i, hi⟩ => ⟨i, Fin.ext (by simp [cavEmb_val, hi])⟩,
              fun ⟨i, hi⟩ => ⟨i, Fin.ext (by simpa [cavEmb_val] using congrArg Fin.val hi)⟩⟩
          · simp only [hy, ↓reduceDIte, false_iff, not_exists]
            intro i hi; exact hy (by rw [← hi]; exact (e i).1.2)
        rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => hBinj ((cavEmb n).injective h)),
          Finset.card_univ, Fintype.card_fin]
      · have hx2 : x = cavRoot2 hn := eq_cavRoot2_of_not_lt hn hx hx1
        subst hx2
        have hEq : G0.neighborFinset (cavRoot2 hn) = Finset.univ.image fun i : Fin d =>
            cavEmb n (e i).2 := by
          ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ,
            true_and]
          have hnr2 : ¬ (cavRoot2 hn).1 < n - 2 := by simp [cavRoot2]; omega
          simp only [G0, cavityInverse, hnr2, ↓reduceDIte]
          by_cases hy : y.1 < n - 2
          · simp only [hy, ↓reduceDIte, (cavRoot_ne hn).symm, ↓reduceIte]
            exact ⟨fun ⟨i, hi⟩ => ⟨i, Fin.ext (by simp [cavEmb_val, hi])⟩,
              fun ⟨i, hi⟩ => ⟨i, Fin.ext (by simpa [cavEmb_val] using congrArg Fin.val hi)⟩⟩
          · simp only [hy, ↓reduceDIte, false_iff, not_exists]
            intro i hi; exact hy (by rw [← hi]; exact (e i).2.2)
        rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => hCinj ((cavEmb n).injective h)),
          Finset.card_univ, Fintype.card_fin]
  have hG0_dist : DistGeFour G0 (cavRoot1 hn) (cavRoot2 hn) := by
    have hnr1 : ¬ (cavRoot1 hn).1 < n - 2 := by simp [cavRoot1]
    have hnr2 : ¬ (cavRoot2 hn).1 < n - 2 := by simp [cavRoot2]; omega
    refine ⟨cavRoot_ne hn, by simp only [G0, cavityInverse, hnr1, hnr2, ↓reduceDIte]; exact id,
      ?_, ?_⟩
    · intro b hb1 hb2
      by_cases hb : b.1 < n - 2
      · simp only [G0, cavityInverse, hnr1, hnr2, hb, ↓reduceDIte, ↓reduceIte,
          (cavRoot_ne hn).symm] at hb1 hb2
        rcases hb1 with ⟨i, hi⟩; rcases hb2 with ⟨j, hj⟩
        exact hBCne i j (hi.trans hj.symm)
      · simp only [G0, cavityInverse, hnr1, hb, ↓reduceDIte] at hb1
    · intro b c hb hc hbc
      by_cases hb' : b.1 < n - 2 <;> by_cases hc' : c.1 < n - 2
      · simp only [G0, cavityInverse, hnr1, hnr2, hb', hc', ↓reduceDIte, ↓reduceIte,
          (cavRoot_ne hn).symm] at hb hc hbc
        rcases hb with ⟨i, hi⟩; rcases hc with ⟨j, hj⟩
        by_cases hij : i = j
        · subst hij; exact hbc.2 ⟨i, .inl ⟨hi.symm, hj.symm⟩⟩
        · exact hcross i j hij (hi ▸ hj ▸ hbc.1)
      · simp only [G0, cavityInverse, hnr2, hc', ↓reduceDIte] at hc
      · simp only [G0, cavityInverse, hnr1, hb', ↓reduceDIte] at hb
      · simp only [G0, cavityInverse, hnr1, hb', ↓reduceDIte] at hb
  set G := G0.comap τ.symm
  have hG_reg : G ∈ regGraphs d n := by
    rw [mem_regGraphs_iff_card]; intro v
    have hbij : (G.neighborFinset v).card = (G0.neighborFinset (τ.symm v)).card :=
      Finset.card_nbij τ.symm (fun w hw => by
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw)
        (fun _ _ _ _ h => τ.symm.injective h)
        (fun u hu => ⟨τ u, by
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
          simp [G, hu], τ.symm_apply_apply u⟩)
    rw [hbij, mem_regGraphs_iff_card.mp hG0_reg]
  have hτ_valid : τ ∈ validPerms hn G := by
    rw [validPerms, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun h => hG0_dist.1 (τ.injective h), by simpa [G] using hG0_dist.2.1,
      fun b hb1 hb2 => hG0_dist.2.2.1 (τ.symm b) (by simpa [G] using hb1) (by simpa [G] using hb2),
      fun b c hb hc hbc => hG0_dist.2.2.2 (τ.symm b) (τ.symm c)
        (by simpa [G] using hb) (by simpa [G] using hc) (by simpa [G] using hbc)⟩
  have hBC_valid : (fun i => (e i).1, fun i => (e i).2) ∈ validBC hn G τ := by
    rw [validBC, Finset.mem_filter]
    have hnr1 : ¬ (cavRoot1 hn).1 < n - 2 := by simp [cavRoot1]
    have hnr2 : ¬ (cavRoot2 hn).1 < n - 2 := by simp [cavRoot2]; omega
    refine ⟨Finset.mem_univ _, hBinj, fun x => ?_, hCinj, fun x => ?_⟩
    · have hx_lt : (cavEmb n x).1 < n - 2 := x.2
      simp only [G, G0, SimpleGraph.comap_adj, Equiv.symm_apply_apply, cavityInverse, hnr1, hx_lt,
        ↓reduceDIte, ↓reduceIte]
      have hx_eq : (⟨(cavEmb n x).1, hx_lt⟩ : Fin (n - 2)) = x := Fin.ext rfl
      rw [hx_eq]
    · have hx_lt : (cavEmb n x).1 < n - 2 := x.2
      simp only [G, G0, SimpleGraph.comap_adj, Equiv.symm_apply_apply, cavityInverse, hnr2, hx_lt,
        ↓reduceDIte, (cavRoot_ne hn).symm, ↓reduceIte]
      have hx_eq : (⟨(cavEmb n x).1, hx_lt⟩ : Fin (n - 2)) = x := Fin.ext rfl
      rw [hx_eq]
  have hG'_eq : cavityGraph G τ (fun i => (e i).1) (fun i => (e i).2) = H := by
    ext x y
    have hx_lt : (cavEmb n x).1 < n - 2 := x.2
    have hy_lt : (cavEmb n y).1 < n - 2 := y.2
    simp only [cavityGraph, G, G0, SimpleGraph.comap_adj, Equiv.symm_apply_apply, cavityInverse,
      hx_lt, hy_lt, ↓reduceDIte]
    have hx_eq : (⟨(cavEmb n x).1, hx_lt⟩ : Fin (n - 2)) = x := Fin.ext rfl
    have hy_eq : (⟨(cavEmb n y).1, hy_lt⟩ : Fin (n - 2)) = y := Fin.ext rfl
    rw [hx_eq, hy_eq]
    constructor
    · rintro ⟨_, ⟨hH, _⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
      · exact hH
      · exact hadj i
      · exact (hadj i).symm
    · intro hH
      refine ⟨H.ne_of_adj hH, ?_⟩
      by_cases he : ∃ i : Fin d, (x = (e i).1 ∧ y = (e i).2) ∨ (x = (e i).2 ∧ y = (e i).1)
      · exact .inr he
      · exact .inl ⟨hH, he⟩
  exact ⟨hG_reg, hτ_valid, hBC_valid, hG'_eq⟩

/-- Any valid coupled tuple `(G, τ, B, C)` is recovered by applying `cavityInverse` to
`(cavityGraph G τ B C, (B, C))` and relabeling by `τ.symm`. -/
theorem cavityInverse_recover {d n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ validPerms hn G) {B C : Fin d → Fin (n - 2)}
    (hBC : (B, C) ∈ validBC hn G τ) :
    G = (cavityInverse hn (cavityGraph G τ B C) (fun i => (B i, C i))).comap τ.symm := by
  classical
  have hdist : DistGeFour G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) := (Finset.mem_filter.mp hτ).2
  rcases (Finset.mem_filter.mp hBC).2 with ⟨_, hBiff, _, hCiff⟩
  have hno_cross : ∀ i j : Fin d, ¬ G.Adj (τ (cavEmb n (B i))) (τ (cavEmb n (C j))) := fun i j =>
    hdist.2.2.2 _ _ ((hBiff (B i)).mpr ⟨i, rfl⟩) ((hCiff (C j)).mpr ⟨j, rfl⟩)
  ext u v
  rw [SimpleGraph.comap_adj]
  set x := τ.symm u; set y := τ.symm v
  have hu : u = τ x := (τ.apply_symm_apply u).symm
  have hv : v = τ y := (τ.apply_symm_apply v).symm
  conv_lhs => rw [hu, hv]
  by_cases hx : x.1 < n - 2 <;> by_cases hy : y.1 < n - 2
  · simp only [cavityInverse, hx, hy, ↓reduceDIte, cavityGraph]
    have hx' : cavEmb n ⟨x.1, hx⟩ = x := Fin.ext rfl
    have hy' : cavEmb n ⟨y.1, hy⟩ = y := Fin.ext rfl
    rw [hx', hy']
    constructor
    · intro hadj
      refine ⟨⟨fun h => G.loopless.irrefl _
        (by rw [← hx', ← hy', congrArg (cavEmb n) h] at hadj; exact hadj), .inl hadj⟩,
        fun ⟨i, hi⟩ => ?_⟩
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hno_cross i i (by rw [← h1, ← h2, hx', hy']; exact hadj)
      · exact hno_cross i i (by rw [← h1, ← h2, hx', hy']; exact hadj.symm)
    · rintro ⟨⟨_, hG | he⟩, hne⟩
      · exact hG
      · exact False.elim (hne he)
  · simp only [cavityInverse, hx, hy, ↓reduceDIte]
    by_cases hy1 : y = cavRoot1 hn
    · simp only [hy1, ↓reduceIte]
      rw [G.adj_comm]
      have h := hBiff ⟨x.1, hx⟩
      rwa [show cavEmb n ⟨x.1, hx⟩ = x from Fin.ext rfl] at h
    · have hy2 : y = cavRoot2 hn := eq_cavRoot2_of_not_lt hn hy hy1
      simp only [hy1, ↓reduceIte]
      rw [hy2, G.adj_comm]
      have h := hCiff ⟨x.1, hx⟩
      rwa [show cavEmb n ⟨x.1, hx⟩ = x from Fin.ext rfl] at h
  · simp only [cavityInverse, hx, hy, ↓reduceDIte]
    by_cases hx1 : x = cavRoot1 hn
    · simp only [hx1, ↓reduceIte]
      have h := hBiff ⟨y.1, hy⟩
      rwa [show cavEmb n ⟨y.1, hy⟩ = y from Fin.ext rfl] at h
    · have hx2 : x = cavRoot2 hn := eq_cavRoot2_of_not_lt hn hx hx1
      simp only [hx1, ↓reduceIte]
      rw [hx2]
      have h := hCiff ⟨y.1, hy⟩
      rwa [show cavEmb n ⟨y.1, hy⟩ = y from Fin.ext rfl] at h
  · simp only [cavityInverse, hx, hy, ↓reduceDIte, iff_false]
    by_cases hx1 : x = cavRoot1 hn <;> by_cases hy1 : y = cavRoot1 hn
    · rw [hx1, hy1]; exact G.loopless.irrefl _
    · rw [hx1, eq_cavRoot2_of_not_lt hn hy hy1]; exact hdist.2.1
    · rw [hy1, eq_cavRoot2_of_not_lt hn hx hx1]; exact fun h => hdist.2.1 h.symm
    · rw [eq_cavRoot2_of_not_lt hn hx hx1, eq_cavRoot2_of_not_lt hn hy hy1]
      exact G.loopless.irrefl _

/-- For distinct `u ≠ v : Fin n`, exactly `(n - 2)!` permutations map the two cavity roots
to `(u, v)`. -/
theorem card_perms_root_pair {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    #(Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
      τ (cavRoot1 hn) = u ∧ τ (cavRoot2 hn) = v) = (n - 2).factorial := by
  classical
  let fiber (a b : Fin n) := Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
    τ (cavRoot1 hn) = a ∧ τ (cavRoot2 hn) = b
  have hconst : ∀ a b : Fin n, a ≠ b → #(fiber a b) = #(fiber (cavRoot1 hn) (cavRoot2 hn)) := by
    intro a b hab
    have hswap : ∃ σ : Equiv.Perm (Fin n), σ (cavRoot1 hn) = a ∧ σ (cavRoot2 hn) = b := by
      let σ₁ := Equiv.swap (cavRoot1 hn) a
      have hne : σ₁ (cavRoot2 hn) ≠ a := by
        intro h
        exact cavRoot_ne hn (σ₁.injective (h.trans (Equiv.swap_apply_left _ _).symm).symm)
      let σ₂ := Equiv.swap (σ₁ (cavRoot2 hn)) b
      refine ⟨σ₂ * σ₁, ?_, ?_⟩
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₁, Equiv.swap_apply_left, σ₂]
        exact Equiv.swap_apply_of_ne_of_ne hne.symm hab
      · simp [σ₂, Equiv.swap_apply_left]
    rcases hswap with ⟨σ, hσ1, hσ2⟩
    refine Finset.card_nbij (fun τ => σ.symm * τ) ?_ (fun _ _ _ _ h => mul_left_cancel h) ?_
    · intro τ hτ
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2 with ⟨h1, h2⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [h1, ← hσ1], by simp [h2, ← hσ2]⟩)
    · intro τ hτ
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2 with ⟨h1, h2⟩
      exact ⟨σ * τ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [h1, hσ1], by simp [h2, hσ2]⟩), Equiv.ext fun x => by simp⟩
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2
  have hpairs_card : pairs.card = n * (n - 1) := by
    have hdiag : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card = n := by
      have : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2) =
          Finset.univ.image fun x : Fin n => (x, x) := by ext ⟨a, b⟩; simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ,
        Fintype.card_fin]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p => p.1 = p.2)
    rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    have hne_eq :
        ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => ¬ p.1 = p.2) = pairs := rfl
    rw [hne_eq] at htot
    have hmul : n * n = n + n * (n - 1) := by
      have h1 : n = 1 + (n - 1) := by omega
      conv_lhs => rw [h1, mul_add]
      rw [mul_one, ← h1]
    omega
  have hsum : n.factorial = pairs.card * #(fiber (cavRoot1 hn) (cavRoot2 hn)) := by
    have htot : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ∑ p ∈ pairs, #(fiber p.1 p.2) :=
      Finset.card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm (Fin n) =>
        (τ (cavRoot1 hn), τ (cavRoot2 hn))) fun τ _ =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => cavRoot_ne hn (τ.injective h)⟩
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htot
    rw [htot, Finset.sum_congr rfl fun p hp => hconst p.1 p.2 (Finset.mem_filter.mp hp).2,
      Finset.sum_const, smul_eq_mul]
  have hfact : n.factorial = n * (n - 1) * (n - 2).factorial := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 2 k]
    simp [Nat.factorial_succ]; ring
  rw [hpairs_card, hfact] at hsum
  have hpos : 0 < n * (n - 1) := mul_pos (by omega) (by omega)
  rw [hconst u v huv]
  exact (Nat.eq_of_mul_eq_mul_left hpos hsum).symm

/-- In a simple `d`-regular graph on `Fin n`, at most `n (1 + d + d^2 + d^3)` ordered vertex
pairs fail `DistGeFour`. -/
theorem card_not_distGeFour_pairs_le {d n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regGraphs d n) :
    open scoped Classical in
    #((Finset.univ : Finset (Fin n × Fin n)).filter fun p => ¬ DistGeFour G p.1 p.2) ≤
      n * (1 + d + d ^ 2 + d ^ 3) := by
  classical
  have hdeg := mem_regGraphs_iff_card.mp hG
  have hbad_u : ∀ u : Fin n,
      #(Finset.univ.filter fun v : Fin n => ¬ DistGeFour G u v) ≤ 1 + d + d ^ 2 + d ^ 3 := by
    intro u
    let S0 : Finset (Fin n) := {u}
    let S1 : Finset (Fin n) := G.neighborFinset u
    let S2 : Finset (Fin n) := S1.biUnion fun b => G.neighborFinset b
    let S3 : Finset (Fin n) := S2.biUnion fun c => G.neighborFinset c
    have hsub : Finset.univ.filter (fun v : Fin n => ¬ DistGeFour G u v) ⊆
        S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
      intro v hv
      have hnd := (Finset.mem_filter.mp hv).2
      simp only [DistGeFour, not_and, not_not, not_forall] at hnd
      by_cases h0 : u = v
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr h0.symm)
      · by_cases h1 : G.Adj u v
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            ((G.mem_neighborFinset u v).mpr h1))
        · by_cases h2 : ∃ b, G.Adj u b ∧ G.Adj b v
          · rcases h2 with ⟨b, h1b, h2b⟩
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨b, (G.mem_neighborFinset u b).mpr h1b,
                (G.mem_neighborFinset b v).mpr h2b⟩)))
          · push Not at h2
            rcases hnd h0 h1 h2 with ⟨b, c, hub, hvc, hbc⟩
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨c, Finset.mem_biUnion.mpr ⟨b,
                (G.mem_neighborFinset u b).mpr hub, (G.mem_neighborFinset b c).mpr hbc⟩,
                (G.mem_neighborFinset c v).mpr hvc.symm⟩)))
    have hS0 : S0.card ≤ 1 := by simp [S0]
    have hS1 : S1.card = d := hdeg u
    have hS2 : S2.card ≤ d ^ 2 := by
      calc S2.card ≤ ∑ b ∈ S1, (G.neighborFinset b).card := Finset.card_biUnion_le
        _ = d ^ 2 := by simp [hdeg, hS1, sq]
    have hS3 : S3.card ≤ d ^ 3 := by
      calc S3.card ≤ ∑ c ∈ S2, (G.neighborFinset c).card := Finset.card_biUnion_le
        _ = S2.card * d := by simp [hdeg]
        _ ≤ d ^ 2 * d := Nat.mul_le_mul_right d hS2
        _ = d ^ 3 := by ring
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
      have := Finset.card_union_le S1 (S2 ∪ S3); have := Finset.card_union_le S2 S3; omega))
  have hsub : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => ¬ DistGeFour G p.1 p.2) ⊆
      Finset.univ.biUnion fun u : Fin n =>
        (Finset.univ.filter fun v : Fin n => ¬ DistGeFour G u v).image fun v => (u, v) := by
    intro ⟨u, v⟩ hp
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩⟩
  have hcalc : #((Finset.univ : Finset (Fin n × Fin n)).filter fun p => ¬ DistGeFour G p.1 p.2) ≤
      n * (1 + d + d ^ 2 + d ^ 3) :=
    calc #((Finset.univ : Finset (Fin n × Fin n)).filter fun p => ¬ DistGeFour G p.1 p.2)
        ≤ ∑ u : Fin n, #((Finset.univ.filter fun v : Fin n => ¬ DistGeFour G u v).image
            fun v => (u, v)) := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin n, (1 + d + d ^ 2 + d ^ 3) := Finset.sum_le_sum fun u _ => by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; exact hbad_u u
      _ = n * (1 + d + d ^ 2 + d ^ 3) := by simp
  convert hcalc

/-- The cardinality of `validPerms hn G` equals `#(goodPairs) * (n - 2)!`. -/
theorem card_validPerms_eq_goodPairs {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    open scoped Classical in
    #(validPerms hn G) =
      #((Finset.univ : Finset (Fin n × Fin n)).filter fun p => DistGeFour G p.1 p.2) *
        (n - 2).factorial := by
  classical
  let goodPairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => DistGeFour G p.1 p.2
  have hfib : #(validPerms hn G) = ∑ p ∈ goodPairs,
      #(Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        τ (cavRoot1 hn) = p.1 ∧ τ (cavRoot2 hn) = p.2) := by
    rw [Finset.card_eq_sum_card_fiberwise (s := validPerms hn G)
      (f := fun τ : Equiv.Perm (Fin n) => (τ (cavRoot1 hn), τ (cavRoot2 hn)))
      (t := goodPairs) fun τ hτ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2⟩]
    refine Finset.sum_congr rfl fun p hp => congrArg Finset.card (by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, validPerms, Prod.ext_iff]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨by rw [h1, h2]; exact (Finset.mem_filter.mp hp).2, h1, h2⟩⟩)
  have hres : #(validPerms hn G) = goodPairs.card * (n - 2).factorial := by
    rw [hfib, Finset.sum_congr rfl fun p hp =>
        card_perms_root_pair hn (Finset.mem_filter.mp hp).2.1,
      Finset.sum_const, smul_eq_mul]
  convert hres

/-- Two-sided cardinality bounds on `validPerms hn G` for every simple `d`-regular graph `G`. -/
theorem card_validPerms_bounds {d n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G ∈ regGraphs d n) :
    n.factorial - n * (1 + d + d ^ 2 + d ^ 3) * (n - 2).factorial ≤ #(validPerms hn G) ∧
      #(validPerms hn G) ≤ n.factorial := by
  classical
  refine ⟨?_, by
    simpa [Fintype.card_perm, Fintype.card_fin] using Finset.card_le_univ (validPerms hn G)⟩
  let goodPairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => DistGeFour G p.1 p.2
  let badPairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => ¬ DistGeFour G p.1 p.2
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p => DistGeFour G p.1 p.2)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have hbad : badPairs.card ≤ n * (1 + d + d ^ 2 + d ^ 3) := by
    convert card_not_distGeFour_pairs_le hG
  have hfact : n.factorial = n * (n - 1) * (n - 2).factorial := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 2 k]
    simp [Nat.factorial_succ]; ring
  have hle : n * (n - 1) ≤ goodPairs.card + n * (1 + d + d ^ 2 + d ^ 3) := by
    have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    change goodPairs.card + badPairs.card = n * n at htot
    omega
  have hvp_eq : #(validPerms hn G) = goodPairs.card * (n - 2).factorial := by
    convert card_validPerms_eq_goodPairs hn G
  rw [hvp_eq, hfact]
  have hmul := Nat.mul_le_mul_right (n - 2).factorial hle
  rw [Nat.add_mul] at hmul; omega

private lemma validBC_factor_card {d n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G ∈ regGraphs d n) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ validPerms hn G)
    (r : Fin n) (hr : r = cavRoot1 hn ∨ r = cavRoot2 hn) :
    open scoped Classical in
    let S : Finset (Fin (n - 2)) := Finset.univ.filter fun x => G.Adj (τ r) (τ (cavEmb n x))
    S.card = d ∧
    #(Finset.univ.filter fun f : Fin d → Fin (n - 2) =>
      Function.Injective f ∧ ∀ x : Fin (n - 2), G.Adj (τ r) (τ (cavEmb n x)) ↔ ∃ i, f i = x) =
      d.factorial := by
  classical
  have hdeg := mem_regGraphs_iff_card.mp hG
  have hna : ¬ G.Adj (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) := (Finset.mem_filter.mp hτ).2.2.1
  let S : Finset (Fin (n - 2)) := Finset.univ.filter fun x => G.Adj (τ r) (τ (cavEmb n x))
  have hScard : S.card = d := by
    have hbij : S.card = (G.neighborFinset (τ r)).card := by
      refine Finset.card_nbij (fun x => τ (cavEmb n x))
        (fun x hx => by
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
        (fun _ _ _ _ h => (cavEmb n).injective (τ.injective h)) ?_
      intro w hw
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
      have hw1 : τ.symm w ≠ cavRoot1 hn := fun h => by
        have : w = τ (cavRoot1 hn) := by rw [← h, τ.apply_symm_apply]
        rcases hr with rfl | rfl
        · exact G.loopless.irrefl _ (this ▸ hw)
        · exact hna (this ▸ hw).symm
      have hw2 : τ.symm w ≠ cavRoot2 hn := fun h => by
        have : w = τ (cavRoot2 hn) := by rw [← h, τ.apply_symm_apply]
        rcases hr with rfl | rfl
        · exact hna (this ▸ hw)
        · exact G.loopless.irrefl _ (this ▸ hw)
      have hlt : (τ.symm w).1 < n - 2 := by
        by_contra hge; exact hw2 (eq_cavRoot2_of_not_lt hn hge hw1)
      have heq_w : τ (cavEmb n ⟨(τ.symm w).1, hlt⟩) = w := by
        have : cavEmb n ⟨(τ.symm w).1, hlt⟩ = τ.symm w := Fin.ext rfl
        rw [this, τ.apply_symm_apply]
      exact ⟨⟨(τ.symm w).1, hlt⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        heq_w.symm ▸ hw⟩), heq_w⟩
    rw [hbij, hdeg]
  refine ⟨by convert hScard, ?_⟩
  let eS : Fin d ≃ S := Fintype.equivOfCardEq (by simp [hScard])
  have hbij : (Finset.univ : Finset (Equiv.Perm (Fin d))).card =
      #(Finset.univ.filter fun f : Fin d → Fin (n - 2) =>
        Function.Injective f ∧ ∀ x : Fin (n - 2), G.Adj (τ r) (τ (cavEmb n x)) ↔ ∃ i, f i = x) := by
    refine Finset.card_nbij (fun π : Equiv.Perm (Fin d) => fun i => (eS (π i)).1) ?_ ?_ ?_
    · intro π _
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subtype.val_injective.comp (eS.injective.comp π.injective), fun x => ?_⟩)
      exact ⟨fun hax => ⟨π.symm (eS.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩⟩),
        by simp⟩, fun ⟨i, hi⟩ => hi ▸ (Finset.mem_filter.mp (eS (π i)).2).2⟩
    · intro π₁ _ π₂ _ heq
      exact Equiv.ext fun i => eS.injective (Subtype.ext (congrFun heq i))
    · intro f hf
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2 with ⟨hfinj, hfiff⟩
      let g : Fin d → S := fun i =>
        ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfiff (f i)).mpr ⟨i, rfl⟩⟩⟩
      have hg_bij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr
          ⟨fun _ _ h => hfinj (congrArg Subtype.val h), by simp [hScard]⟩
      refine ⟨(Equiv.ofBijective g hg_bij).trans eS.symm, Finset.mem_coe.mpr (Finset.mem_univ _),
        funext fun i => by simp [g]⟩
  convert (by rw [← hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] :
    #(Finset.univ.filter fun f : Fin d → Fin (n - 2) =>
      Function.Injective f ∧ ∀ x : Fin (n - 2), G.Adj (τ r) (τ (cavEmb n x)) ↔ ∃ i, f i = x) =
      d.factorial)

/-- For every valid `(G, τ)`, there are exactly `(d!)^2` valid neighbor orderings `(B, C)`. -/
theorem card_validBC_eq {d n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G ∈ regGraphs d n) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ validPerms hn G) :
    #(validBC (d := d) hn G τ) = d.factorial ^ 2 := by
  classical
  let F1 := Finset.univ.filter fun f : Fin d → Fin (n - 2) =>
    Function.Injective f ∧
      ∀ x : Fin (n - 2), G.Adj (τ (cavRoot1 hn)) (τ (cavEmb n x)) ↔ ∃ i, f i = x
  let F2 := Finset.univ.filter fun f : Fin d → Fin (n - 2) =>
    Function.Injective f ∧
      ∀ x : Fin (n - 2), G.Adj (τ (cavRoot2 hn)) (τ (cavEmb n x)) ↔ ∃ i, f i = x
  have hprod : validBC (d := d) hn G τ = F1 ×ˢ F2 := by
    ext ⟨B, C⟩; simp [validBC, F1, F2, and_assoc]
  have hF1 : F1.card = d.factorial := by convert (validBC_factor_card hn hG hτ _ (.inl rfl)).2
  have hF2 : F2.card = d.factorial := by convert (validBC_factor_card hn hG hτ _ (.inr rfl)).2
  rw [hprod, Finset.card_product, hF1, hF2, sq]

/-- Averaging a function of `τ (cavEmb n (B i))` over `(B, C) ∈ validBC hn G τ` averages uniformly
over the `d` neighbors of `τ (cavRoot1 hn)` in `G`. -/
theorem avg_validBC_fst {d n : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) {G : SimpleGraph (Fin n)}
    (hG : G ∈ regGraphs d n) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ validPerms hn G)
    (i : Fin d) (f : Fin n → ℝ) [DecidableRel G.Adj] :
    (1 / ((d.factorial : ℝ) ^ 2)) * ∑ p ∈ validBC hn G τ, f (τ (cavEmb n (p.1 i))) =
      (1 / (d : ℝ)) * ∑ w ∈ G.neighborFinset (τ (cavRoot1 hn)), f w := by
  classical
  let S : Finset (Fin (n - 2)) :=
    Finset.univ.filter fun x => G.Adj (τ (cavRoot1 hn)) (τ (cavEmb n x))
  have hScard : S.card = d := by convert (validBC_factor_card hn hG hτ _ (.inl rfl)).1
  let F1 := Finset.univ.filter fun g : Fin d → Fin (n - 2) =>
    Function.Injective g ∧
      ∀ x : Fin (n - 2), G.Adj (τ (cavRoot1 hn)) (τ (cavEmb n x)) ↔ ∃ k, g k = x
  let F2 := Finset.univ.filter fun g : Fin d → Fin (n - 2) =>
    Function.Injective g ∧
      ∀ x : Fin (n - 2), G.Adj (τ (cavRoot2 hn)) (τ (cavEmb n x)) ↔ ∃ k, g k = x
  have hprod : validBC hn G τ = F1 ×ˢ F2 := by ext ⟨B, C⟩; simp [validBC, F1, F2, and_assoc]
  have hF2 : F2.card = d.factorial := by convert (validBC_factor_card hn hG hτ _ (.inr rfl)).2
  let eS : Fin d ≃ S := Fintype.equivOfCardEq (by simp [hScard])
  have hF1_sum : ∑ g ∈ F1, f (τ (cavEmb n (g i))) =
      ∑ π : Equiv.Perm (Fin d), f (τ (cavEmb n (eS (π i)).1)) := by
    refine (Finset.sum_nbij (fun π : Equiv.Perm (Fin d) => fun k => (eS (π k)).1)
      (fun π _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subtype.val_injective.comp (eS.injective.comp π.injective), fun x =>
          ⟨fun hax => ⟨π.symm (eS.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩⟩),
            by simp⟩, fun ⟨k, hk⟩ => hk ▸ (Finset.mem_filter.mp (eS (π k)).2).2⟩⟩))
      (fun _ _ _ _ heq => Equiv.ext fun k => eS.injective (Subtype.ext (congrFun heq k)))
      (fun g hg => by
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2 with ⟨hginj, hgiff⟩
        let h : Fin d → S := fun k =>
          ⟨g k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgiff (g k)).mpr ⟨k, rfl⟩⟩⟩
        have hbij : Function.Bijective h :=
          (Fintype.bijective_iff_injective_and_card h).mpr
            ⟨fun _ _ eq => hginj (congrArg Subtype.val eq), by simp [hScard]⟩
        exact ⟨(Equiv.ofBijective h hbij).trans eS.symm, Finset.mem_coe.mpr (Finset.mem_univ _),
          funext fun k => by simp [h]⟩)
      (fun _ _ => rfl)).symm
  have hfib_card : ∀ j : Fin d,
      #(Finset.univ.filter fun π : Equiv.Perm (Fin d) => π i = j) = (d - 1).factorial := by
    intro j
    have hconst : ∀ a : Fin d,
        #(Finset.univ.filter fun π : Equiv.Perm (Fin d) => π i = a) =
        #(Finset.univ.filter fun π : Equiv.Perm (Fin d) => π i = i) := fun a =>
      Finset.card_nbij (fun π => Equiv.swap a i * π)
        (fun π hπ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : π i = a := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
          simp [this]⟩))
        (fun _ _ _ _ h => mul_left_cancel h)
        (fun π hπ => ⟨Equiv.swap a i * π, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            have : π i = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
            simp [this]⟩), by simp [← mul_assoc]⟩)
    have htot := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
      (t := Finset.univ) (f := fun π : Equiv.Perm (Fin d) => π i) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Finset.sum_congr rfl fun a _ => hconst a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at htot
    have hfact : d.factorial = d * (d - 1).factorial := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, Nat.factorial_succ, ← hd1]
    rw [hfact] at htot; rw [hconst j]
    exact (Nat.eq_of_mul_eq_mul_left (by omega) htot).symm
  have hperm_sum : ∑ π : Equiv.Perm (Fin d), f (τ (cavEmb n (eS (π i)).1)) =
      ((d - 1).factorial : ℝ) * ∑ j : Fin d, f (τ (cavEmb n (eS j).1)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin d) => π i)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2],
      Finset.sum_const, hfib_card j, nsmul_eq_mul]
  have hS_sum : ∑ j : Fin d, f (τ (cavEmb n (eS j).1)) =
      ∑ w ∈ G.neighborFinset (τ (cavRoot1 hn)), f w := by
    rw [Fintype.sum_equiv eS _ (fun s : S => f (τ (cavEmb n s.1))) (fun _ => rfl),
      Finset.sum_coe_sort S (fun x => f (τ (cavEmb n x)))]
    refine Finset.sum_nbij (fun x => τ (cavEmb n x))
      (fun x hx => Finset.mem_coe.mpr ((G.mem_neighborFinset _ _).mpr
        (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2))
      (fun _ _ _ _ h => (cavEmb n).injective (τ.injective h))
      (fun w hw => by
        have hna := (Finset.mem_filter.mp hτ).2.2.1
        have hw' : G.Adj (τ (cavRoot1 hn)) w := (G.mem_neighborFinset _ _).mp (Finset.mem_coe.mp hw)
        have hw1 : τ.symm w ≠ cavRoot1 hn := fun h =>
          G.loopless.irrefl _ ((by rw [← h, τ.apply_symm_apply] : w = τ (cavRoot1 hn)) ▸ hw')
        have hw2 : τ.symm w ≠ cavRoot2 hn := fun h =>
          hna ((by rw [← h, τ.apply_symm_apply] : w = τ (cavRoot2 hn)) ▸ hw')
        have hlt : (τ.symm w).1 < n - 2 := by
          by_contra hge; exact hw2 (eq_cavRoot2_of_not_lt hn hge hw1)
        have heq_w : τ (cavEmb n ⟨(τ.symm w).1, hlt⟩) = w := by
          have : cavEmb n ⟨(τ.symm w).1, hlt⟩ = τ.symm w := Fin.ext rfl
          rw [this, τ.apply_symm_apply]
        exact ⟨⟨(τ.symm w).1, hlt⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          heq_w.symm ▸ hw'⟩), heq_w⟩)
      (fun _ _ => rfl)
  rw [hprod, Finset.sum_product]
  dsimp only
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_const _, Finset.sum_congr rfl fun _ _ =>
    nsmul_eq_mul _ _, ← Finset.mul_sum, hF2, hF1_sum, hperm_sum, hS_sum]
  have hfact : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    have hd1 : d = (d - 1) + 1 := by omega
    have hnat : d.factorial = d * (d - 1).factorial := by
      conv_lhs => rw [hd1, Nat.factorial_succ, ← hd1]
    exact_mod_cast hnat
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdm1 : ((d - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [sq, hfact]; field_simp [hd0, hdm1]

/-- Along `admissibleFilter d` (`d ≥ 3`), the shift `n ↦ n - 2` tends to `admissibleFilter d`. -/
theorem tendsto_sub_two_admissibleFilter {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun n : ℕ => n - 2) (admissibleFilter d) (admissibleFilter d) := by
  rw [admissibleFilter, tendsto_inf, tendsto_principal]
  refine ⟨Filter.tendsto_atTop.mpr fun b =>
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨b + 2, fun n hn => by omega⟩), ?_⟩
  rw [Filter.eventually_inf_principal]
  filter_upwards [Filter.eventually_atTop.mpr ⟨d + 3, fun _ h => h⟩] with n hn hadm
  refine ⟨hd, by omega, ?_⟩
  rcases hadm.2.2 with ⟨k, hk⟩
  have hmul : d * n = d * (n - 2) + 2 * d := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this, mul_add]
    ring
  exact ⟨k - d, by omega⟩

/-- Cardinality bounds on `cavityMarkedTuples d H` inside the `(d * m)^d` directed edge
`d`-tuples of a simple `d`-regular graph `H`. -/
theorem card_cavityMarkedTuples_bounds {d m : ℕ} (_hd : 1 ≤ d) {H : SimpleGraph (Fin m)}
    (hH : H ∈ regGraphs d m) :
    open scoped Classical in
    let E := Finset.univ.filter fun e : Fin d → Fin m × Fin m => ∀ i : Fin d, H.Adj (e i).1 (e i).2
    #E = (d * m) ^ d ∧ cavityMarkedTuples d H ⊆ E ∧
      #(E \ cavityMarkedTuples d H) ≤ d ^ 2 * (4 * d + d ^ 2) * (d * m) ^ (d - 1) := by
  classical
  have hdeg := mem_regGraphs_iff_card.mp hH
  let E : Finset (Fin d → Fin m × Fin m) :=
    Finset.univ.filter fun e => ∀ i : Fin d, H.Adj (e i).1 (e i).2
  have hE_eq : E = Fintype.piFinset fun _ : Fin d => dirEdges H := by
    ext e; simp [E, dirEdges, Fintype.mem_piFinset]
  have hE_card : #E = (d * m) ^ d := by
    rw [hE_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      card_dirEdges_eq hH]
  have hsub : cavityMarkedTuples d H ⊆ E := fun e he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2.1⟩
  refine ⟨by convert hE_card, by convert hsub, ?_⟩
  let badPair (i j : Fin d) : Finset (Fin d → Fin m × Fin m) :=
    E.filter fun e => (e i).1 = (e j).1 ∨ (e i).1 = (e j).2 ∨
      (e i).2 = (e j).1 ∨ (e i).2 = (e j).2 ∨ H.Adj (e i).1 (e j).2
  have hcov : E \ cavityMarkedTuples d H ⊆
      ((Finset.univ : Finset (Fin d × Fin d)).filter fun p => p.1 ≠ p.2).biUnion
        fun p => badPair p.1 p.2 := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heE, heM⟩
    have hadj : ∀ i : Fin d, H.Adj (e i).1 (e i).2 := (Finset.mem_filter.mp heE).2
    have hnotM : ¬ IsCavityMarked H e := fun h => heM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hHreg : H ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin m => d) := mem_regGraphs.mp hH
    by_cases hinj : Function.Injective
        (Sum.elim (fun i : Fin d => (e i).1) (fun i : Fin d => (e i).2))
    · have hcross : ∃ i j : Fin d, i ≠ j ∧ H.Adj (e i).1 (e j).2 := by
        by_contra hc; push Not at hc; exact hnotM ⟨hHreg, hadj, hinj, hc⟩
      rcases hcross with ⟨i, j, hij, hcij⟩
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        Finset.mem_filter.mpr ⟨heE, .inr (.inr (.inr (.inr hcij)))⟩⟩
    · unfold Function.Injective at hinj; push Not at hinj
      rcases hinj with ⟨x, y, hxy, hne⟩
      rcases x with i | i <;> rcases y with j | j
      · have hij : i ≠ j := fun h => hne (congrArg Sum.inl h)
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.mpr ⟨heE, .inl hxy⟩⟩
      · have hij : i ≠ j := fun h => H.ne_of_adj (hadj i) (h ▸ hxy)
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.mpr ⟨heE, .inr (.inl hxy)⟩⟩
      · have hij : i ≠ j := fun h => (H.ne_of_adj (hadj i)).symm (h ▸ hxy)
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.mpr ⟨heE, .inr (.inr (.inl hxy))⟩⟩
      · have hij : i ≠ j := fun h => hne (congrArg Sum.inr h)
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.mpr ⟨heE, .inr (.inr (.inr (.inl hxy)))⟩⟩
  have hpair_bd : ∀ i j : Fin d, i ≠ j → #(badPair i j) ≤ (4 * d + d ^ 2) * (d * m) ^ (d - 1) := by
    intro i j hij
    let rest := Fintype.piFinset fun _ : {k : Fin d // k ≠ j} => dirEdges H
    have hrest_card : #rest = (d * m) ^ (d - 1) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_dirEdges_eq hH]
      have hcard : Fintype.card {k : Fin d // k ≠ j} = d - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hcard]
    let badE (r : {k : Fin d // k ≠ j} → Fin m × Fin m) : Finset (Fin m × Fin m) :=
      (dirEdges H).filter fun p =>
        (r ⟨i, hij⟩).1 = p.1 ∨ (r ⟨i, hij⟩).1 = p.2 ∨
          (r ⟨i, hij⟩).2 = p.1 ∨ (r ⟨i, hij⟩).2 = p.2 ∨ H.Adj (r ⟨i, hij⟩).1 p.2
    have hinj : #(badPair i j) ≤ #(rest.sigma badE) := by
      refine Finset.card_le_card_of_injOn
        (fun e => (⟨fun k : {k : Fin d // k ≠ j} => e k.1, e j⟩ :
          Σ _ : {k : Fin d // k ≠ j} → Fin m × Fin m, Fin m × Fin m)) ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp he) with ⟨heE, hcond⟩
        have hadj := (Finset.mem_filter.mp heE).2
        refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨?_, ?_⟩)
        · exact Fintype.mem_piFinset.mpr fun k =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj k.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj j⟩, hcond⟩
      · intro e₁ _ e₂ _ heq
        rcases Sigma.mk.inj_iff.mp heq with ⟨hr, hp⟩
        have hp' : e₁ j = e₂ j := eq_of_heq hp
        funext k
        by_cases hk : k = j
        · exact hk ▸ hp'
        · exact congrFun hr ⟨k, hk⟩
    have hbadE_le : ∀ r ∈ rest, #(badE r) ≤ 4 * d + d ^ 2 := by
      intro r _
      set b := (r ⟨i, hij⟩).1; set c := (r ⟨i, hij⟩).2
      let A1 := (H.neighborFinset b).image fun v => (b, v)
      let A2 := (H.neighborFinset b).image fun u => (u, b)
      let A3 := (H.neighborFinset c).image fun v => (c, v)
      let A4 := (H.neighborFinset c).image fun u => (u, c)
      let A5 := (H.neighborFinset b).biUnion fun v => (H.neighborFinset v).image fun u => (u, v)
      have hsubB : badE r ⊆ A1 ∪ (A2 ∪ (A3 ∪ (A4 ∪ A5))) := by
        intro ⟨u, v⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hdir, hcond⟩
        have huv : H.Adj u v := (Finset.mem_filter.mp hdir).2
        rcases hcond with h1 | h2 | h3 | h4 | h5
        · have hbu : b = u := h1
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨v, (H.mem_neighborFinset _ _).mpr (hbu ▸ huv), by simp [hbu]⟩)
        · have hbv : b = v := h2
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨u, (H.mem_neighborFinset _ _).mpr (hbv ▸ huv.symm),
              by simp [hbv]⟩))
        · have hcu : c = u := h3
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨v, (H.mem_neighborFinset _ _).mpr (hcu ▸ huv), by simp [hcu]⟩)))
        · have hcv : c = v := h4
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨u, (H.mem_neighborFinset _ _).mpr (hcv ▸ huv.symm),
                by simp [hcv]⟩))))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,
              (H.mem_neighborFinset _ _).mpr h5,
              Finset.mem_image.mpr ⟨u, (H.mem_neighborFinset _ _).mpr huv.symm, rfl⟩⟩))))
      have hA1 : A1.card ≤ d := Finset.card_image_le.trans (hdeg b).le
      have hA2 : A2.card ≤ d := Finset.card_image_le.trans (hdeg b).le
      have hA3 : A3.card ≤ d := Finset.card_image_le.trans (hdeg c).le
      have hA4 : A4.card ≤ d := Finset.card_image_le.trans (hdeg c).le
      have hA5 : A5.card ≤ d ^ 2 := by
        calc A5.card ≤ ∑ v ∈ H.neighborFinset b,
              ((H.neighborFinset v).image fun u => (u, v)).card := Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ H.neighborFinset b, d :=
              Finset.sum_le_sum fun v _ => Finset.card_image_le.trans (hdeg v).le
          _ = d ^ 2 := by simp [hdeg b, sq]
      exact (Finset.card_le_card hsubB).trans ((Finset.card_union_le _ _).trans (by
        have := Finset.card_union_le A2 (A3 ∪ (A4 ∪ A5))
        have := Finset.card_union_le A3 (A4 ∪ A5)
        have := Finset.card_union_le A4 A5; omega))
    calc #(badPair i j) ≤ #(rest.sigma badE) := hinj
      _ = ∑ r ∈ rest, #(badE r) := Finset.card_sigma rest badE
      _ ≤ ∑ _r ∈ rest, (4 * d + d ^ 2) := Finset.sum_le_sum hbadE_le
      _ = (4 * d + d ^ 2) * (d * m) ^ (d - 1) := by simp [hrest_card, mul_comm]
  have hcalc : #(E \ cavityMarkedTuples d H) ≤ d ^ 2 * (4 * d + d ^ 2) * (d * m) ^ (d - 1) :=
    calc #(E \ cavityMarkedTuples d H)
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter fun p => p.1 ≠ p.2,
            #(badPair p.1 p.2) := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter fun p => p.1 ≠ p.2,
            (4 * d + d ^ 2) * (d * m) ^ (d - 1) :=
          Finset.sum_le_sum fun p hp => hpair_bd p.1 p.2 (Finset.mem_filter.mp hp).2
      _ ≤ d ^ 2 * ((4 * d + d ^ 2) * (d * m) ^ (d - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ?_
          have hle := Finset.card_le_univ
            ((Finset.univ : Finset (Fin d × Fin d)).filter fun p => p.1 ≠ p.2)
          simpa [Fintype.card_prod, Fintype.card_fin, sq] using hle
      _ = d ^ 2 * (4 * d + d ^ 2) * (d * m) ^ (d - 1) := by ring
  convert hcalc

end CavitySurgery

end Papers.arxiv_2610_40510
