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

public import Papers.arxiv_2611_05981.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Solution geometry and energy barriers

Both endpoints of an edge lie in the sublevel set. Components are intersected
with the solution set only after forming the reflexive transitive closure.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Relation

variable {n m D h : ℕ} {F : Formula n m} {x y : Assignment n}

/-- Definition 8.1. Even identical clauses contribute separately to the energy. -/
@[expose] def energy (F : Formula n m) (x : Assignment n) : ℕ :=
  (univ.filter fun j => ¬ (sat (F j) x).Nonempty).card

@[simp] theorem energy_eq_zero : energy F x = 0 ↔ Satisfies F univ x := by
  simp [energy, Satisfies, Finset.filter_eq_empty_iff, Finset.nonempty_iff_ne_empty]

/-- Definition 8.1. At height zero these are the edges of the solution graph `G_D`. -/
@[expose] def SublevelEdge (F : Formula n m) (D h : ℕ) (x y : Assignment n) : Prop :=
  energy F x ≤ h ∧ energy F y ≤ h ∧ x ≠ y ∧ hammingDist x y ≤ D

theorem SublevelEdge.symm (e : SublevelEdge F D h x y) : SublevelEdge F D h y x :=
  ⟨e.2.1, e.1, e.2.2.1.symm, (hammingDist_comm y x).le.trans e.2.2.2⟩

/-- Reverse the edges of a walk, including the empty walk. -/
theorem sublevel_reverse (p : ReflTransGen (SublevelEdge F D h) x y) :
    ReflTransGen (SublevelEdge F D h) y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.head e.symm

open scoped Classical in
/-- Solutions belonging to the component of a solution `x` in the sublevel graph. -/
noncomputable def region (F : Formula n m) (D h : ℕ) (x : Assignment n) :
    Finset (Assignment n) :=
  (solutions F univ).filter fun y => ReflTransGen (SublevelEdge F D h) x y

theorem mem_region : y ∈ region F D h x ↔
    Satisfies F univ y ∧ ReflTransGen (SublevelEdge F D h) x y := by
  simp [region]

theorem self_mem_region (hx : Satisfies F univ x) : x ∈ region F D h x :=
  mem_region.mpr ⟨hx, .refl⟩

theorem region_eq_of_reachable (p : ReflTransGen (SublevelEdge F D h) x y) :
    region F D h x = region F D h y := by
  ext z
  rw [mem_region, mem_region]
  exact and_congr_right fun _ => ⟨(sublevel_reverse p).trans, p.trans⟩

theorem region_distance (hx : Satisfies F univ x) (hy : Satisfies F univ y)
    (hne : region F D h x ≠ region F D h y) : D < hammingDist x y := by
  by_contra! hle
  have hxy : x ≠ y := fun he => hne (by rw [he])
  exact hne (region_eq_of_reachable (.single
    ⟨(energy_eq_zero.mpr hx).trans_le (Nat.zero_le _),
     (energy_eq_zero.mpr hy).trans_le (Nat.zero_le _), hxy, hle⟩))

/-- Paths may use arbitrary intermediate assignments. A barrier is a visited
vertex, indexed here by the number of steps already taken. -/
def Barrier (F : Formula n m) (h : ℕ) (x y : Assignment n) : Prop :=
  ∀ (p : ℕ → Assignment n) (l : ℕ), p 0 = x → p l = y →
    (∀ i < l, hammingDist (p i) (p (i + 1)) = 1) → ∃ i ≤ l, h < energy F (p i)

theorem barrier_of_ne_region (hd : 1 ≤ D) (hne : region F D h x ≠ region F D h y) :
    Barrier F h x y := by
  intro p l hp hq hstep
  by_contra! hlow
  have walk (i : ℕ) (hi : i ≤ l) : ReflTransGen (SublevelEdge F D h) (p 0) (p i) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have hs := hstep i hi
      have hne' : p i ≠ p (i + 1) := by
        intro he
        rw [he, hammingDist_self] at hs
        contradiction
      exact (ih (by omega)).tail ⟨hlow i (by omega), hlow _ hi, hne', hs.trans_le hd⟩
  apply hne
  rw [← hp, ← hq]
  exact region_eq_of_reachable (walk l le_rfl)

/-- Finite shattering with explicit mass, distance and energy bounds. Multiplying
the mass inequality by the positive solution count avoids division at zero. -/
def Shattered (F : Formula n m) (D h : ℕ) (b : ℝ) : Prop :=
  (solutions F univ).Nonempty ∧ ∃ P : Finset (Finset (Assignment n)),
    (∀ x, Satisfies F univ x ↔ ∃ A ∈ P, x ∈ A) ∧
    (∀ A ∈ P, A.Nonempty ∧ (A.card : ℝ) ≤ b * (solutions F univ).card) ∧
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∀ x ∈ A, ∀ y ∈ B,
      D < hammingDist x y ∧ Barrier F h x y

/-- Deterministic implication in the proof of Theorem 1.4 from Theorem 8.2.
Strict separation also ensures disjointness of the nonempty regions. -/
theorem shattered_of_region_bound {b : ℝ} (hd : 1 ≤ D) (hs : (solutions F univ).Nonempty)
    (hb : ∀ x, Satisfies F univ x →
      ((region F D h x).card : ℝ) ≤ b * (solutions F univ).card) :
    Shattered F D h b := by
  refine ⟨hs, (solutions F univ).image (region F D h), ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact ⟨_, mem_image_of_mem _ (mem_solutions.mpr hx), self_mem_region hx⟩
    · rintro ⟨A, hA, hx⟩
      obtain ⟨a, _, rfl⟩ := mem_image.mp hA
      exact (mem_region.mp hx).1
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
    exact ⟨⟨a, self_mem_region (mem_solutions.mp ha)⟩, hb a (mem_solutions.mp ha)⟩
  · intro A hA B hB hne x hx y hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    obtain ⟨c, _, rfl⟩ := mem_image.mp hB
    obtain ⟨hsx, px⟩ := mem_region.mp hx
    obtain ⟨hsy, py⟩ := mem_region.mp hy
    rw [region_eq_of_reachable px, region_eq_of_reachable py] at hne
    exact ⟨region_distance hsx hsy hne, barrier_of_ne_region hd hne⟩

end

end Papers.arxiv_2611_05981
