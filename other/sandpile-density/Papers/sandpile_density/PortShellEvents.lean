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

public import Papers.sandpile_density.PortShellPaths
public import Papers.sandpile_density.PortShellLaw
public import Mathlib.Data.Set.Finite.Lattice

/-!
# From a finite shell to an infinite connection

An exit can reach infinitely many sites after stepping outside the box
and staying there. Every finite path from the interior to the exterior
has a last vertex in the box. If the root can reach infinitely many
sites, one of the finitely many possible last vertices is an exit.
This avoids having to select an infinite path measurably.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Relation Set

variable {d : ℕ} {w : Fin d → ℕ} {Ω : Type*}

/-- Lattice sites. -/
abbrev Vertex (d : ℕ) := Fin d → ℤ

/-- An unordered nearest-neighbor bond. -/
def Bond (d : ℕ) := {e : Sym2 (Vertex d) // ∃ u v, e = s(u, v) ∧ neighbor u v}

/-- Bonds with at least one endpoint outside the enlarged box. -/
def exterior (w : Fin d → ℕ) : Set (Bond d) := {e | ∃ z ∈ e.val, ¬ inside w z}

/-- An open step whose destination lies in the permitted set. -/
def linked (b : Bond d → Set Ω) (ω : Ω) (U : Set (Vertex d)) (u v : Vertex d) : Prop :=
  v ∈ U ∧ ∃ e : Bond d, e.val = s(u, v) ∧ ω ∈ b e

/-- Reach infinitely many distinct sites, visiting only U after the initial site. -/
def infiniteReach (b : Bond d → Set Ω) (U : Set (Vertex d)) (x : Vertex d) : Set Ω :=
  {ω | Set.Infinite {z | ReflTransGen (linked b ω U) x z}}

/-- Exterior connection event at a fixed boundary point. -/
def eligible (w : Fin d → ℕ) (b : Bond d → Set Ω) (x : Boundary w) : Set Ω :=
  infiniteReach b {v | ¬inside w v} x.val

/-- Move one unit in a specified signed coordinate direction. -/
private def starStep (r : Vertex d) (a : Fin d × Bool) : Vertex d :=
  Function.update r a.1 (r a.1 + if a.2 then 1 else -1)

private theorem star_adj (r : Vertex d) (a : Fin d × Bool) :
    neighbor r (starStep r a) := by
  refine ⟨a.1, ?_, ?_⟩
  · simp only [starStep, Function.update_self]
    split <;> omega
  · intro j hj
    simp only [starStep, Function.update_of_ne hj]

private def starBond (r : Vertex d) (a : Fin d × Bool) : Bond d :=
  ⟨s(r, starStep r a), r, starStep r a, rfl, star_adj r a⟩

private theorem star_injective (r : Vertex d) : Function.Injective (starBond r) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have he : s(r, starStep r (i, b)) = s(r, starStep r (j, c)) :=
    congrArg (fun e : Bond d => e.val) h
  have hmem : starStep r (i, b) ∈ s(r, starStep r (j, c)) := by
    rw [← he]
    exact Sym2.mem_mk_right _ _
  rcases Sym2.mem_iff.mp hmem with heq | heq
  · have hi := congrFun heq i
    simp only [starStep, Function.update_self] at hi
    split at hi <;> omega
  have hi := congrFun heq i
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp [starStep] at hi ⊢
  · simp only [starStep, Function.update_self, Function.update_of_ne hij] at hi
    split at hi <;> omega

private theorem star_surjective {r z : Vertex d} (h : neighbor r z) :
    ∃ a : Fin d × Bool, starStep r a = z := by
  obtain ⟨i, hi, hrest⟩ := h
  refine ⟨(i, decide (r i < z i)), ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    simp only [starStep, Function.update_self, decide_eq_true_eq]
    split <;> omega
  · simpa only [starStep, Function.update_of_ne hj] using hrest j hj

/-- All incident bonds stay inside the enlarged box. Distinct signed
directions give distinct bonds even after forgetting their orientation. -/
theorem exists_star {r : Vertex d} (hr : interior w r) :
    ∃ star : Finset (Bond d), star.card = 2 * d ∧ Disjoint (exterior w) (star : Set (Bond d)) ∧
      ∀ e : Bond d, r ∈ e.val → e ∈ star := by
  classical
  refine ⟨Finset.univ.image (starBond r), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (star_injective r)]
    simp [Nat.mul_comm]
  · refine Set.disjoint_left.mpr ?_
    intro e he hm
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨z, hz, hout⟩ := he
    apply hout
    intro k
    have hk := hr k
    change z ∈ s(r, starStep r a) at hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · omega
    · by_cases h : k = a.1
      · subst k
        simp only [starStep, Function.update_self]
        split <;> omega
      · simp only [starStep, Function.update_of_ne h]
        omega
  · intro e he
    obtain ⟨u, v, huv, hn⟩ := e.property
    rw [huv] at he
    rcases Sym2.mem_iff.mp he with rfl | rfl
    · obtain ⟨a, ha⟩ := star_surjective hn
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      change s(_, starStep _ _) = e.val
      rw [ha, huv]
    · have hrev : neighbor r u := by
        obtain ⟨i, hi, hh⟩ := hn
        exact ⟨i, by omega, fun j hj => (hh j hj).symm⟩
      obtain ⟨a, ha⟩ := star_surjective hrev
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      change s(_, starStep _ _) = e.val
      rw [ha, huv, Sym2.eq_swap]

private theorem reach_shell_walk {b : Bond d → Set Ω} {ω : Ω} {x y : Boundary w}
    (P : (graph w).Walk y x)
    (hopen : ∀ e : Bond d, e.val ∈ P.edges.map (Sym2.map fun a => a.val) → ω ∈ b e) :
    Relation.ReflTransGen (linked b ω {z | ¬ interior w z}) y.val x.val := by
  induction P with
  | nil => exact .refl
  | @cons u v z h P ih =>
    let e : Bond d := ⟨s(u.val, v.val), u.val, v.val, rfl, h⟩
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.mem_cons] at hopen
    refine Relation.ReflTransGen.head ?_ (ih fun e' he => hopen e' (.inr he))
    exact ⟨fun hv => boundary_ne hv v rfl, e, rfl, hopen e (.inl rfl)⟩

/-- An open route starts at the root and visits only shell sites after the first step. -/
theorem reach_boundary {r : Vertex d} {b : Bond d → Set Ω} {ω : Ω} {x y : Boundary w}
    (hy : neighbor r y.val) (P : (graph w).Walk y x)
    (hopen : ∀ e : Bond d, e.val ∈ routeBonds r P → ω ∈ b e) :
    Relation.ReflTransGen (linked b ω {z | ¬ interior w z}) r x.val := by
  classical
  let e : Bond d := ⟨s(r, y.val), r, y.val, rfl, hy⟩
  simp only [routeBonds, List.mem_toFinset, List.mem_cons] at hopen
  refine Relation.ReflTransGen.head ?_ (reach_shell_walk P fun e' he => hopen e' (.inr he))
  exact ⟨fun hy' => boundary_ne hy' y rfl, e, rfl, hopen e (.inl rfl)⟩

private theorem finite_box (w : Fin d → ℕ) : {v | inside w v}.Finite := by
  let f : (∀ i, Fin (w i + 1)) → Vertex d := fun x i => (x i).val
  refine (finite_range f).subset ?_
  intro v hv
  let y : ∀ i, Fin (w i + 1) := fun i => ⟨(v i).toNat, by have := hv i; omega⟩
  refine ⟨y, ?_⟩
  funext i
  exact Int.toNat_of_nonneg (hv i).1

private theorem bond_neighbor (e : Bond d) {u v : Vertex d} (he : e.val = s(u, v)) :
    neighbor u v := by
  obtain ⟨a, c, he', h⟩ := e.property
  rcases Sym2.eq_iff.mp (he'.symm.trans he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · obtain ⟨i, hi, hh⟩ := h
    exact ⟨i, by omega, fun j hj => (hh j hj).symm⟩

private theorem at_boundary {u v : Vertex d} (hu : inside w u) (hv : ¬ inside w v)
    (h : neighbor u v) : ∃ i, u i = 0 ∨ u i = w i := by
  obtain ⟨i, hi, hh⟩ := h
  refine ⟨i, ?_⟩
  by_contra hn
  apply hv
  intro j
  by_cases hj : j = i
  · subst j
    have := hu i
    omega
  · rw [← hh j hj]
    exact hu j

private theorem last_exit {r z : Vertex d} {b : Bond d → Set Ω} {ω : Ω}
    (hr : inside w r) (hz : ReflTransGen (linked b ω univ) r z) :
    inside w z ∨ ∃ x : Boundary w, ReflTransGen (linked b ω {v | ¬inside w v}) x.val z := by
  induction hz with
  | refl => exact .inl hr
  | @tail u v _ h ih =>
    by_cases hv : inside w v
    · exact .inl hv
    right
    have hop : linked b ω {a | ¬inside w a} u v := ⟨hv, h.2⟩
    rcases ih with hu | ⟨x, hx⟩
    · obtain ⟨e, he, _⟩ := h.2
      let x : Boundary w := ⟨u, hu, at_boundary hu hv (bond_neighbor e he)⟩
      exact ⟨x, .single hop⟩
    · exact ⟨x, hx.tail hop⟩

/-- An infinite root component forces an eligible exit and an open root
bond. The selected exit need not be unique. -/
theorem root_exits {r : Vertex d} (hr : interior w r) (b : Bond d → Set Ω)
    (star : Finset (Bond d)) (hstar : ∀ e : Bond d, r ∈ e.val → e ∈ star) :
    infiniteReach b Set.univ r ⊆ (⋃ x, eligible w b x) ∩ (⋃ e ∈ star, b e) := by
  intro ω hω
  change Set.Infinite {z | ReflTransGen (linked b ω univ) r z} at hω
  constructor
  · by_contra hn
    have fin : ∀ x : Boundary w, {z | ReflTransGen (linked b ω {u | ¬inside w u}) x.val z}.Finite :=
      fun x => not_infinite.mp fun hx => hn (mem_iUnion.mpr ⟨x, hx⟩)
    apply hω
    refine ((finite_box w).union (finite_iUnion fin)).subset ?_
    intro z hz
    rcases last_exit (w := w) (r := r) (b := b) (ω := ω)
        (fun i => ⟨(hr i).1.le, (hr i).2.le⟩) hz with hi | ⟨x, hx⟩
    · exact .inl hi
    · exact .inr (mem_iUnion.mpr ⟨x, hx⟩)
  · by_contra hn
    apply hω
    refine (finite_singleton r).subset ?_
    intro z hz
    rcases ReflTransGen.cases_head hz with heq | ⟨v, hstep, _⟩
    · exact mem_singleton_iff.mpr heq.symm
    · obtain ⟨e, he, hωe⟩ := hstep.2
      exact (hn (mem_iUnion.mpr ⟨e, mem_iUnion.mpr
        ⟨hstar e (by rw [he]; exact Sym2.mem_mk_left _ _), hωe⟩⟩)).elim

/-- Follow the assigned open route and continue outside the box. Every
vertex after the root lies in U whenever U contains the entire exterior
and the shell. This includes avoidance of any prescribed nonroots. -/
theorem route_escapes {r : Vertex d} {y : Boundary w} (hy : neighbor r y.val)
    (b : Bond d → Set Ω) (route : Boundary w → Finset (Bond d))
    (hpath : ∀ x, ∃ p : (graph w).Walk y x, ∀ e : Bond d, e.val ∈ routeBonds r p → e ∈ route x)
    (U : Set (Vertex d)) (hu : ∀ z, z ∉ U → interior w z) :
    connectedExit b (eligible w b) route ⊆ infiniteReach b U r := by
  intro ω hω
  obtain ⟨x, hx, hopen⟩ := mem_iUnion.mp hω
  obtain ⟨p, hp⟩ := hpath x
  have ht := reach_boundary (b := b) (ω := ω) hy p fun e he =>
    mem_iInter.mp (mem_iInter.mp hopen e) (hp e he)
  have shell : ReflTransGen (linked b ω U) r x.val :=
    ReflTransGen.mono (fun _ z h => ⟨by
      by_contra hz
      exact h.1 (hu z hz), h.2⟩) _ _ ht
  change Set.Infinite {z | ReflTransGen (linked b ω {v | ¬inside w v}) x.val z} at hx
  refine Set.Infinite.mono ?_ hx
  intro v hv
  apply shell.trans
  refine ReflTransGen.mono ?_ _ _ hv
  intro _ z h
  refine ⟨?_, h.2⟩
  by_contra hz
  have hi := hu z hz
  exact h.1 fun i => ⟨(hi i).1.le, (hi i).2.le⟩

/-- Among the finitely many possible first steps, one still leads to
infinitely many sites after removing the initial vertex. For each endpoint
different from x, use the step after the last visit to x. -/
private theorem infinite_step {b : Bond d → Set Ω} {ω : Ω}
    {U : Set (Vertex d)} {x : Vertex d} (h : ω ∈ infiniteReach b U x) :
    ∃ y, linked b ω (U \ {x}) x y ∧ ω ∈ infiniteReach b (U \ {x}) y := by
  let S := {y | linked b ω (U \ {x}) x y}
  let R := fun y => {z | ReflTransGen (linked b ω (U \ {x})) y z}
  have fs : S.Finite := by
    refine (finite_range (starStep x)).subset ?_
    intro y hy
    obtain ⟨e, he, _⟩ := hy.2
    exact star_surjective (bond_neighbor e he)
  by_contra hn
  have fr : ∀ y ∈ S, (R y).Finite :=
    fun y hy => not_infinite.mp fun hi => hn ⟨y, hy, hi⟩
  apply h
  refine ((finite_singleton x).union (fs.biUnion fr)).subset ?_
  intro z hz
  change ReflTransGen (linked b ω U) x z at hz
  simp only [mem_union, mem_singleton_iff, mem_iUnion]
  induction hz with
  | refl => exact Or.inl rfl
  | @tail a c _ he ih =>
    by_cases hc : c = x
    · exact Or.inl hc
    have step : linked b ω (U \ {x}) a c := ⟨⟨he.1, hc⟩, he.2⟩
    rcases ih with rfl | ⟨y, hy, hya⟩
    · exact Or.inr ⟨c, step, .refl⟩
    · exact Or.inr ⟨y, hy, (show ReflTransGen _ _ _ from hya).tail step⟩

/-- On the lattice, reaching infinitely many vertices and having an
infinite simple open path are equivalent. The region U restricts all
steps after the initial site, which itself need not belong to U. -/
theorem infiniteReach_iff_ray (b : Bond d → Set Ω) (U : Set (Vertex d))
    (r : Vertex d) (ω : Ω) :
    ω ∈ infiniteReach b U r ↔
      ∃ x : ℕ → Vertex d, x 0 = r ∧ Function.Injective x ∧
        ∀ n, linked b ω U (x n) (x (n + 1)) := by
  constructor
  · intro h
    let State := {s : Vertex d × Set (Vertex d) // ω ∈ infiniteReach b s.2 s.1}
    have extend (s : State) :
        ∃ t : State, linked b ω t.val.2 s.val.1 t.val.1 ∧ t.val.2 = s.val.2 \ {s.val.1} := by
      obtain ⟨y, hy, hreach⟩ := infinite_step s.property
      exact ⟨⟨(y, s.val.2 \ {s.val.1}), hreach⟩, hy, rfl⟩
    choose next hlink hremove using extend
    let s : ℕ → State := Nat.rec ⟨(r, U), h⟩ (fun _ t => next t)
    let x := fun n => (s n).val.1
    let V := fun n => (s n).val.2
    have step (n : ℕ) : linked b ω (V (n + 1)) (x n) (x (n + 1)) := hlink (s n)
    have remove (n : ℕ) : V (n + 1) = V n \ {x n} := hremove (s n)
    have shrink : Antitone V := antitone_nat_of_succ_le fun n => by
      rw [remove]
      exact sdiff_subset
    have different {m n : ℕ} (hmn : m < n) : x m ≠ x n := by
      have hmem : x n ∈ V n := by
        cases n with
        | zero => omega
        | succ k => exact (step k).1
      have hsub : x n ∈ V (m+1) := shrink hmn hmem
      rw [remove] at hsub
      exact fun he => hsub.2 he.symm
    refine ⟨x, rfl, ?_, ?_⟩
    · intro m n e
      rcases lt_trichotomy m n with hl | he | hg
      · exact (different hl e).elim
      · exact he
      · exact (different hg e.symm).elim
    · intro n
      exact ⟨shrink (Nat.zero_le (n + 1)) (step n).1, (step n).2⟩
  · rintro ⟨x, hzero, hx, hstep⟩
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hx)
    rintro z ⟨n, rfl⟩
    change ReflTransGen (linked b ω U) r (x n)
    induction n with
    | zero => rw [hzero]
    | succ n ih => exact ih.tail (hstep n)

/-- Exactly two incident bonds in each coordinate direction. Any finite
list of distinct bonds containing all and only those at r has this size. -/
theorem incident_card {r : Vertex d} (hr : interior w r)
    (F : Finset (Bond d)) (hF : ∀ e : Bond d, e ∈ F ↔ r ∈ e.val) :
    F.card = 2 * d := by
  classical
  obtain ⟨star, hcard, _, hstar⟩ := exists_star hr
  apply le_antisymm
  · rw [← hcard]
    exact Finset.card_le_card fun e he => hstar e ((hF e).mp he)
  · have hs : Finset.univ.image (starBond r) ⊆ F := by
      intro e he
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      exact (hF _).mpr (Sym2.mem_mk_left _ _)
    have h := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ (star_injective r)] at h
    simpa [Nat.mul_comm] using h

end Sandpile.Density.Shell

end

end Papers.sandpile_density
