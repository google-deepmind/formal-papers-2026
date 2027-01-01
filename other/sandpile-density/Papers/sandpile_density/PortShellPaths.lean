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

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.sandpile_density.PortDensity

/-!
# Paths on the boundary of an integer box

In Section 4 of the density paper the last eligible exit has the law of
the reflected first exit. We work in the translated box with side widths
measured in bonds. Its boundary graph contains only lattice neighbors.
Both shortest paths from the fixed initial boundary vertex are attained.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Finset

variable {d : ℕ}

/-- The lattice sites of the box on at least one of its faces. -/
def Boundary (w : Fin d → ℕ) :=
  {x : Fin d → ℤ // (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ ∃ i, x i = 0 ∨ x i = w i}

variable {w : Fin d → ℕ}

noncomputable instance boundaryFintype : Fintype (Boundary w) :=
  Fintype.ofInjective
    (fun x : Boundary w => (fun i => (⟨(x.val i).toNat, by
      have := x.property.1 i
      omega⟩ : Fin (w i + 1))))
    (by
      intro x y he
      apply Subtype.ext
      funext i
      have e : (x.val i).toNat = (y.val i).toNat := congrArg Fin.val (congrFun he i)
      have := x.property.1 i
      have := y.property.1 i
      omega)

/-- Central reflection of the box. -/
def reflect (x : Boundary w) : Boundary w :=
  ⟨fun i => (w i : ℤ) - x.val i, by
    constructor
    · intro i
      have h := x.property.1 i
      dsimp
      omega
    · obtain ⟨i, hi⟩ := x.property.2
      exact ⟨i, by dsimp; omega⟩⟩

theorem reflect_involutive : Function.Involutive (reflect (w := w)) := by
  intro x
  apply Subtype.ext
  funext k
  change (w k : ℤ) - ((w k : ℤ) - x.val k) = x.val k
  omega

/-- Adjacency means changing one lattice coordinate by a single unit. -/
def neighbor (u v : Fin d → ℤ) : Prop :=
  ∃ i, (u i - v i).natAbs = 1 ∧ ∀ j, j ≠ i → u j = v j

/-- The subgraph induced by the boundary sites. -/
def graph (w : Fin d → ℕ) : SimpleGraph (Boundary w) where
  Adj x y := neighbor x.val y.val
  symm := ⟨by
    rintro x y ⟨i, h, hh⟩
    exact ⟨i, by omega, fun j hj => (hh j hj).symm⟩⟩
  loopless := ⟨by
    rintro x ⟨i, h, _⟩
    simp at h⟩

private def cost (x y : Boundary w) : ℕ :=
  ∑ k, (x.val k - y.val k).natAbs

private def move (y : Boundary w) (i j : Fin d) (hi : y.val i = 0 ∨ y.val i = w i)
    (hij : i ≠ j) (v : ℤ) (hv : 0 ≤ v ∧ v ≤ w j) : Boundary w :=
  ⟨Function.update y.val j v, by
    constructor
    · intro k
      by_cases h : k = j
      · subst k
        simpa using hv
      · simpa [Function.update_of_ne h] using y.property.1 k
    · exact ⟨i, by simpa [Function.update_of_ne hij] using hi⟩⟩

/-- A monotone route in a face. Each step reduces the remaining sum of
coordinate distances by one, and leaves the common face coordinate fixed. -/
private theorem in_face (i : Fin d) (y x : Boundary w)
    (hi : y.val i = 0 ∨ y.val i = w i) (he : y.val i = x.val i) :
    ∃ p : (graph w).Walk y x, p.length = cost y x := by
  by_cases h : y = x
  · subst y
    exact ⟨.nil, by simp [cost]⟩
  have hn : ∃ j, y.val j ≠ x.val j := by
    by_contra! h'
    exact h (Subtype.ext (funext h'))
  obtain ⟨j, hj⟩ := hn
  have hij : i ≠ j := by rintro rfl; exact hj he
  let v := if y.val j < x.val j then y.val j + 1 else y.val j - 1
  have hv : 0 ≤ v ∧ v ≤ w j := by
    have := y.property.1 j
    have := x.property.1 j
    unfold v
    split <;> omega
  let z := move y i j hi hij v hv
  have zj : z.val j = v := by simp [z, move]
  have zk : ∀ k, k ≠ j → z.val k = y.val k := by
    intro k hk
    simp [z, move, Function.update_of_ne hk]
  have adj : (graph w).Adj y z := by
    refine ⟨j, ?_, fun k hk => (zk k hk).symm⟩
    rw [zj]
    unfold v
    split <;> omega
  have step : cost z x + 1 = cost y x := by
    have coord : (z.val j - x.val j).natAbs + 1 = (y.val j - x.val j).natAbs := by
      rw [zj]
      unfold v
      split <;> omega
    unfold cost
    rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ (fun k => (y.val k - x.val k).natAbs)
      (mem_univ j), add_assoc, coord]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [zk k (mem_erase.mp hk).1]
  have zi := zk i hij
  obtain ⟨p, hp⟩ := in_face i z x (by rw [zi]; exact hi) (zi.trans he)
  exact ⟨.cons adj p, by rw [SimpleGraph.Walk.length_cons, hp, step]⟩
termination_by cost y x
decreasing_by exact Nat.lt_of_succ_le step.le

private theorem pair_coord (y x : Boundary w) (k : Fin d) :
    (y.val k - x.val k).natAbs + (y.val k - (reflect x).val k).natAbs ≤ w k := by
  have hx := x.property.1 k
  have hy := y.property.1 k
  change _ + (y.val k - ((w k : ℤ) - x.val k)).natAbs ≤ _
  omega

/-- If the targets lie on a face transverse to the starting face, the two
routes are both monotone. -/
private theorem transverse (y x : Boundary w) (i j : Fin d)
    (hi : y.val i = 0 ∨ y.val i = w i) (hj : x.val j = 0 ∨ x.val j = w j)
    (hij : i ≠ j) :
    ∃ p : (graph w).Walk y x, p.length = cost y x := by
  let z := move y i j hi hij (x.val j) (x.property.1 j)
  have zj : z.val j = x.val j := by simp [z, move]
  have zk : ∀ k, k ≠ j → z.val k = y.val k := by
    intro k hk
    simp [z, move, Function.update_of_ne hk]
  obtain ⟨p, hp⟩ := in_face i y z hi (zk i hij).symm
  obtain ⟨q, hq⟩ := in_face j z x (by rw [zj]; exact hj) zj
  refine ⟨p.append q, ?_⟩
  rw [SimpleGraph.Walk.length_append, hp, hq]
  unfold cost
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases h : k = j
  · subst k
    simp [zj]
  · simp [zk k h]

/-- The direct route in face i and the three legs of the detour through
face j. Choose the endpoint of coordinate j from the order of its two
unreflected values. In this coordinate the two routes together cost w j. -/
private theorem parallel (y x : Boundary w) (i j : Fin d)
    (hi : y.val i = 0 ∨ y.val i = w i) (he : y.val i = x.val i) (hij : i ≠ j) :
    ∃ (p : (graph w).Walk y x) (q : (graph w).Walk y (reflect x)),
      p.length + q.length ≤ ∑ k, w k := by
  let c : ℤ := if y.val j ≤ x.val j then 0 else w j
  have hc : c = 0 ∨ c = w j := by unfold c; split <;> simp
  have hb : 0 ≤ c ∧ c ≤ w j := by omega
  have hr : (reflect x).val i = 0 ∨ (reflect x).val i = w i := by
    change (w i : ℤ) - x.val i = 0 ∨ (w i : ℤ) - x.val i = w i
    omega
  let z := move y i j hi hij c hb
  let t := move (reflect x) i j hr hij c hb
  have zj : z.val j = c := by simp [z, move]
  have tj : t.val j = c := by simp [t, move]
  have zk : ∀ k, k ≠ j → z.val k = y.val k := by
    intro k hk
    simp [z, move, Function.update_of_ne hk]
  have tk : ∀ k, k ≠ j → t.val k = (reflect x).val k := by
    intro k hk
    simp [t, move, Function.update_of_ne hk]
  obtain ⟨p, hp⟩ := in_face i y x hi he
  obtain ⟨u, hu⟩ := in_face i y z hi (zk i hij).symm
  obtain ⟨v, hv⟩ := in_face j z t (by rw [zj]; exact hc) (zj.trans tj.symm)
  obtain ⟨r, hr'⟩ := in_face i t (reflect x) (by rw [tk i hij]; exact hr) (tk i hij)
  refine ⟨p, u.append (v.append r), ?_⟩
  rw [hp, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append, hu, hv, hr']
  unfold cost
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases h : k = j
  · subst k
    rw [zj, tj]
    have hx := x.property.1 j
    have hy := y.property.1 j
    rw [show (reflect x).val j = (w j : ℤ) - x.val j from rfl]
    unfold c
    split <;> omega
  · simpa only [zk k h, tk k h, sub_self, Int.natAbs_zero, add_zero, zero_add]
      using pair_coord y x k

/-- Two walks in the boundary graph. The estimate is in bonds, before
the initial step from the root to y. -/
theorem paired_walks (hd : 2 ≤ d) (y x : Boundary w) :
    ∃ (p : (graph w).Walk y x) (q : (graph w).Walk y (reflect x)),
      p.length + q.length ≤ ∑ k, w k := by
  obtain ⟨i, hi⟩ := y.property.2
  obtain ⟨j, hj⟩ := x.property.2
  have hr : (reflect x).val j = 0 ∨ (reflect x).val j = w j := by
    change (w j : ℤ) - x.val j = 0 ∨ (w j : ℤ) - x.val j = w j
    omega
  by_cases hij : i = j
  · subst j
    have other : ∃ k : Fin d, i ≠ k := by
      by_cases h : i.val = 0
      · exact ⟨⟨1, by omega⟩, by intro he; have := congrArg Fin.val he; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, by intro he; have := congrArg Fin.val he; dsimp at this; omega⟩
    obtain ⟨k, hk⟩ := other
    by_cases h : y.val i = x.val i
    · exact parallel y x i k hi h hk
    · have h' : y.val i = (reflect x).val i := by
        change y.val i = (w i : ℤ) - x.val i
        omega
      have routes := parallel y (reflect x) i k hi h' hk
      rw [reflect_involutive x] at routes
      obtain ⟨p, q, eq⟩ := routes
      exact ⟨q, p, (add_comm _ _).trans_le eq⟩
  · obtain ⟨p, hp⟩ := transverse y x i j hi hj hij
    obtain ⟨q, hq⟩ := transverse y (reflect x) i j hi hr hij
    refine ⟨p, q, ?_⟩
    rw [hp, hq]
    unfold cost
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ => pair_coord y x k

/-- The length in the paper includes one initial bond from the root to y. -/
noncomputable def L (y x : Boundary w) : ℕ := 1 + (graph w).dist y x

/-- The graph distance is achieved by a simple path for every pair of
boundary vertices. In particular its value never comes from disconnection. -/
theorem shortest_route (hd : 2 ≤ d) (y x : Boundary w) :
    ∃ p : (graph w).Walk y x, p.IsPath ∧ 1 + p.length = L y x := by
  obtain ⟨p, _, _⟩ := paired_walks hd y x
  obtain ⟨q, hq, hlen⟩ := p.reachable.exists_path_of_dist
  exact ⟨q, hq, congrArg (1 + ·) hlen⟩

/-- The paired shortest route estimate from Section 4. -/
theorem reflected_length (hd : 2 ≤ d) (y x : Boundary w) :
    L y x + L y (reflect x) ≤ 2 + ∑ k, w k := by
  obtain ⟨p, q, hpq⟩ := paired_walks hd y x
  have hp := SimpleGraph.dist_le p
  have hq := SimpleGraph.dist_le q
  unfold L
  omega

/-- Apply the paired exit bound with the actual graph metric. The remaining
hypotheses concern exterior events and the probability of opening a route. -/
theorem exit_bound {t : ℕ} (hd : 2 ≤ d) (width : 2 + ∑ k, w k ≤ 2 * t)
    (y : Boundary w) (S : Finset (Boundary w)) (mass : Boundary w → ℝ)
    {p θ π : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hw : ∀ x ∈ S, 0 ≤ mass x)
    (cover : θ ≤ (1 - (1 - p) ^ (2 * d)) * ∑ x ∈ S, mass x)
    (first : (∑ x ∈ S, mass x * p ^ L y x) ≤ π)
    (last : (∑ x ∈ S, mass x * p ^ L y (reflect x)) ≤ π) :
    θ * (p ^ t / (1 - (1 - p) ^ (2 * d))) ≤ π :=
  reflected_exit S mass (L y) reflect hd hp hp' hw cover
    (fun x _ => (reflected_length hd y x).trans width) first last

/-- The box with the boundary included. -/
def inside (w : Fin d → ℕ) (u : Fin d → ℤ) : Prop :=
  ∀ i, 0 ≤ u i ∧ u i ≤ w i

/-- The smaller box, containing the root and all the nonroots. -/
def interior (w : Fin d → ℕ) (u : Fin d → ℤ) : Prop :=
  ∀ i, 0 < u i ∧ u i < w i

theorem boundary_ne {r : Fin d → ℤ} (h : interior w r) (y : Boundary w) :
    y.val ≠ r := by
  obtain ⟨i, hi⟩ := y.property.2
  intro e
  have := h i
  rw [e] at hi
  omega

/-- The initial root bond followed by the shell path, as unoriented bonds
of the ambient lattice. -/
noncomputable def routeBonds {x y : Boundary w} (r : Fin d → ℤ) (p : (graph w).Walk y x) :
    Finset (Sym2 (Fin d → ℤ)) := by
  classical
  exact (s(r, y.val) :: p.edges.map (Sym2.map fun a => a.val)).toFinset

/-- The root bond cannot repeat a boundary edge. No multiplicity is lost
when a simple path is replaced by its set of unoriented bonds. -/
theorem route_card {r : Fin d → ℤ} (hr : interior w r) {x y : Boundary w}
    {p : (graph w).Walk y x} (hp : p.IsPath) :
    (routeBonds r p).card = 1 + p.length := by
  classical
  have h : (s(r, y.val) :: p.edges.map (Sym2.map fun a => a.val)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro he
      obtain ⟨z, _, hz⟩ := List.mem_map.mp he
      have hmem : r ∈ Sym2.map (fun x : Boundary w => x.val) z := by
        rw [hz]
        exact Sym2.mem_mk_left _ _
      obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hmem
      exact boundary_ne hr a ha
    · exact hp.isTrail.edges_nodup.map
        (Sym2.map.injective (fun _ _ h => Subtype.ext h))
  unfold routeBonds
  rw [List.toFinset_card_of_nodup h, List.length_cons, List.length_map,
    SimpleGraph.Walk.length_edges, Nat.add_comm]

/-- Every route bond has lattice neighbors as endpoints. It is either the
initial bond, or both endpoints lie on the shell. -/
theorem route_endpoints {x y : Boundary w} {r : Fin d → ℤ} (hy : neighbor r y.val)
    (p : (graph w).Walk y x) {b : Sym2 (Fin d → ℤ)} (hb : b ∈ routeBonds r p) :
    (∃ u v, b = s(u, v) ∧ neighbor u v) ∧
      (b = s(r, y.val) ∨ ∃ u v : Boundary w, b = s(u.val, v.val)) := by
  classical
  simp only [routeBonds, List.mem_toFinset, List.mem_cons, List.mem_map] at hb
  rcases hb with rfl | ⟨e, he, rfl⟩
  · exact ⟨⟨r, y.val, rfl, hy⟩, Or.inl rfl⟩
  · induction e using Sym2.inductionOn with
    | _ u v =>
      exact ⟨⟨_, _, rfl, p.adj_of_mem_edges he⟩, Or.inr ⟨u, v, rfl⟩⟩

/-- No prescribed nonroot bond occurs in a route. -/
theorem avoids_nonroot {x y : Boundary w} {r z : Fin d → ℤ}
    (hy : neighbor r y.val) (hz : interior w z) (hne : z ≠ r)
    (p : (graph w).Walk y x) {b : Sym2 (Fin d → ℤ)} (hb : b ∈ routeBonds r p) :
    z ∉ b := by
  rcases (route_endpoints hy p hb).2 with rfl | ⟨u, v, rfl⟩
  · exact fun h => (Sym2.mem_iff.mp h).elim hne (boundary_ne hz y).symm
  · exact fun h => (Sym2.mem_iff.mp h).elim (boundary_ne hz u).symm (boundary_ne hz v).symm

/-- The routes use bonds internal to the enlarged box. -/
theorem route_inside {x y : Boundary w} {r : Fin d → ℤ}
    (hr : interior w r) (hy : neighbor r y.val)
    (p : (graph w).Walk y x) {b : Sym2 (Fin d → ℤ)} (hb : b ∈ routeBonds r p)
    {z : Fin d → ℤ} (hz : z ∈ b) : inside w z := by
  rcases (route_endpoints hy p hb).2 with rfl | ⟨u, v, rfl⟩
  · rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact fun i => ⟨(hr i).1.le, (hr i).2.le⟩
    · exact y.property.1
  · rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact u.property.1
    · exact v.property.1

/-- A simultaneous family of routes for the exterior experiment. -/
theorem exists_routes (hd : 2 ≤ d) {r : Fin d → ℤ} (hr : interior w r)
    (y : Boundary w) (hy : neighbor r y.val) :
    ∃ route : Boundary w → Finset (Sym2 (Fin d → ℤ)),
      (∀ x, ∃ p : (graph w).Walk y x, p.IsPath ∧ route x = routeBonds r p) ∧
      (∀ x, (route x).card = L y x) ∧
      (∀ x, (route x).card + (route (reflect x)).card ≤ 2 + ∑ k, w k) ∧
      (∀ x b, b ∈ route x → ∀ z ∈ b, interior w z → z = r) ∧
      (∀ x b, b ∈ route x → ∀ z ∈ b, inside w z) := by
  choose p hp hlen using shortest_route hd y
  have card : ∀ x, (routeBonds r (p x)).card = L y x :=
    fun x => (route_card hr (hp x)).trans (hlen x)
  refine ⟨fun x => routeBonds r (p x), fun x => ⟨p x, hp x, rfl⟩, card, ?_, ?_, ?_⟩
  · intro x
    rw [card, card]
    exact reflected_length hd y x
  · intro x b hb z hz hi
    by_contra hn
    exact avoids_nonroot hy hi hn (p x) hb hz
  · intro x b hb z hz
    exact route_inside hr hy (p x) hb hz

/-- A bare square contributes one additional unit in each of two directions.
A ladder contributes three in its long direction and one across it. -/
theorem rectangle_widths (a b : Fin d) (n : ℕ)
    (h : ∀ k, w k = 2 + (if k = a then n else 0) + (if k = b then 1 else 0)) :
    2 + ∑ k, w k = 2 * d + n + 3 := by
  simp_rw [h]
  simp [sum_add_distrib]
  omega

/-- The leaf adds one unit along any direction, possibly in the square's plane. -/
theorem leaf_widths (a b c : Fin d)
    (h : ∀ k, w k = 2 + (if k = a then 1 else 0) + (if k = b then 1 else 0) +
      (if k = c then 1 else 0)) :
    2 + ∑ k, w k = 2 * d + 5 := by
  simp_rw [h]
  simp [sum_add_distrib]
  omega

/-- If one side of the smaller box contains at most two sites, every
possible root has a neighbor on the boundary of the enlarged box. -/
theorem first_step {r : Fin d → ℤ} (hr : interior w r) (i : Fin d) (hi : w i ≤ 3) :
    ∃ y : Boundary w, neighbor r y.val := by
  let c : ℤ := if r i = 1 then 0 else w i
  have hc : c = 0 ∨ c = w i := by unfold c; split <;> simp
  have hy : (∀ j, 0 ≤ Function.update r i c j ∧ Function.update r i c j ≤ w j) ∧
      ∃ j, Function.update r i c j = 0 ∨ Function.update r i c j = w j := by
    constructor
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hj]
        exact ⟨(hr j).1.le, (hr j).2.le⟩
    · exact ⟨i, by simpa using hc⟩
  let y : Boundary w := ⟨Function.update r i c, hy⟩
  refine ⟨y, i, ?_, ?_⟩
  · rw [show y.val i = c from Function.update_self _ _ _]
    have := hr i
    unfold c
    split <;> omega
  · intro j hj
    exact (Function.update_of_ne hj _ _).symm

/-- The direction across the ladder has width three. This works also
for squares, for which n is one. -/
theorem rectangle_first_step {r : Fin d → ℤ} (hr : interior w r)
    (a b : Fin d) (hab : a ≠ b) (n : ℕ)
    (h : ∀ k, w k = 2 + (if k = a then n else 0) + (if k = b then 1 else 0)) :
    ∃ y : Boundary w, neighbor r y.val := by
  apply first_step hr b
  simp [h, hab.symm]

/-- At least one of the two directions of the square is unaffected by
the extra leaf, even when the leaf is transverse to its plane. -/
theorem leaf_first_step {r : Fin d → ℤ} (hr : interior w r)
    (a b c : Fin d) (hab : a ≠ b)
    (h : ∀ k, w k = 2 + (if k = a then 1 else 0) + (if k = b then 1 else 0) +
      (if k = c then 1 else 0)) :
    ∃ y : Boundary w, neighbor r y.val := by
  by_cases ha : a = c
  · subst c
    apply first_step hr b
    simp [h, hab.symm]
  · apply first_step hr a
    simp [h, hab, ha]

end Sandpile.Density.Shell

end

end Papers.sandpile_density
