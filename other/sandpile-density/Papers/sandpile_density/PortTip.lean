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

public import Std

/-!
# The avalanche from a pendant path

Let 0 be a degree-one tip. The next k − 1 vertices have exactly their two
path neighbours, while the graph beyond this segment may be arbitrary.
When m < k, adding the mth grain at the tip produces m − i topplings at
vertex i < m. We count just this addition, after stabilizing the first
m − 1 grains. The proof compares every legal prefix to a stabilizing
vector. In the reverse direction, stability forces successive differences
of the odometer to be at least one.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Tip

universe u

variable {V : Type u} [DecidableEq V]

/-- Undirected graph without isolated vertices. Multiplicities are allowed. -/
structure Graph (V : Type u) [DecidableEq V] where
  /-- Adjacency list (with multiplicities) of neighbors for each vertex. -/
  adj : V → List V
  positive : ∀ x, 0 < (adj x).length
  symmetric : ∀ x y, (adj x).count y = (adj y).count x

/-- A pendant path of length k. The vertex at distance k is unconstrained
apart from its incidence with the last edge of the path. -/
structure Path (G : Graph V) (v : Nat → V) (k : Nat) : Prop where
  pos : 0 < k
  distinct : ∀ i j, i ≤ k → j ≤ k → v i = v j → i = j
  tip : G.adj (v 0) = [v 1]
  inner : ∀ i, i + 1 < k → (G.adj (v (i+1))).Perm [v i, v (i+2)]

/-- Increase one counter by one. -/
def bump (f : V → Nat) (x y : V) : Nat := f y + if y = x then 1 else 0

/-- Subtract the degree at x, then send one grain over every incident edge. -/
def fire (G : Graph V) (h : V → Nat) (x y : V) : Nat :=
  (h y - if y = x then (G.adj x).length else 0) + (G.adj x).count y

/-- A legal history with specified start, current heights, firing counters and
number of moves. The terminal state need not be stable. -/
inductive Run (G : Graph V) (start : V → Nat) :
    (V → Nat) → (V → Nat) → Nat → Prop
  | initial : Run G start start (fun _ => 0) 0
  | step {h f t} (prev : Run G start h f t) (x : V)
      (allow : (G.adj x).length ≤ h x) :
      Run G start (fire G h x) (bump f x) (t+1)

/-- No site can fire. -/
def Stable (G : Graph V) (h : V → Nat) : Prop :=
  ∀ x, h x < (G.adj x).length

/-- Incoming and outgoing grains at each site. -/
def Balance (G : Graph V) (start h f : V → Nat) : Prop :=
  ∀ x, h x + f x * (G.adj x).length = start x + ((G.adj x).map f).sum

variable {G : Graph V} {start h f g b : V → Nat} {t : Nat}

private theorem sum_bump (l : List V) (f : V → Nat) (x : V) :
    (l.map (bump f x)).sum = (l.map f).sum + l.count x := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, ih, bump]
    omega

/-- Exact bookkeeping for every legal prefix. -/
theorem Run.balance (r : Run G start h f t) : Balance G start h f := by
  induction r with
  | initial =>
    intro y
    have zero (l : List V) : (l.map (fun _ => 0 : V → Nat)).sum = 0 := by
      induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, Nat.zero_add]
    simp only [Nat.zero_mul, zero]
  | @step h f t prior x allow ih =>
    intro y
    rw [sum_bump, fire, G.symmetric x y, bump]
    have old := ih y
    by_cases e : y = x
    · subst y
      simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [ite_eq_right e, Nat.sub_zero, Nat.add_zero]
      omega

omit [DecidableEq V] in
private theorem sum_mono (l : List V) (le : ∀ y, f y ≤ g y) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le y) ih

/-- A stabilizing comparison vector bounds every legal history. -/
theorem Run.least_action (r : Run G start h f t)
    (comp : Balance G start b g) (st : Stable G b) : ∀ x, f x ≤ g x := by
  induction r with
  | initial => exact fun _ => Nat.zero_le _
  | @step h f t prior x allow ih =>
    have strict : f x < g x := by
      apply Nat.lt_of_not_ge
      intro ht
      have e := Nat.le_antisymm (ih x) ht
      have old := prior.balance x
      rw [e] at old
      have fresh := comp x
      have lt := st x
      have inc := sum_mono (G.adj x) ih
      omega
    intro y
    by_cases e : y = x
    · subst y
      simpa only [bump, ↓reduceIte] using Nat.succ_le_of_lt strict
    · simpa only [bump, ite_eq_right e, Nat.add_zero] using ih y

variable {v : Nat → V} {k m : Nat}

/-- Coordinate on the path, with off-path vertices placed beyond its base. -/
noncomputable def depth (v : Nat → V) (k : Nat) (x : V) : Nat := by
  classical
  exact if witness : ∃ i, i ≤ k ∧ v i = x then witness.choose else k+1

/-- Stable profile after m additions, with one grain at sites 1 through m. -/
noncomputable def pile (v : Nat → V) (k m : Nat) (x : V) : Nat :=
  if 0 < depth v k x ∧ depth v k x ≤ m then 1 else 0

/-- Firing counts for the mth addition alone. -/
noncomputable def script (v : Nat → V) (k m : Nat) (x : V) : Nat :=
  m - depth v k x

theorem Path.depth_at (p : Path G v k) {i : Nat} (hi : i ≤ k) :
    depth v k (v i) = i := by
  have witness : ∃ j, j ≤ k ∧ v j = v i := ⟨i, hi, rfl⟩
  rw [depth, dite_eq_left witness]
  exact p.distinct _ i witness.choose_spec.1 hi witness.choose_spec.2

private theorem siteAt {x : V} (hx : depth v k x ≤ k) : v (depth v k x) = x := by
  unfold depth at hx ⊢
  split
  · next witness => exact witness.choose_spec.2
  · next h => rw [dite_eq_right h] at hx; omega

private theorem Path.start_height (p : Path G v k) (hm : 0 < m) (x : V) :
    bump (pile v k (m-1)) (v 0) x = if depth v k x < m then 1 else 0 := by
  unfold bump pile
  by_cases e : x = v 0
  · subst x
    rw [p.depth_at (Nat.zero_le _)]
    simp [hm]
  · have ne : depth v k x ≠ 0 := by
      intro hx
      have atX := siteAt (show depth v k x ≤ k by omega)
      rw [hx] at atX
      exact e atX.symm
    rw [ite_eq_right e]
    split <;> split <;> omega

private theorem Path.local_rule (p : Path G v k) (f : V → Nat) {i : Nat}
    (hi : i+1 < k) :
    (G.adj (v (i+1))).length = 2 ∧
    ((G.adj (v (i+1))).map f).sum = f (v i) + f (v (i+2)) := by
  have perm := p.inner i hi
  refine ⟨perm.length_eq, ?_⟩
  rw [(perm.map f).sum_nat]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

private theorem Path.no_input (p : Path G v k) (mk : m < k)
    {x : V} (hx : m < depth v k x) :
    ((G.adj x).map (script v k m)).sum = 0 := by
  have cancel (y : V) (hy : y ∈ G.adj x) : script v k m y = 0 := by
    have sym : x ∈ G.adj y := by
      have he := List.count_pos_iff.mpr hy
      rw [G.symmetric] at he
      exact List.count_pos_iff.mp he
    unfold script
    apply Nat.sub_eq_zero_of_le
    apply Nat.le_of_not_gt
    intro hy'
    have hxy : x ∈ G.adj (v (depth v k y)) := by
      rw [siteAt (show depth v k y ≤ k by omega)]
      exact sym
    generalize hyi : depth v k y = i at hxy
    cases i with
    | zero =>
      rw [p.tip, List.mem_singleton] at hxy
      rw [hxy, p.depth_at (show 1 ≤ k by omega)] at hx
      omega
    | succ i =>
      have mem := (p.inner i (by omega)).mem_iff.mp hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with e | e
      · rw [e, p.depth_at (show i ≤ k by omega)] at hx; omega
      · rw [e, p.depth_at (show i+2 ≤ k by omega)] at hx; omega
  suffices clear : ∀ l : List V, (∀ y ∈ l, script v k m y = 0) →
      (l.map (script v k m)).sum = 0 from clear _ cancel
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons y ys ih =>
    intro hy
    rw [List.map_cons, List.sum_cons, hy y List.mem_cons_self,
      ih (fun z hz => hy z (List.mem_cons_of_mem _ hz)), Nat.zero_add]

/-- Firing the proposed vector produces the claimed profile by conservation. -/
theorem Path.script_balance (p : Path G v k) (hm : 0 < m) (mk : m < k) :
    Balance G (bump (pile v k (m-1)) (v 0)) (pile v k m) (script v k m) := by
  intro x
  rw [p.start_height hm]
  by_cases hx : depth v k x ≤ m
  · obtain ⟨i, hi, rfl⟩ : ∃ i ≤ m, v i = x :=
      ⟨_, hx, siteAt (show depth v k x ≤ k by omega)⟩
    cases i with
    | zero =>
      rw [p.tip]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        List.length_cons, List.length_nil, script, pile,
        p.depth_at (Nat.zero_le _), p.depth_at (show 1 ≤ k by omega)]
      split <;> omega
    | succ i =>
      have localEq := p.local_rule (script v k m) (show i+1 < k by omega)
      rw [localEq.1, localEq.2]
      simp only [pile, script, p.depth_at (show i + 1 ≤ k by omega),
        p.depth_at (show i ≤ k by omega), p.depth_at (show i+2 ≤ k by omega)]
      split <;> split <;> omega
  · rw [p.no_input mk (Nat.lt_of_not_ge hx)]
    simp only [pile, script, Nat.sub_eq_zero_of_le (show m ≤ depth v k x by omega),
      Nat.zero_mul, Nat.add_zero]
    split <;> split <;> omega

/-- Only internal vertices hold a grain. -/
theorem Path.pile_stable (p : Path G v k) (mk : m < k) :
    Stable G (pile v k m) := by
  intro x
  unfold pile
  split
  · next hx =>
      obtain ⟨i, hi, rfl⟩ : ∃ i, i+1 ≤ m ∧ v (i+1) = x := by
        have h := siteAt (show depth v k x ≤ k by omega)
        exact ⟨depth v k x - 1, by omega, by rwa [Nat.sub_add_cancel hx.1]⟩
      rw [(p.local_rule (fun _ => 0) (show i+1 < k by omega)).1]
      decide
  · exact G.positive x

/-- Stability at the tip starts a strictly decreasing sequence of counters. -/
theorem Path.descent (p : Path G v k) (mk : m < k)
    (bal : Balance G (bump (pile v k (m-1)) (v 0)) h f) (st : Stable G h)
    {i : Nat} (hi : i < m) : f (v (i+1)) < f (v i) := by
  induction i with
  | zero =>
    have eq := bal (v 0)
    have cap := st (v 0)
    rw [p.start_height hi] at eq
    simp only [p.tip, p.depth_at (Nat.zero_le _), ite_eq_left hi, List.length_cons,
      List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero] at eq cap
    change f (v 1) < f (v 0)
    omega
  | succ i ih =>
    have eq := bal (v (i+1))
    have cap := st (v (i+1))
    have dec := ih (by omega)
    have e := p.local_rule f (show i+1 < k by omega)
    rw [e.1, e.2, p.start_height (show 0 < m by omega), p.depth_at (by omega), ite_eq_left hi] at eq
    rw [e.1] at cap
    change f (v (i+2)) < f (v (i+1))
    omega

/-- Every legal stabilization gives the same odometer, including zero on the
part of the graph outside the path. -/
theorem Path.avalanche (p : Path G v k) (hm : 0 < m) (mk : m < k)
    (r : Run G (bump (pile v k (m-1)) (v 0)) h f t) (st : Stable G h) :
    f = script v k m ∧ h = pile v k m := by
  have candidate := p.script_balance hm mk
  have upper := r.least_action candidate (p.pile_stable mk)
  have lower (i : Nat) (hi : i ≤ m) : m - i ≤ f (v i) := by
    suffices back : ∀ j ≤ m, j ≤ f (v (m-j)) by
      have main := back (m-i) (Nat.sub_le _ _)
      rwa [show m - (m-i) = i by omega] at main
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro hj
      have dec := p.descent mk r.balance st (show m-(j+1) < m by omega)
      rw [show m-(j+1)+1 = m-j by omega] at dec
      have prev := ih (by omega)
      omega
  have counts : f = script v k m := by
    funext x
    apply Nat.le_antisymm (upper x)
    unfold script
    by_cases atX : depth v k x ≤ m
    · have low := lower _ atX
      rwa [siteAt (show depth v k x ≤ k by omega)] at low
    · omega
  refine ⟨counts, ?_⟩
  subst f
  funext x
  exact Nat.add_right_cancel ((r.balance x).trans (candidate x).symm)

private def tally (v : Nat → V) (f : V → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally v f n + f (v n)

omit [DecidableEq V] in
private theorem tally_mono (v : Nat → V) (le : ∀ x, f x ≤ g x) (n : Nat) :
    tally v f n ≤ tally v g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (le _)

private theorem Path.tally_bump (p : Path G v k) (f : V → Nat) {i : Nat}
    (hi : i ≤ k) (n : Nat) (hn : n ≤ k) :
    tally v (bump f (v i)) n = tally v f n + if i < n then 1 else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally, tally, ih (by omega), bump]
    by_cases e : v n = v i
    · have en := p.distinct n i (by omega) hi e
      rw [ite_eq_left e]
      split <;> split <;> omega
    · have en : n ≠ i := fun h => e (congrArg v h)
      rw [ite_eq_right e]
      split <;> split <;> omega

private theorem Path.elapsed (p : Path G v k) (hm : 0 < m) (mk : m < k)
    (r : Run G (bump (pile v k (m-1)) (v 0)) h f t) : tally v f m = t := by
  induction r with
  | initial =>
    suffices h0 : ∀ n, tally v (fun _ => 0) n = 0 from h0 m
    intro n
    induction n with
    | zero => rfl
    | succ _ ih => exact ih
  | @step h f t prior x allow ih =>
    have ub := (prior.step x allow).least_action (p.script_balance hm mk) (p.pile_stable mk) x
    simp only [bump, ↓reduceIte, script] at ub
    have inRange : depth v k x < m := by omega
    have eq := p.tally_bump f (i := depth v k x) (by omega) m (by omega)
    rw [ite_eq_left inRange, siteAt (show depth v k x ≤ k by omega), ih] at eq
    exact eq

private theorem Path.triangular (p : Path G v k) (mk : m < k) :
    2 * tally v (script v k m) m = m * (m+1) := by
  have aux (n : Nat) (hn : n ≤ m) :
      2 * tally v (script v k m) n + n*n = n*(2*m+1) := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      have prev := ih (by omega)
      have val : script v k m (v n) = m-n := by
        rw [script, p.depth_at (by omega)]
      rw [tally, val, Nat.succ_mul n (n + 1), Nat.mul_succ n n,
        Nat.succ_mul n (2*m+1)]
      omega
  have final := aux m (Nat.le_refl _)
  rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_one] at final
  rw [Nat.mul_succ]
  omega

/-- No ordering of the legal topplings can run forever. -/
theorem Path.prefix_bound (p : Path G v k) (hm : 0 < m) (mk : m < k)
    (r : Run G (bump (pile v k (m-1)) (v 0)) h f t) :
    2 * t ≤ m * (m+1) := by
  rw [← p.elapsed hm mk r, ← p.triangular mk]
  exact Nat.mul_le_mul_left _ (tally_mono v
    (r.least_action (p.script_balance hm mk) (p.pile_stable mk)) m)

/-- The avalanche has m(m+1)/2 individual firings. -/
theorem Path.avalanche_size (p : Path G v k) (hm : 0 < m) (mk : m < k)
    (r : Run G (bump (pile v k (m-1)) (v 0)) h f t) (st : Stable G h) :
    2 * t = m * (m+1) := by
  rw [← p.elapsed hm mk r, (p.avalanche hm mk r st).1]
  exact p.triangular mk

/-- In particular, a legal history realizing the predicted counters exists. -/
theorem Path.stabilizes (p : Path G v k) (hm : 0 < m) (mk : m < k) :
    ∃ t, Run G (bump (pile v k (m-1)) (v 0)) (pile v k m) (script v k m) t ∧
      2 * t = m * (m+1) := by
  classical
  apply Classical.byContradiction
  intro no
  have always (n : Nat) : ∃ h f, Run G (bump (pile v k (m-1)) (v 0)) h f n := by
    induction n with
    | zero => exact ⟨_, _, Run.initial⟩
    | succ n ih =>
      obtain ⟨h, f, r⟩ := ih
      by_cases existsMove : ∃ x, (G.adj x).length ≤ h x
      · obtain ⟨x, allow⟩ := existsMove
        exact ⟨_, _, r.step x allow⟩
      · have st : Stable G h := fun x => Nat.lt_of_not_ge (fun hx => existsMove ⟨x, hx⟩)
        have eq := p.avalanche hm mk r st
        have len := p.avalanche_size hm mk r st
        rw [eq.1, eq.2] at r
        exact (no ⟨n, r, len⟩).elim
  obtain ⟨_, _, r⟩ := always (m*(m+1)+1)
  have bad := p.prefix_bound hm mk r
  omega

/-- Start empty and stabilize after each addition at o. The final two
arguments record all firing counts and the total duration, respectively. -/
inductive Series (G : Graph V) (o : V) :
    Nat → (V → Nat) → (V → Nat) → Nat → Prop
  | empty : Series G o 0 (fun _ => 0) (fun _ => 0) 0
  | add {n h u s b f t} (past : Series G o n h u s)
      (now : Run G (bump h o) b f t) (done : Stable G b) :
      Series G o (n + 1) b (fun x => u x + f x) (s+t)

/-- The first m additions can all be carried out without reaching the base. -/
theorem Path.series_exists (p : Path G v k) (mk : m < k) :
    ∃ f t, Series G (v 0) m (pile v k m) f t := by
  induction m with
  | zero =>
    have zero : pile v k 0 = fun _ => 0 := by
      funext x
      unfold pile
      split <;> omega
    rw [zero]
    exact ⟨_, _, Series.empty⟩
  | succ m ih =>
    obtain ⟨u, s, previous⟩ := ih (by omega)
    obtain ⟨t, r, _⟩ := p.stabilizes (Nat.succ_pos m) mk
    exact ⟨_, _, previous.add r (p.pile_stable mk)⟩

/-- All legal choices give the same settled profile and cumulative counts.
At distance i < m from the tip the count is (m − i)(m − i + 1)/2.
The total number of topplings is m(m+1)(m+2)/6. -/
theorem Path.cumulative (p : Path G v k) (mk : m < k)
    (series : Series G (v 0) m h f t) :
    h = pile v k m ∧
    (∀ x, 2 * f x = (m - depth v k x) * (m - depth v k x + 1)) ∧
    6 * t = m * (m+1) * (m+2) := by
  induction series with
  | empty =>
    refine ⟨?_, fun _ => ?_, rfl⟩
    · funext x
      unfold pile
      split <;> omega
    · simp
  | @add n a u s b g t past now done ih =>
    obtain ⟨prev, counts, time⟩ := ih (by omega)
    subst a
    have pair := p.avalanche (Nat.succ_pos n) mk now done
    have duration := p.avalanche_size (Nat.succ_pos n) mk now done
    refine ⟨pair.2, ?_, ?_⟩
    · intro x
      change 2 * (u x + g x) = _
      rw [pair.1, script, Nat.mul_add, counts]
      by_cases hx : depth v k x ≤ n
      · rw [show n + 1 - depth v k x = n - depth v k x + 1 by omega,
          Nat.succ_mul (n - depth v k x) (n - depth v k x + 1 + 1),
          Nat.mul_succ (n - depth v k x) (n - depth v k x + 1)]
        omega
      · rw [Nat.sub_eq_zero_of_le (show n ≤ depth v k x by omega),
          Nat.sub_eq_zero_of_le (show n+1 ≤ depth v k x by omega)]
    · have shift : n * (n + 1) * (n+2) + 3 * ((n + 1) * (n+2)) =
          (n + 1) * (n+2) * (n+3) := by
        rw [Nat.mul_assoc n, ← Nat.add_mul, Nat.mul_comm (n+3)]
      change 6 * (s+t) = (n + 1) * (n+2) * (n+3)
      rw [← shift, ← time, ← duration]
      omega

end Sandpile.Tip

end

end Papers.sandpile_density
