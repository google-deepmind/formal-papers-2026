/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Std

/-!
# Residual caching in a fixed variable order

This file adapts the companion Lean evidence for Ilakkuvaselvi Manoharan,
*Residual Compression in SAT Search and the P versus NP Problem*,
Preprints.org (2026), DOI 10.20944/preprints202612.0693.v1, CC BY 4.0.
The source and adaptation scope are recorded in the package README.
-/

public section

namespace Papers.manoharan_residual_compression_sat

namespace SatBoundary

/-- A variable identifier and the truth value that satisfies it. -/
abbrev Literal := Nat × Bool
/-- A disjunction of the listed literals in the source representation. -/
abbrev Clause := List Literal
/-- The ordered list of clauses retained by the residual model. -/
abbrev CNF := List Clause
/-- A Boolean valuation on natural-number variable identifiers. -/
abbrev Assignment := Nat → Bool

/-- An assigned variable is active when it occurs in a clause with an unassigned variable. -/
def boundary (f : CNF) (assigned : Nat → Bool) (v : Nat) : Prop :=
  assigned v = true ∧
    ∃ c ∈ f, (∃ l ∈ c, l.1 = v) ∧ ∃ u ∈ c, assigned u.1 = false

/-- Drop a satisfied clause, or remove from it all already assigned literals. -/
def restrictClause (assigned : Nat → Bool) (a : Assignment) (c : Clause) :
    Option Clause :=
  if c.any (fun l => assigned l.1 && (a l.1 == l.2)) then none
  else some (c.filter (fun l => !assigned l.1))

/-- Restrict each clause under the partial valuation, maintaining its original order. -/
def residual (f : CNF) (assigned : Nat → Bool) (a : Assignment) : CNF :=
  f.filterMap (restrictClause assigned a)

/-- All clauses whose variables are already assigned are satisfied by the valuation. -/
def survives (f : CNF) (assigned : Nat → Bool) (a : Assignment) : Prop :=
  ∀ c ∈ f, (∀ l ∈ c, assigned l.1 = true) →
    c.any (fun l => assigned l.1 && (a l.1 == l.2)) = true

private theorem filterMap_eq_of_agree {α β : Type} (xs : List α)
    (f g : α → Option β) (h : ∀ x ∈ xs, f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.filterMap_cons, head, tail]

private theorem any_eq_of_agree {α : Type} (xs : List α)
    (f g : α → Bool) (h : ∀ x ∈ xs, f x = g x) :
    xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.any_cons, head, tail]

/-- The residual depends only on the assigned variables in mixed clauses,
    provided all fully assigned clauses are already satisfied. -/
theorem residual_eq_of_agree_on_boundary
    (f : CNF) (assigned : Nat → Bool) (a b : Assignment)
    (ha : survives f assigned a) (hb : survives f assigned b)
    (agree : ∀ v, boundary f assigned v → a v = b v) :
    residual f assigned a = residual f assigned b := by
  unfold residual
  apply filterMap_eq_of_agree
  intro c hc
  unfold restrictClause
  by_cases h : ∃ u ∈ c, assigned u.1 = false
  · have eq : c.any (fun l => assigned l.1 && (a l.1 == l.2)) =
        c.any (fun l => assigned l.1 && (b l.1 == l.2)) := by
      apply any_eq_of_agree
      intro l hl
      cases has : assigned l.1
      · simp
      · have hab := agree l.1 ⟨has, c, hc, ⟨l, hl, rfl⟩, h⟩
        simp [hab]
    rw [eq]
  · have full : ∀ l ∈ c, assigned l.1 = true := by
      intro l hl
      cases has : assigned l.1
      · exact False.elim (h ⟨l, hl, has⟩)
      · rfl
    simp [ha c hc full, hb c hc full]

end SatBoundary

namespace SatBoundary.SharedVariableExample

-- Variable IDs are z = 0, x₁ = 1, y₁ = 2, x₂ = 3, y₂ = 4.
/-- The gated equality formula for two pairs of visible variables. -/
def formula : CNF :=
  [[(1, false), (2, true), (0, true)],
   [(1, true), (2, false), (0, true)],
   [(3, false), (4, true), (0, true)],
   [(3, true), (4, false), (0, true)]]

/-- The two clauses for the second pair after eliminating the gate and first pair. -/
def secondPair : CNF := [[(3, false), (4, true)], [(3, true), (4, false)]]

/-- Assign precisely the variables with indices at most the given index. -/
def assignedThrough (last : Nat) : Nat → Bool := fun v => v <= last

/-- The values for the gate and first pair in the two-pair example. -/
def values (z x y : Bool) : Assignment
  | 0 => z
  | 1 => x
  | 2 => y
  | _ => false

theorem z_true :
    residual formula (assignedThrough 0) (values true false false) = [] := by decide

theorem z_false :
    residual formula (assignedThrough 0) (values false false false) =
      [[(1, false), (2, true)], [(1, true), (2, false)]] ++ secondPair := by decide

theorem x_false :
    residual formula (assignedThrough 1) (values false false false) =
      [[(2, false)]] ++ secondPair := by decide

theorem x_true :
    residual formula (assignedThrough 1) (values false true false) =
      [[(2, true)]] ++ secondPair := by decide

theorem matching_pair_merges (b : Bool) :
    residual formula (assignedThrough 2) (values false b b) = secondPair := by
  cases b <;> decide

theorem mismatching_pair_is_contradictory (b : Bool) :
    [] ∈ residual formula (assignedThrough 2) (values false b (!b)) := by
  cases b <;> decide

end SatBoundary.SharedVariableExample

namespace SatBoundary.SharedVariableFamily

/-- With z fixed to false, pair i uses variables 2*i+1 and 2*i+2.
    Variable 0 is reserved for z in the original formula. -/
def pair (i : Nat) : CNF :=
  [[(2*i+1, false), (2*i+2, true)], [(2*i+1, true), (2*i+2, false)]]

/-- The ungated equality clauses for consecutive pairs starting at the supplied index. -/
def pairs (start : Nat) : Nat → CNF
  | 0 => []
  | m+1 => pair start ++ pairs (start+1) m

/-- Add a common positive gate to all equality clauses. -/
def gated (m : Nat) : CNF := (pairs 0 m).map (fun c => (0, true) :: c)

private theorem pair_vars (start m : Nat) :
    ∀ c ∈ pairs start m, ∀ l ∈ c, 2*start < l.1 := by
  induction m generalizing start with
  | zero => simp [pairs]
  | succ m ih =>
    intro c hc l hl
    simp only [pairs, List.mem_append] at hc
    rcases hc with hc | hc
    · simp [pair] at hc
      rcases hc with rfl | rfl <;> simp at hl <;>
        rcases hl with rfl | rfl <;> simp <;> omega
    · have h := ih (start+1) c hc l hl
      omega

private theorem restrict_none_assigned (mask : Nat → Bool) (a : Assignment)
    (c : Clause) (h : ∀ l ∈ c, mask l.1 = false) :
    restrictClause mask a c = some c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    have ht := ih (fun u hu => h u (by simp [hu]))
    have hh := h l (by simp)
    unfold restrictClause at ht ⊢
    split at ht
    · contradiction
    · rename_i hn
      simp [hh, hn, Option.some.inj ht]

private theorem filterMap_eq_self {f : Clause → Option Clause} (cs : CNF)
    (h : ∀ c ∈ cs, f c = some c) : cs.filterMap f = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [h c (by simp), ih (fun d hd => h d (by simp [hd]))]

theorem ungate (m : Nat) (z : Bool) :
    residual (gated m) (fun v => v == 0) (fun _ => z) =
      if z then [] else pairs 0 m := by
  cases z
  · unfold gated residual
    rw [List.filterMap_map]
    apply filterMap_eq_self
    intro c hc
    change restrictClause (fun v => v == 0) (fun _ => false) ((0, true) :: c) = some c
    have h := restrict_none_assigned (fun v => v == 0) (fun _ => false) c
      (fun l hl => by have := pair_vars 0 m c hc l hl; simp; omega)
    unfold restrictClause at h ⊢
    split at h
    · contradiction
    · rename_i hn
      have hz : (0, false) ∉ c := by
        intro hz
        have hp := pair_vars 0 m c hc (0, false) hz
        simp at hp
      simpa [hn, hz] using h
  · unfold gated residual
    rw [List.filterMap_map]
    simp [Function.comp_def, restrictClause]

/-- Mark only the two variables of the specified pair as assigned. -/
def pairMask (i v : Nat) : Bool := (v == 2*i+1) || (v == 2*i+2)
/-- Assign the supplied values to the specified pair. -/
def pairAssignment (i : Nat) (x y : Bool) (v : Nat) : Bool :=
  if v == 2*i+1 then x else y

theorem pair_step (i m : Nat) (x y : Bool) :
    residual (pairs i (m+1)) (pairMask i) (pairAssignment i x y) =
      (if x == y then [] else [[]]) ++ pairs (i+1) m := by
  have tail :
      (pairs (i+1) m).filterMap (restrictClause (pairMask i) (pairAssignment i x y)) =
        pairs (i+1) m := by
    apply filterMap_eq_self
    intro c hc
    apply restrict_none_assigned
    intro l hl
    have h := pair_vars (i+1) m c hc l hl
    have h1 : l.1 ≠ 2*i+1 := by omega
    have h2 : l.1 ≠ 2*i+2 := by omega
    simp [pairMask, h1, h2]
  cases x <;> cases y <;>
    simp [residual, pairs, tail, pair, pairMask, pairAssignment, restrictClause ]

/-- Count the generated tasks in the schedule certified by pair_step:
    two x children, four y children, then one shared continuation. -/
def pairTasks : Nat → Nat
  | 0 => 0
  | m+1 => 2 + 4 + pairTasks m

/-- Includes the root and both z branches, even if z=true already settles SAT. -/
theorem total_tasks (m : Nat) : 3 + pairTasks m = 6*m + 3 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pairTasks]; omega

end SatBoundary.SharedVariableFamily

namespace SatBoundary.ResidualSubsumption

/-- A valuation satisfies each of the clauses in an ordered CNF. -/
def Satisfies (a : Assignment) (f : CNF) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

/-- Every valuation satisfying the stronger formula also satisfies the weaker one. -/
def Entails (stronger weaker : CNF) : Prop :=
  ∀ a, Satisfies a stronger → Satisfies a weaker

theorem entails_of_clause_subsumption {stronger weaker : CNF}
    (covered : ∀ c ∈ weaker, ∃ d ∈ stronger, ∀ l ∈ d, l ∈ c) :
    Entails stronger weaker := by
  intro a ha c hc
  obtain ⟨d, hd, subset⟩ := covered c hc
  obtain ⟨l, hl, value⟩ := ha d hd
  exact ⟨l, subset l hl, value⟩

/-- In a disjunction of residuals, a weaker residual covers a stronger one. -/
theorem discard_entailed_branch {stronger weaker : CNF}
    (h : Entails stronger weaker) :
    (∃ a, Satisfies a stronger ∨ Satisfies a weaker) ↔
      (∃ a, Satisfies a weaker) := by
  constructor
  · rintro ⟨a, ha | ha⟩
    · exact ⟨a, h a ha⟩
    · exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Or.inr ha⟩

end SatBoundary.ResidualSubsumption

namespace SatBoundary.ResidualSubsumption

/-- Residual after the x variables in the gated equality family are fixed.
    Here z is explicit and y encodes values of the remaining variables. -/
def accepts {m : Nat} (pattern y : Fin m → Bool) (z : Bool) : Prop :=
  ∀ i, y i = pattern i ∨ z = true

theorem patterns_eq_of_entails {m : Nat} {p q : Fin m → Bool}
    (h : ∀ y z, accepts p y z → accepts q y z) : p = q := by
  funext i
  have hp : accepts p p false := fun _ => Or.inl rfl
  rcases h p false hp i with hi | hi
  · exact hi
  · contradiction

end SatBoundary.ResidualSubsumption

namespace SatBoundary.SharedCircuits

/-- A shared guard can be factored out of a group of residuals. -/
theorem factor_shared_guard {α : Type} (guard : Prop)
    (group : α → Prop) (witness : α) :
    (∃ i, guard ∨ group i) ↔ guard ∨ ∃ i, group i := by
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact Or.inl hi
    · exact Or.inr ⟨i, hi⟩
  · rintro (hg | ⟨i, hi⟩)
    · exact ⟨witness, Or.inl hg⟩
    · exact ⟨i, Or.inr hi⟩

/-- The disjunction of all 2^m connected residuals from the gated family
    is represented by the single Boolean constant true. -/
theorem gated_group_is_true {m : Nat} (y : Fin m → Bool) (z : Bool) :
    (∃ pattern : Fin m → Bool, ResidualSubsumption.accepts pattern y z) ↔ True := by
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨y, fun _ => Or.inl rfl⟩

/-- A variable split is existential quantification of that Boolean input. -/
theorem split_bool (f : Bool → Prop) :
    (∃ x, f x) ↔ (f false ∨ f true) := by
  constructor
  · rintro ⟨x, hx⟩
    cases x
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hf | ht)
    · exact ⟨false, hf⟩
    · exact ⟨true, ht⟩

end SatBoundary.SharedCircuits

namespace SatBoundary.HiddenSelectors

/-- Projecting out a nonempty set of enabled selectors yields an OR of pairs. -/
theorem eliminate_selectors {m : Nat} (a b : Fin m → Bool) :
    (∃ s : Fin m → Bool, (∃ i, s i = true) ∧
      (∀ i, s i = true → a i = true ∧ b i = true)) ↔
      ∃ i, a i = true ∧ b i = true := by
  classical
  constructor
  · rintro ⟨s, ⟨i, hi⟩, hs⟩
    exact ⟨i, hs i hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨fun j => decide (j = i), ⟨i, by simp⟩, ?_⟩
    intro j hj
    have hji : j = i := of_decide_eq_true hj
    subst j
    exact hi

end SatBoundary.HiddenSelectors

namespace SatBoundary.HiddenSelectors

/-- A Boolean expression over inputs, false, binary AND, and binary OR. -/
inductive Circuit where
  | zero
  | input (id : Nat)
  | andGate (left right : Circuit)
  | orGate (left right : Circuit)

/-- Evaluate the gates of a circuit under a Boolean valuation. -/
def Circuit.eval (a : Nat → Bool) : Circuit → Bool
  | .zero => false
  | .input i => a i
  | .andGate l r => l.eval a && r.eval a
  | .orGate l r => l.eval a || r.eval a

/-- Count the binary gates, treating inputs and the false constant as free. -/
def Circuit.gates : Circuit → Nat
  | .zero | .input _ => 0
  | .andGate l r | .orGate l r => 1 + l.gates + r.gates

/-- Build a conjunction for each pair and join them by disjunction. -/
def compilePairs : List (Nat × Nat) → Circuit
  | [] => .zero
  | (x, y) :: rest =>
    .orGate (.andGate (.input x) (.input y)) (compilePairs rest)

theorem compilePairs_correct (a : Nat → Bool) (ps : List (Nat × Nat)) :
    (compilePairs ps).eval a = true ↔
      ∃ p ∈ ps, a p.1 = true ∧ a p.2 = true := by
  induction ps with
  | nil => simp [compilePairs, Circuit.eval]
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    simp [compilePairs, Circuit.eval, ih]

theorem compilePairs_gates (ps : List (Nat × Nat)) :
    (compilePairs ps).gates = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    simp [compilePairs, Circuit.gates, ih]
    omega

end SatBoundary.HiddenSelectors

namespace SatBoundary.SharedCircuits

/-- Keep the independent subcircuit once and cofactor the entire dependent
    conjunction using the same value in every clause. -/
theorem factor_independent_constraint (independent : Bool)
    (dependent : Bool → Bool) :
    (∃ x, (independent && dependent x) = true) ↔
      (independent && (dependent false || dependent true)) = true := by
  rw [split_bool]
  cases independent <;> simp

/-- Independently eliminating a shared variable from the two constraints
    can turn a contradiction into a satisfiable result. -/
theorem shared_choice_is_necessary :
    (∃ x : Bool, x = true) ∧ (∃ x : Bool, (!x) = true) ∧
      ¬ (∃ x : Bool, x = true ∧ (!x) = true) := by
  refine ⟨⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  rintro ⟨x, hx, hn⟩
  subst x
  contradiction

end SatBoundary.SharedCircuits

namespace SatBoundary.SharedCircuits

/-- A single cached Boolean can serve both cofactors exactly when their
    outputs agree on the remaining inputs. -/
theorem one_value_for_both_iff (dependent : Bool → Bool) :
    (∃ cached, cached = dependent false ∧ cached = dependent true) ↔
      dependent false = dependent true := by
  constructor
  · rintro ⟨cached, hfalse, htrue⟩
    exact hfalse.symm.trans htrue
  · intro h
    exact ⟨dependent false, rfl, h⟩

theorem input_cannot_share_both_values :
    ¬ (∃ cached : Bool, cached = (fun x : Bool => x) false ∧
      cached = (fun x : Bool => x) true) := by
  intro h
  have eq := (one_value_for_both_iff (fun x : Bool => x)).mp h
  contradiction

end SatBoundary.SharedCircuits

namespace SatBoundary.InputCache

/-- Enumerate the binary words of the indicated length, with both possible leading bits. -/
def keys : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (keys n).map (false :: ·) ++ (keys n).map (true :: ·)

theorem keys_length (n : Nat) : (keys n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [keys, ih, Nat.pow_succ, Nat.mul_two]

theorem keys_nodup (n : Nat) : (keys n).Nodup := by
  induction n with
  | zero => simp [keys]
  | succ n ih =>
    rw [keys, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map (false :: ·) (by intro a b hab h; exact hab (List.cons.inj h).2) ih
    · exact List.Pairwise.map (true :: ·) (by intro a b hab h; exact hab (List.cons.inj h).2) ih
    · simp


end SatBoundary.InputCache

namespace SatBoundary.ResidualCache

/-- The clauses left by a pattern of x values in the gated equality
    example, with z at index 0 and consecutive y variables from start. -/
def residualKey (start : Nat) : List Bool → CNF
  | [] => []
  | b :: bs => [(start, b), (0, true)] :: residualKey (start+1) bs

theorem residualKey_injective (start : Nat) (a b : List Bool)
    (h : residualKey start a = residualKey start b) : a = b := by
  induction a generalizing start b with
  | nil => cases b <;> simp_all [residualKey]
  | cons x xs ih =>
    cases b with
    | nil => simp [residualKey] at h
    | cons y ys =>
      simp only [residualKey, List.cons.injEq, Prod.mk.injEq, true_and] at h
      rw [h.1.1, ih (start+1) ys h.2]

theorem distinct_residual_keys (m : Nat) :
    let rs := (InputCache.keys m).map (residualKey 1)
    rs.Nodup ∧ rs.length = 2^m := by
  constructor
  · exact List.Pairwise.map (residualKey 1)
      (fun a b hab h => hab (residualKey_injective 1 a b h))
      (InputCache.keys_nodup m)
  · simp [InputCache.keys_length]

end SatBoundary.ResidualCache

namespace SatBoundary.AdaptiveOrdering

/-- Nodes carry arbitrary residual data. Child computation may inspect that
    data and choose a different unassigned variable in each branch. -/
def leaves {State : Type} (next : State → Bool → State) :
    Nat → State → Nat
  | 0, _ => 1
  | depth+1, state =>
    leaves next depth (next state false) + leaves next depth (next state true)

theorem full_expansion_leaves {State : Type} (next : State → Bool → State)
    (depth : Nat) (state : State) : leaves next depth state = 2^depth := by
  induction depth generalizing state with
  | zero => rfl
  | succ depth ih => simp [leaves, ih, Nat.pow_succ, Nat.mul_two]

/-- Adaptive choice preserves existence of a witness when the two children
    retain exactly the completions with the corresponding variable value. -/
theorem split_on_chosen_variable (solutions : Assignment → Prop)
    (chosen : Nat) :
    (∃ a, solutions a) ↔
      (∃ a, solutions a ∧ a chosen = false) ∨
      (∃ a, solutions a ∧ a chosen = true) := by
  constructor
  · rintro ⟨a, ha⟩
    cases h : a chosen
    · exact Or.inl ⟨a, ha, h⟩
    · exact Or.inr ⟨a, ha, h⟩
  · rintro (⟨a, ha, _⟩ | ⟨a, ha, _⟩) <;> exact ⟨a, ha⟩

end SatBoundary.AdaptiveOrdering

namespace SatBoundary.ConflictCaching

open ResidualSubsumption

/-- A total valuation agrees with the partial valuation on every assigned variable. -/
def Extends (mask : Nat → Bool) (partialValues full : Assignment) : Prop :=
  ∀ v, mask v = true → full v = partialValues v

/-- A derived conflict clause can exclude a partial assignment when
    every completion falsifies that clause. -/
theorem prune_by_learned_clause (f : CNF) (c : Clause)
    (mask : Nat → Bool) (partialValues : Assignment)
    (entailed : Entails f [c])
    (falsified : ∀ l ∈ c, mask l.1 = true ∧ partialValues l.1 ≠ l.2) :
    ¬ ∃ a, Satisfies a f ∧ Extends mask partialValues a := by
  rintro ⟨a, ha, hext⟩
  obtain ⟨l, hl, hval⟩ := entailed a ha c (by simp)
  obtain ⟨hm, hne⟩ := falsified l hl
  exact hne ((hext l.1 hm).symm.trans hval)

/-- Permanent learning only strengthens the constraints. An UNSAT result
    cached for the previous residual remains valid after adding clauses. -/
theorem cached_unsat_after_learning (residual learned : CNF)
    (cached : ¬ ∃ a, Satisfies a residual) :
    ¬ ∃ a, Satisfies a (residual ++ learned) := by
  rintro ⟨a, ha⟩
  apply cached
  exact ⟨a, fun c hc => ha c (List.mem_append_left learned hc)⟩

end SatBoundary.ConflictCaching

namespace SatBoundary.AdaptiveOrdering

/-- If every distinct pair occurs together in a clause, every assigned
    variable remains on the boundary whenever some variable is unassigned. -/
theorem dense_boundary (f : CNF) (assigned : Nat → Bool)
    (pairClause : ∀ u v : Nat, u ≠ v →
      ∃ c ∈ f, (u, true) ∈ c ∧ (v, true) ∈ c)
    (remaining : ∃ v, assigned v = false) (u : Nat)
    (hu : assigned u = true) : boundary f assigned u := by
  obtain ⟨v, hv⟩ := remaining
  have different : u ≠ v := by
    intro h
    subst v
    rw [hu] at hv
    contradiction
  obtain ⟨c, hc, huc, hvc⟩ := pairClause u v different
  exact ⟨hu, c, hc, ⟨(u, true), huc, rfl⟩, ⟨(v, true), hvc, hv⟩⟩

end SatBoundary.AdaptiveOrdering

namespace SatBoundary.TaskBound

private theorem mem_keys_of_length (key : List Bool) :
    key ∈ InputCache.keys key.length := by
  induction key with
  | nil => simp [InputCache.keys]
  | cons bit tail ih =>
    cases bit <;> simp [InputCache.keys, ih]

/-- A surviving representative is uniquely determined, up to its residual, by its
    values on a list covering the boundary. The list can include additional variables. -/
theorem frontier_length_le (f : CNF) (assigned : Nat → Bool)
    (boundaryVars : List Nat) (parents : List Assignment)
    (covers : ∀ v, boundary f assigned v → v ∈ boundaryVars)
    (live : ∀ a ∈ parents, survives f assigned a)
    (distinct : (parents.map (residual f assigned)).Nodup) :
    parents.length ≤ 2 ^ boundaryVars.length := by
  let key (a : Assignment) := boundaryVars.map a
  have keyDistinct : (parents.map key).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp distinct)
    intro a c ha hc different same
    have agree : ∀ v, boundary f assigned v → a v = c v := by
      intro v hv
      exact List.map_inj_left.mp same v (covers v hv)
    have equal := residual_eq_of_agree_on_boundary f assigned a c
      (live a ha) (live c hc) agree
    exact different equal
  have subset : parents.map key ⊆ InputCache.keys boundaryVars.length := by
    intro bits hbits
    rcases List.mem_map.mp hbits with ⟨a, _, rfl⟩
    simpa [key] using mem_keys_of_length (key a)
  simpa [InputCache.keys_length] using keyDistinct.length_le_of_subset subset

/-- The two children generated from every retained representative, before pruning. -/
def children (v : Nat) (parents : List Assignment) : List Assignment :=
  parents.flatMap fun a =>
    [fun x => if x = v then false else a x, fun x => if x = v then true else a x]

private theorem children_length (v : Nat) (parents : List Assignment) :
    (children v parents).length = 2 * parents.length := by
  induction parents with
  | nil => simp [children]
  | cons a rest ih =>
    simp only [children, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem sum_le_length_mul (xs : List Nat) (cap : Nat)
    (bounded : ∀ x ∈ xs, x ≤ cap) : xs.sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have head := bounded x (by simp)
    have tail := ih (fun y hy => bounded y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Count the root and every generated child in a fixed variable order.
    At each cut the retained assignments must survive and have pairwise distinct
    residuals. The theorem allows early pruning, represented by empty frontiers. -/
theorem fixed_order_task_bound (f : CNF) (order : List Nat) (b : Nat)
    (parents : Fin order.length → List Assignment)
    (boundaryVars : Fin order.length → List Nat)
    (covers : ∀ i v, boundary f (fun x => (order.take i.val).contains x) v →
      v ∈ boundaryVars i)
    (width : ∀ i, (boundaryVars i).length ≤ b)
    (live : ∀ i a, a ∈ parents i →
      survives f (fun x => (order.take i.val).contains x) a)
    (distinct : ∀ i,
      ((parents i).map (residual f (fun x => (order.take i.val).contains x))).Nodup) :
    1 + (List.ofFn fun i => (children order[i] (parents i)).length).sum ≤
      1 + 2 * order.length * 2 ^ b := by
  let counts := List.ofFn fun i => (children order[i] (parents i)).length
  have bound := sum_le_length_mul counts (2 * 2 ^ b) (by
    intro count hcount
    rcases List.mem_ofFn.mp hcount with ⟨i, rfl⟩
    rw [children_length]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (frontier_length_le f _ (boundaryVars i) (parents i)
      (covers i) (live i) (distinct i)) (Nat.pow_le_pow_right (by decide) (width i)))
  have size : counts.length = order.length := List.length_ofFn
  rw [size] at bound
  simpa only [counts, ← Nat.mul_assoc, Nat.mul_comm order.length 2] using
    Nat.add_le_add_left bound 1

/-- A nontrivial two-cut example has one frontier of size one and one of size two.
Both assignments at the second cut survive, and their residuals differ. -/
private theorem two_cut_witness :
    let order : List Nat := [0, 1]
    let f : CNF := [[(0, true), (1, true)]]
    let parents : Fin order.length → List Assignment := fun i =>
      if i.val = 0 then [fun _ => false] else [fun _ => false, fun v => v == 0]
    (1 + (List.ofFn fun i => (children order[i] (parents i)).length).sum = 7) ∧
      (∀ i a, a ∈ parents i → survives f (fun v => (order.take i.val).contains v) a) ∧
      (∀ i, ((parents i).map (residual f (fun v => (order.take i.val).contains v))).Nodup) := by
  let order : List Nat := [0, 1]
  let f : CNF := [[(0, true), (1, true)]]
  let parents : Fin order.length → List Assignment := fun i =>
    if i.val = 0 then [fun _ => false] else [fun _ => false, fun v => v == 0]
  change (1 + (List.ofFn fun i => (children order[i] (parents i)).length).sum = 7) ∧
    (∀ i a, a ∈ parents i → survives f (fun v => (order.take i.val).contains v) a) ∧
    (∀ i, ((parents i).map (residual f (fun v => (order.take i.val).contains v))).Nodup)
  have cuts (i : Fin order.length) : i.val = 0 ∨ i.val = 1 := by
    have hi : i.val < 2 := i.isLt
    omega
  refine ⟨by decide, ?_, ?_⟩
  · intro i a _ c hc fullyAssigned
    simp [f] at hc
    subst c
    have h := fullyAssigned (1, true) (by simp)
    rcases cuts i with hi | hi <;> simp [order, hi] at h
  · decide

end SatBoundary.TaskBound

end Papers.manoharan_residual_compression_sat
