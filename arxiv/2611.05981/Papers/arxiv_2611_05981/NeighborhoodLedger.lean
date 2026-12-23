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

public import Papers.arxiv_2611_05981.NeighborhoodCompare
public import Papers.arxiv_2611_05981.RepairForcingBag

/-!
# The exposed part of an active neighborhood
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

/-- Discovered variables, the variables whose rows have been inspected,
their distances from the root, and the clauses first found at each row. -/
structure Ledger (n k : ℕ) where
  /-- All labels discovered so far, including the root. -/
  seen : Finset (Fin n)
  /-- Labels at which all incident clauses have been inspected. -/
  done : Finset (Fin n)
  /-- Recorded distance from the root in variable steps. -/
  level : Fin n → ℕ
  /-- Occurrences first exposed at each inspected label. -/
  row : Fin n → Multiset (RandomClause n k)

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}

/-- The aggregate formula records each occurrence at the first inspected variable. -/
@[expose] def Ledger.form (L : Ledger n k) := ∑ v ∈ L.done, L.row v

theorem mem_form : c ∈ L.form ↔ ∃ v ∈ L.done, c ∈ L.row v := Multiset.mem_sum

/-- Number of occurrences at a variable, with multiplicities. -/
@[expose] def degree (A : Multiset (RandomClause n k)) (v : Fin n) :=
  A.countP fun c ↦ v ∈ (drawClause c).vars

theorem degree_add (A R : Multiset (RandomClause n k)) (v : Fin n) :
    degree (A + R) v = degree A v + degree R v := Multiset.countP_add _ _ _

theorem degree_zero {A : Multiset (RandomClause n k)} (h : ∀ c ∈ A, v ∉ (drawClause c).vars) :
    degree A v = 0 := by
  rw [degree, Multiset.countP_eq_card_filter, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  exact h

/-- Unexamined variables strictly inside the chosen radius. -/
@[expose] def Ledger.pending (L : Ledger n k) (H : ℕ) :=
  L.seen.filter fun v ↦ L.level v < H ∧ v ∉ L.done

theorem mem_pending : v ∈ L.pending H ↔ v ∈ L.seen ∧ L.level v < H ∧ v ∉ L.done := mem_filter

/-- Invariants of a partially explored tree. No order of exposing siblings
or processing vertices on different levels is required. -/
structure Well (L : Ledger n k) (z : Assignment n) (o : Fin n) (H : ℕ) : Prop where
  root : o ∈ L.seen
  zero : L.level o = 0
  depth : ∀ v ∈ L.seen, L.level v ≤ H
  inside : ∀ v ∈ L.done, v ∈ L.seen ∧ L.level v < H
  marks : ∀ v ∈ L.done, ∀ c ∈ L.row v, Escape.active z c ∧ v ∈ (drawClause c).vars
  step : ∀ v ∈ L.done, ∀ c ∈ L.row v, ∀ u ∈ (drawClause c).vars.erase v,
    u ∈ L.seen ∧ L.level u = L.level v + 1
  reached : ∀ u ∈ L.seen, u ≠ o → ∃ v ∈ L.done, ∃ c ∈ L.row v,
    u ∈ (drawClause c).vars.erase v
  cap : ∀ v ∈ L.seen, degree L.form v ≤ if v ∈ L.done then k ^ 4 else 1
  size : L.seen.card = 1 + (k - 1) * L.form.card

theorem Well.sub (h : Well L z o H) : L.done ⊆ L.seen := fun _ hv ↦ (h.inside _ hv).1

theorem Well.active_clause (h : Well L z o H) (hc : c ∈ L.form) : Escape.active z c := by
  obtain ⟨v, hv, hh⟩ := mem_form.mp hc
  exact (h.marks v hv c hh).1

theorem Well.scope (h : Well L z o H) (hc : c ∈ L.form) : (drawClause c).vars ⊆ L.seen := by
  obtain ⟨v, hv, hh⟩ := mem_form.mp hc
  intro u hu
  by_cases he : u = v
  · exact he.symm ▸ h.sub hv
  exact (h.step v hv c hh u (mem_erase.mpr ⟨he, hu⟩)).1

/-- Further exposures preserve the distances and rows already learned. -/
structure Extends (L M : Ledger n k) : Prop where
  seen : L.seen ⊆ M.seen
  done : L.done ⊆ M.done
  level : ∀ v ∈ L.seen, M.level v = L.level v
  row : ∀ v ∈ L.done, M.row v = L.row v

theorem Extends.refl (L : Ledger n k) : Extends L L :=
  ⟨Subset.rfl, Subset.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem Extends.trans (h : Extends L M) (g : Extends M N) : Extends L N :=
  ⟨h.seen.trans g.seen, h.done.trans g.done, fun v hv ↦
    (g.level v (h.seen hv)).trans (h.level v hv), fun v hv ↦
    (g.row v (h.done hv)).trans (h.row v hv)⟩

/-- Start with the root and no sampled occurrences. -/
@[expose] def start (k : ℕ) (o : Fin n) : Ledger n k := ⟨{o}, ∅, fun _ ↦ 0, fun _ ↦ 0⟩

theorem well_start (k H : ℕ) (z : Assignment n) (o : Fin n) : Well (start k o) z o H := by
  constructor <;> simp [start, Ledger.form, degree]

end

end

end Papers.arxiv_2611_05981.Neighborhood
