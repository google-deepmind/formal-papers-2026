/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.BudgetTraversal
public import Papers.arxiv_2608_08616.IndexedChoice

/-!
# Interruptible fair-bit draws in randomized counting

The two versions of Algorithm 2 share the same control flow. One uses a uniform
variable as a primitive. The other checks the remaining budget before each fair bit
and each range test. The cost comparison is made before truncation. At any budgets
the bounded program implements the completed paths of its own full execution.
-/

public section

namespace Papers.arxiv_2608_08616

/-- The bound in the bit model is used only to set the global cutoff. -/
abbrev DrawMode := Option ℕ

/-- One uniform domain value is a primitive operation. -/
abbrev DrawMode.primitive : DrawMode := none

/-- Draw each domain index from bits and use q to size the cutoff. -/
abbrev DrawMode.bits (q : ℕ) : DrawMode := some q

/-- Worst expected overhead of one primitive, including every failed range test. -/
@[expose] def DrawMode.factor : DrawMode → ℕ
  | none => 1
  | some q => indexFactor q

lemma DrawMode.one_le (m : DrawMode) : 1 ≤ m.factor := by
  cases m with
  | none => exact le_rfl
  | some q => exact one_le_indexFactor q

/-- The domain bound is required only for the fair-bit comparison. -/
@[expose] def DrawMode.fits (m : DrawMode) (α : Type*) [Fintype α] : Prop :=
  match m with
  | none => True
  | some q => Fintype.card α ≤ q

namespace Budgeted

variable {α β σ : Type*}

/-- Each recursive call generates one more bit only if there is time left. -/
@[expose] noncomputable def word : ℕ → Budgeted ℕ
  | 0 => ret 0
  | l + 1 => (word l).bind fun x =>
    (instruction 0 1 (fun _ => uniformPMF Bool)).map 0 (fun b => if b then 2 ^ l + x else x)

lemma word_implements (l : ℕ) : (word l).Implements (bitWord l) := by
  induction l with
  | zero => exact ret_implements 0
  | succ l ih =>
    rw [word, bitWord]
    exact ih.bind fun _ => (instruction_implements 0 1 (fun _ => uniformPMF Bool)).map _ _

section Choice

variable (α : Type*) [Fintype α]

/-- One word, followed by a checked comparison to the domain size. -/
@[expose] noncomputable def tryIndex : Budgeted (Option α) :=
  (word (Nat.clog 2 (Fintype.card α))).map 1 fun x =>
    if h : x < Fintype.card α then some ((Fintype.equivFin α).symm ⟨x, h⟩) else none

lemma tryIndex_implements : (tryIndex α).Implements (checkedIndexTrial α) := by
  simp only [tryIndex, checkedIndexTrial, indexTrial, addCost, costMap, PMF.map_comp,
    Function.comp_def, Nat.add_zero]
  exact (word_implements _).map _ _

variable [Nonempty α]

/-- Retry out-of-range indices. The only random instructions here are fair bits. -/
@[expose] noncomputable def fromBits : Budgeted α :=
  loop (fun _ : Unit => (tryIndex α).map 0 (fun o => o.elim (Sum.inr ()) Sum.inl)) ()

theorem fromBits_implements : (fromBits α).Implements (chooseIndex α) := by
  rw [fromBits, chooseIndex, rejectLoop]
  refine loop_implements _ (fun _ => (tryIndex_implements α).map _ _) ?_
    (fun _ => rejectLoop_terminates (checkedIndexTrial_pos α)) ()
  intro s z hz
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  simpa only [Nat.add_zero, (checkedIndexTrial_support α w hw).2] using
    Nat.succ_pos (Nat.clog 2 (Fintype.card α))

/-- Draw one variable according to the selected implementation. -/
@[expose] noncomputable def sampleIndex : DrawMode → Budgeted α
  | none => instruction 0 1 (fun _ => uniformPMF α)
  | some _ => fromBits α

end Choice

/-- A full execution realizing the specified law with an interruptible implementation.
In the primitive model even the counters agree exactly with the specification. -/
@[expose] def Realizes (M : Budgeted α) (m : DrawMode) (μ : CostedPMF α) : Prop :=
  ∃ ν, M.Implements ν ∧ TimeRefinement m.factor μ ν ∧ (m = .primitive → ν = μ)

variable {m : DrawMode} {M : Budgeted α} {μ : CostedPMF α}

theorem Implements.realizes (h : M.Implements μ) (m : DrawMode) : M.Realizes m μ :=
  ⟨μ, h, .refl m.one_le _, fun _ => rfl⟩

theorem Realizes.primitive (h : M.Realizes .primitive μ) : M.Implements μ := by
  obtain ⟨ν, hv, _, he⟩ := h
  exact (he rfl) ▸ hv

lemma sampleIndex_realizes (α : Type*) [Fintype α] [Nonempty α] (h : m.fits α) :
    (sampleIndex α m).Realizes m (costDraw 1 (uniformPMF α)) := by
  cases m with
  | none => exact (instruction_implements 0 1 (fun _ => uniformPMF α)).realizes _
  | some q =>
    refine ⟨_, fromBits_implements α, chooseIndex_refines _ ?_, fun h => nomatch h⟩
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.clog_mono_right 2 h) _)

lemma Realizes.map (h : M.Realizes m μ) (dt : ℕ) (f : α → β) :
    (M.map dt f).Realizes m (costMap dt f μ) := by
  obtain ⟨ν, hv, hr, he⟩ := h
  exact ⟨_, hv.map _ _, hr.map m.one_le _ _, fun e => congrArg (costMap dt f) (he e)⟩

theorem Realizes.bind_support {K : α → Budgeted β} {L : α → CostedPMF β}
    (h : M.Realizes m μ) (hk : ∀ s ∈ μ.support, (K s.val).Realizes m (L s.val)) :
    (M.bind K).Realizes m (costBind μ L) := by
  classical
  obtain ⟨ν, hv, hr, he⟩ := h
  have hmap : ν.map CostedOutcome.val = μ.map CostedOutcome.val := by
    refine PMF.ext fun x => ?_
    have hl := hr.law (fun y => if x = y then 1 else 0)
    simpa only [PMF.map_apply, costExp, zero_mul, zero_add, mul_ite, mul_one, mul_zero] using hl
  have hall (x : α) : ∃ ρ, TimeRefinement m.factor (L x) ρ ∧
      (m = .primitive → ρ = L x) ∧
      (x ∈ (μ.map CostedOutcome.val).support → (K x).Implements ρ) := by
    by_cases hx : x ∈ (μ.map CostedOutcome.val).support
    · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      obtain ⟨ρ, hρ, hρr, hρe⟩ := hk _ hz
      exact ⟨ρ, hρr, hρe, fun _ => hρ⟩
    · exact ⟨L x, .refl m.one_le _, fun _ => rfl, fun h' => (hx h').elim⟩
  choose R hrR heR hR using hall
  refine ⟨_, hv.bind_support (L := R) ?_, hr.bind hrR, fun e => ?_⟩
  · intro z hz
    apply hR
    rw [← hmap]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩
  · rw [he e, show R = L from funext fun x => heR x e]

lemma Realizes.bind {K : α → Budgeted β} {L : α → CostedPMF β}
    (h : M.Realizes m μ) (hk : ∀ x, (K x).Realizes m (L x)) :
    (M.bind K).Realizes m (costBind μ L) := h.bind_support fun _ _ => hk _

lemma Realizes.reciprocal {M : Budgeted ℝ} {μ : CostedPMF ℝ} (h : M.Realizes m μ)
    (hτ : pmfNonzeroProb μ < 1) : M.reciprocal.Realizes m (recipSeriesPMF μ) := by
  obtain ⟨ν, hv, hr, he⟩ := h
  have ht : pmfNonzeroProb ν < 1 := (hr.prob (fun x => x ≠ 0)).trans_lt hτ
  exact ⟨_, hv.reciprocal ht, .loop (fun _ => hr.map m.one_le _ _) _ _,
    fun e => congrArg recipSeriesPMF (he e)⟩

lemma Computes.then_realizes {r : α × ℕ} {K : α → Budgeted β} {μ : CostedPMF β}
    (h : M.Computes r) (hk : (K r.1).Realizes m μ) :
    (M.bind K).Realizes m (addCost 0 r.2 μ) := by
  obtain ⟨ν, hv, hr, he⟩ := hk
  exact ⟨_, h.then_run hv, hr.charge m.one_le _ _, fun e => congrArg (addCost _ _) (he e)⟩

lemma before_realizes {K : Unit → Budgeted α} (dq dt : ℕ) (h : (K ()).Realizes m μ) :
    (before dq dt K).Realizes m (addCost dq dt μ) := by
  obtain ⟨ν, hv, hr, he⟩ := h
  exact ⟨_, before_implements dq dt hv, hr.charge m.one_le _ _,
    fun e => congrArg (addCost _ _) (he e)⟩

lemma fold_realizes {f : α → σ → Budgeted σ} {g : α → σ → CostedPMF σ}
    (h : ∀ x s, (f x s).Realizes m (g x s)) (L : List α) (s : σ) :
    (fold f L s).Realizes m (costFold g L s) := by
  induction L generalizing s with
  | nil => exact (ret_implements s).realizes m
  | cons x L ih => exact (h x s).bind ih

lemma Realizes.mul {M N : Budgeted ℝ} {μ ν : CostedPMF ℝ}
    (h : M.Realizes m μ) (h' : N.Realizes m ν) (dt : ℕ) :
    (Budgeted.mul dt M N).Realizes m (costMul dt μ ν) :=
  h.bind fun _ => h'.map _ _

lemma product_realizes (dt : ℕ) (L : List α) {f : α → Budgeted ℝ} {g : α → CostedPMF ℝ}
    (h : ∀ x ∈ L, (f x).Realizes m (g x)) :
    (product dt (L.map f)).Realizes m (costProdList dt (L.map g)) := by
  induction L with
  | nil => exact (ret_implements 1).realizes _
  | cons x L ih =>
    exact (h x List.mem_cons_self).mul (ih fun y hy => h y (List.mem_cons_of_mem x hy)) dt

lemma Realizes.average {M : Budgeted ℝ} {μ : CostedPMF ℝ} (h : M.Realizes m μ) (n : ℕ) :
    (M.average n).Realizes m (costIidAvg μ n) := by
  have hs (j : ℕ) : (M.iidSum j).Realizes m (costIidSum μ j) := by
    induction j with
    | zero => exact (ret_implements 0).realizes _
    | succ j ih => exact ih.bind fun _ => h.map _ _
  exact (hs n).map _ _

end Budgeted

end Papers.arxiv_2608_08616
