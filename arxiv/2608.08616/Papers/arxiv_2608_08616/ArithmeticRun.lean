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

public import Papers.arxiv_2608_08616.BudgetChoice

/-!
# Section 5.3: changing the representation of a counting program

The estimators in the moment calculations take values in the reals. A second implementation
can return an integer, or a numerator and a denominator, and pay for individual operations
according to the lengths of their inputs. The decoding function occurs only in the proof.

`QuerySimulation` compares the output laws and expected oracle costs. The time account is
separate, since a single multiplication can now cost an unbounded number of digit operations.
For a budgeted computation we compare completed runs, retaining the joint law of both counters
before interruption. In particular, a time cutoff may bias the result.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_08616

variable {α β γ δ σ τ : Type*}

/-- Expected steps, with no integrability precondition. -/
@[expose] noncomputable def work (μ : CostedPMF α) : ℝ≥0∞ := costExp 0 1 μ (fun _ => 0)

lemma work_bind (μ : CostedPMF α) (K : α → CostedPMF β) :
    work (costBind μ K) = work μ + costExp 0 0 μ (fun x => work (K x)) := by
  rw [work, costExp_costBind, costExp_eq_weighted]
  simp only [work, zero_mul, one_mul, zero_add]

lemma work_addCost (q t : ℕ) (μ : CostedPMF α) :
    work (addCost q t μ) = t + work μ := by
  simp only [work, costExp_addCost, zero_mul, one_mul, zero_add]

lemma work_pure (x : α) : work (costPure x) = 0 := costExp_costPure _ _ _ _

lemma costExp_support_mono (a b : ℝ≥0∞) (μ : CostedPMF α) {f g : α → ℝ≥0∞}
    (h : ∀ z ∈ μ.support, f z.val ≤ g z.val) : costExp a b μ f ≤ costExp a b μ g := by
  refine tsum_le_tsum fun z => ?_
  by_cases hz : μ z = 0
  · simp [hz]
  · exact mul_le_mul_right (add_le_add le_rfl (h z ((PMF.mem_support_iff _ _).mpr hz))) _

/-- The implementation `ν` has the reference output distribution after decoding and
uses at most the reference expected number of queries. -/
structure QuerySimulation (f : α → β) (ν : CostedPMF α) (μ : CostedPMF β) : Prop where
  law : ∀ g, costExp 0 0 ν (fun x => g (f x)) = costExp 0 0 μ g
  queries : costExp 1 0 ν (fun _ => 0) ≤ costExp 1 0 μ (fun _ => 0)

namespace QuerySimulation

variable {f : α → β} {g : γ → δ} {ν : CostedPMF α} {μ : CostedPMF β}

lemma of_timeRefinement {F : ℕ} {ρ : CostedPMF α} (h : TimeRefinement F ν ρ) :
    QuerySimulation id ρ ν := by
  refine ⟨h.law, ?_⟩
  have hq := h.work 1 0 (fun _ => 1)
  rwa [weightedWork_one, zero_mul, weightedWork_one] at hq

lemma pure (f : α → β) (x : α) : QuerySimulation f (costPure x) (costPure (f x)) := by
  constructor
  · intro g
    rw [costExp_costPure, costExp_costPure]
  · rw [costExp_costPure, costExp_costPure]

lemma prob (h : QuerySimulation f ν μ) (P : β → Prop) :
    pmfProb ν (fun z => P (f z.val)) = pmfProb μ (fun z => P z.val) := by
  classical
  rw [pmfProb_eq_costExp ν (fun x => P (f x)), pmfProb_eq_costExp μ P,
    h.law (fun x => if P x then 1 else 0)]

lemma value_map (h : QuerySimulation f ν μ) :
    ν.map (fun z => f z.val) = μ.map CostedOutcome.val := by
  classical
  refine PMF.ext fun x => ?_
  have hl := h.law (fun y => if x = y then 1 else 0)
  simpa only [PMF.map_apply, costExp, zero_mul, zero_add, mul_ite, mul_one, mul_zero] using hl

lemma queries_with (h : QuerySimulation f ν μ) (k : β → ℝ≥0∞) :
    costExp 1 0 ν (fun x => k (f x)) ≤ costExp 1 0 μ k := by
  rw [costExp_eq_weighted, costExp_eq_weighted 1 0 μ, h.law]
  simpa only [one_mul, zero_mul, add_zero] using add_le_add h.queries (le_refl (costExp 0 0 μ k))

lemma bind_support {K : α → CostedPMF γ} {L : β → CostedPMF δ}
    (h : QuerySimulation f ν μ) (hk : ∀ z ∈ ν.support, QuerySimulation g (K z.val) (L (f z.val))) :
    QuerySimulation g (costBind ν K) (costBind μ L) := by
  constructor
  · intro p
    rw [costExp_costBind, costExp_costBind, ← h.law]
    exact le_antisymm
      (costExp_support_mono _ _ _ fun z hz => ((hk _ hz).law p).le)
      (costExp_support_mono _ _ _ fun z hz => ((hk _ hz).law p).ge)
  · rw [costExp_costBind, costExp_costBind]
    exact (costExp_support_mono _ _ _ fun z hz => (hk _ hz).queries).trans
      (h.queries_with (fun y => costExp 1 0 (L y) (fun _ => 0)))

lemma bind {K : α → CostedPMF γ} {L : β → CostedPMF δ}
    (h : QuerySimulation f ν μ) (hk : ∀ x, QuerySimulation g (K x) (L (f x))) :
    QuerySimulation g (costBind ν K) (costBind μ L) :=
  h.bind_support fun _ _ => hk _

lemma charge (h : QuerySimulation f ν μ) (n m : ℕ) :
    QuerySimulation f (addCost 0 n ν) (addCost 0 m μ) := by
  constructor
  · intro k
    simp only [costExp_addCost, zero_mul, zero_add, h.law]
  · simpa only [costExp_addCost, Nat.cast_zero, mul_zero, zero_mul, zero_add] using h.queries

/-- Charge for a deterministic computation using the actual input before applying it. -/
lemma transform (h : QuerySimulation f ν μ) (t : α → ℕ) (m : ℕ)
    (u : α → γ) (v : β → δ) (e : ∀ x, g (u x) = v (f x)) :
    QuerySimulation g (costBind ν fun x => addCost 0 (t x) (costPure (u x))) (costMap m v μ) := by
  constructor
  · intro k
    simp only [costExp_costBind, costExp_costMap, costExp_addCost, costExp_costPure, e,
      zero_mul, zero_add]
    exact h.law (fun y => k (v y))
  · simpa only [costExp_costBind, costExp_costMap, costExp_addCost, costExp_costPure,
      Nat.cast_zero, mul_zero, zero_mul, zero_add] using h.queries

section Loop

variable {state : σ → τ} {step : σ → CostedPMF (α ⊕ σ)} {body : τ → CostedPMF (β ⊕ τ)}

private lemma fuel_law
    (h : ∀ s, QuerySimulation (Sum.map f state) (step s) (body (state s))) (n : ℕ)
    (s : σ) (k : Option β → ℝ≥0∞) :
    costExp 0 0 (loopFuel step n s) (fun x => k (x.map f)) =
      costExp 0 0 (loopFuel body n (state s)) k := by
  induction n generalizing s with
  | zero => rw [loopFuel, loopFuel, costExp_costPure, costExp_costPure]; rfl
  | succ n ih =>
    rw [costExp_loopFuel_succ, costExp_loopFuel_succ, ← (h s).law]
    refine costExp_congr _ _ _ fun x => ?_
    cases x with
    | inl => rfl
    | inr => exact ih _

lemma terminates
    (h : ∀ s, QuerySimulation (Sum.map f state) (step s) (body (state s)))
    (ht : ∀ u, LoopTerminates body u) (s : σ) : LoopTerminates step s := by
  have he (n : ℕ) : loopRunning step n s = loopRunning body n (state s) := by
    rw [loopRunning, loopRunning, ← fuel_law h]
    exact costExp_congr _ _ _ fun x => by cases x <;> rfl
  unfold LoopTerminates
  simp_rw [he]
  exact ht _

/-- Simulation of the unbounded loop. We compare the finite-fuel laws and use the
reference loop's expected queries as a potential for the implementation. -/
theorem loop (h : ∀ s, QuerySimulation (Sum.map f state) (step s) (body (state s)))
    (ht : ∀ u, LoopTerminates body u) (d : α) (d' : β) (s : σ) :
    QuerySimulation f (loopPMF d step s) (loopPMF d' body (state s)) := by
  have hs := terminates h ht
  constructor
  · intro k
    rw [loopOutput, loopOutput, (hs s).iInf_running, (ht (state s)).iInf_running,
      zero_mul, zero_mul, add_zero, add_zero]
    refine iSup_congr fun n => Eq.trans ?_ (fuel_law h n s (fun o => o.elim 0 k))
    exact costExp_congr _ _ _ fun x => by cases x <;> rfl
  · let G := fun u => costExp 1 0 (loopPMF d' body u) (fun _ => 0)
    refine costExp_loopPMF_le 1 0 d (G := fun s => G (state s)) (fun x => ?_) (hs s)
    refine le_trans ?_ (show costExp 1 0 (body (state x)) (Sum.elim (fun _ => 0) G) =
        G (state x) from ?_).le
    · refine le_trans ?_ ((h x).queries_with (Sum.elim (fun _ => 0) G))
      exact (costExp_congr _ _ _ fun y => by cases y <;> rfl).le
    · unfold G
      conv_rhs => rw [loopPMF_unfold d' ht, costExp_costBind]
      refine costExp_congr _ _ _ fun y => ?_
      cases y <;> simp only [Sum.elim_inl, Sum.elim_inr, costExp_costPure]

end Loop

end QuerySimulation

namespace Budgeted

/-- The program can be interrupted at every budget and pays at most `T` steps in
expectation before the cutoffs. Its result is interpreted by `f`. -/
@[expose] def Priced (M : Budgeted α) (f : α → β) (μ : CostedPMF β) (T : ℕ) : Prop :=
  ∃ ν, M.Implements ν ∧ QuerySimulation f ν μ ∧ work ν ≤ T

variable {M : Budgeted α} {f : α → β} {μ : CostedPMF β} {T S : ℕ}

lemma Priced.mono (h : M.Priced f μ T) (ht : T ≤ S) : M.Priced f μ S := by
  obtain ⟨ν, hv, hs, hw⟩ := h
  exact ⟨ν, hv, hs, hw.trans (Nat.cast_le.mpr ht)⟩

lemma priced_ret (f : α → β) (x : α) : (ret x).Priced f (costPure (f x)) 0 :=
  ⟨_, ret_implements x, .pure f x, by rw [work_pure, Nat.cast_zero]⟩

lemma Computes.then_priced {N : Budgeted γ} {r : γ × ℕ} {K : γ → Budgeted α}
    (h : N.Computes r) (hk : (K r.1).Priced f μ T) (m : ℕ) :
    (N.bind K).Priced f (addCost 0 m μ) (r.2 + T) := by
  obtain ⟨ν, hv, hs, hw⟩ := hk
  exact ⟨_, h.then_run hv, hs.charge r.2 m, by
    rw [work_addCost, Nat.cast_add]
    exact add_le_add le_rfl hw⟩

lemma Priced.map {g : γ → δ} (h : M.Priced f μ T) (n m : ℕ)
    (u : α → γ) (v : β → δ) (e : ∀ x, g (u x) = v (f x)) :
    (M.map n u).Priced g (costMap m v μ) (T + n) := by
  obtain ⟨ν, hv, hs, hw⟩ := h
  refine ⟨_, hv.bind (fun _ => compute_implements _ _ _),
    hs.transform (fun _ => n) m u v e, ?_⟩
  simp only [work_bind, work_addCost, work_pure, add_zero, costExp_zero_const, Nat.cast_add]
  exact add_le_add hw le_rfl

lemma Realizes.priced {N : Budgeted γ} {m : DrawMode} {ρ : CostedPMF γ}
    (h : N.Realizes m ρ) (hw : work ρ ≤ T) : N.Priced id ρ (m.factor * T) := by
  obtain ⟨ν, hv, hr, _⟩ := h
  refine ⟨_, hv, .of_timeRefinement hr, ?_⟩
  have ht := hr.work 0 1 (fun _ => 1)
  rw [weightedWork_one, weightedWork_one, one_mul, costExp_eq_weighted 0 (m.factor : ℝ≥0∞),
    zero_mul, zero_add, costExp_zero_const, add_zero] at ht
  rw [Nat.cast_mul]
  exact ht.trans (mul_le_mul_right hw _)

/-- The price of the continuation may depend on the selected tree. Its expectation uses
the exact reference law of the first result, even if that result determines the cost. -/
theorem Priced.branch [Nonempty γ] {N : Budgeted α} {ρ : CostedPMF α} {K : α → Budgeted γ}
    {L : α → CostedPMF δ} {g : γ → δ} {t : α → ℕ}
    (h : N.Priced id ρ T)
    (hk : ∀ z ∈ ρ.support, (K z.val).Priced g (L z.val) (t z.val))
    (ht : costExp 0 0 ρ (fun x => t x) ≤ S) :
    (N.bind K).Priced g (costBind ρ L) (T + S) := by
  classical
  obtain ⟨ν, hv, hs, hw⟩ := h
  have hall (x : α) : ∃ η, x ∈ (ν.map CostedOutcome.val).support →
      (K x).Implements η ∧ QuerySimulation g η (L x) ∧ work η ≤ t x := by
    by_cases hx : x ∈ (ν.map CostedOutcome.val).support
    · rw [show ν.map CostedOutcome.val = ρ.map CostedOutcome.val from hs.value_map] at hx
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      obtain ⟨η, hη⟩ := hk _ hz
      exact ⟨η, fun _ => hη⟩
    · exact ⟨costPure (Classical.arbitrary γ), fun hx' => (hx hx').elim⟩
  choose R hR using hall
  have hR' (z) (hz : z ∈ ν.support) := hR _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩)
  refine ⟨_, hv.bind_support (L := R) (fun z hz => (hR' z hz).1),
    hs.bind_support fun z hz => (hR' z hz).2.1, ?_⟩
  rw [work_bind, Nat.cast_add]
  refine add_le_add hw ?_
  rw [← hs.law] at ht
  exact (costExp_support_mono _ _ _ fun z hz => (hR' z hz).2.2).trans ht

end Budgeted

end Papers.arxiv_2608_08616
