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

public import Papers.arxiv_2608_08616.Budget
public import Papers.arxiv_2608_08616.ConstraintOps
public import Papers.arxiv_2608_08616.RecipLoop

/-!
# Budgeted loops and products for the randomized estimator

Each successful iteration of Algorithm 3 pays at least one step. A budget of t steps
therefore needs at most t completed iterations and one more attempt. This gives a finite
program with no inspection of the stopping probability. The comparison theorem uses
almost-sure termination only on the unrestricted side.
-/

public section

namespace Papers.arxiv_2608_08616.Budgeted

variable {α σ : Type*}

/-- Interrupt the run immediately. -/
@[expose] noncomputable def stop (α : Type*) : Budgeted α where
  run _ _ := costPure none
  bounded _ _ _ hz := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Execute at most the specified number of iterations, with an earlier stop if interrupted. -/
@[expose] noncomputable def repeatFuel (step : σ → Budgeted (α ⊕ σ)) : ℕ → σ → Budgeted α
  | 0, _ => stop α
  | n + 1, s => (step s).bind (Sum.elim ret (repeatFuel step n))

/-- Loop with one attempt allowed beyond the longest possible completed trajectory. -/
@[expose] noncomputable def loop (step : σ → Budgeted (α ⊕ σ)) (s : σ) : Budgeted α where
  run q t := (repeatFuel step (t + 1) s).run q t
  bounded q t := (repeatFuel step (t + 1) s).bounded q t

private theorem repeatFuel_agrees {step : σ → Budgeted (α ⊕ σ)}
    {body : σ → CostedPMF (α ⊕ σ)} (dflt : α)
    (h : ∀ s, (step s).Implements (body s))
    (hpos : ∀ s, ∀ z ∈ (body s).support, 0 < z.steps)
    (ht : ∀ s, LoopTerminates body s) (n : ℕ) (s : σ) (q t : ℕ) (hlt : t < n) :
    (repeatFuel step n s).Agrees (loopPMF dflt body s) q t := by
  induction n generalizing s q t with
  | zero => omega
  | succ n ih =>
    rw [repeatFuel, loopPMF_unfold dflt ht s]
    refine (h s q t).bind fun z hz _ hzt => ?_
    cases he : z.val with
    | inl x => exact ret_implements x _ _
    | inr s' =>
      have := hpos s z hz
      exact ih s' _ _ (by omega)

theorem loop_implements {step : σ → Budgeted (α ⊕ σ)} {body : σ → CostedPMF (α ⊕ σ)}
    (dflt : α) (h : ∀ s, (step s).Implements (body s))
    (hpos : ∀ s, ∀ z ∈ (body s).support, 0 < z.steps)
    (ht : ∀ s, LoopTerminates body s) (s : σ) :
    (loop step s).Implements (loopPMF dflt body s) :=
  fun q t => repeatFuel_agrees dflt h hpos ht (t + 1) s q t (Nat.lt_succ_self t)

/-- The reciprocal estimator with a fresh call to M before each zero test. -/
@[expose] noncomputable def reciprocal (M : Budgeted ℝ) : Budgeted ℝ :=
  loop (fun s : RecipPair => M.map 1 fun y =>
    if y = 0 then Sum.inl s.partialSum else Sum.inr ⟨s.partialSum + s.prod * y, s.prod * y⟩)
    ⟨1, 1⟩

theorem Implements.reciprocal {M : Budgeted ℝ} {μ : CostedPMF ℝ}
    (h : M.Implements μ) (hτ : pmfNonzeroProb μ < 1) :
    M.reciprocal.Implements (recipSeriesPMF μ) := by
  unfold Budgeted.reciprocal recipSeriesPMF
  refine loop_implements 1 (fun _ => h.map _ _) ?_ (recipStep_terminates hτ) _
  intro s z hz
  obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact Nat.succ_pos _

/-- Thread state and the unused budget through a list. -/
@[expose] noncomputable def fold (f : α → σ → Budgeted σ) : List α → σ → Budgeted σ
  | [], s => ret s
  | x :: L, s => (f x s).bind (fold f L)

lemma fold_implements {f : α → σ → Budgeted σ} {g : α → σ → CostedPMF σ}
    (h : ∀ x s, (f x s).Implements (g x s)) (L : List α) (s : σ) :
    (fold f L s).Implements (costFold g L s) := by
  induction L generalizing s with
  | nil => exact ret_implements s
  | cons x L ih => exact (h x s).bind ih

/-- Execute two factors in order and multiply their values. -/
@[expose] noncomputable def mul (dt : ℕ) (M N : Budgeted ℝ) : Budgeted ℝ :=
  M.bind fun x => N.map dt (fun y => x * y)

lemma Implements.mul {M N : Budgeted ℝ} {μ ν : CostedPMF ℝ}
    (h : M.Implements μ) (h' : N.Implements ν) (dt : ℕ) :
    (Budgeted.mul dt M N).Implements (costMul dt μ ν) :=
  h.bind fun _ => h'.map _ _

/-- Evaluate a list of factors, stopping before the next one on budget exhaustion. -/
@[expose] noncomputable def product (dt : ℕ) : List (Budgeted ℝ) → Budgeted ℝ
  | [] => ret 1
  | M :: L => mul dt M (product dt L)

lemma product_implements (dt : ℕ) (L : List α) {f : α → Budgeted ℝ} {g : α → CostedPMF ℝ}
    (h : ∀ x ∈ L, (f x).Implements (g x)) :
    (product dt (L.map f)).Implements (costProdList dt (L.map g)) := by
  induction L with
  | nil => exact ret_implements 1
  | cons x L ih =>
    exact (h x List.mem_cons_self).mul (ih fun y hy => h y (List.mem_cons_of_mem x hy)) dt

/-- Add independent draws using the remaining budget after each summand. -/
@[expose] noncomputable def iidSum (M : Budgeted ℝ) : ℕ → Budgeted ℝ
  | 0 => ret 0
  | n + 1 => (iidSum M n).bind fun x => M.map 1 (fun y => x + y)

/-- The sample average in Section 5.3. -/
@[expose] noncomputable def average (M : Budgeted ℝ) (n : ℕ) : Budgeted ℝ :=
  (M.iidSum n).map 1 (fun s => s / (n : ℝ))

lemma Implements.average {M : Budgeted ℝ} {μ : CostedPMF ℝ} (h : M.Implements μ) (n : ℕ) :
    (M.average n).Implements (costIidAvg μ n) := by
  have hs (m : ℕ) : (M.iidSum m).Implements (costIidSum μ m) := by
    induction m with
    | zero => exact ret_implements 0
    | succ m ih => exact ih.bind fun _ => h.map _ _
  exact (hs n).map _ _

end Papers.arxiv_2608_08616.Budgeted
