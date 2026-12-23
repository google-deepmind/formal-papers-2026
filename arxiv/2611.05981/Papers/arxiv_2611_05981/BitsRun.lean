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

public import Papers.arxiv_2611_05981.BitsWidth
public import Papers.arxiv_2611_05981.BitsRepeat
public import Papers.arxiv_2611_05981.ConnectivityExecute

/-!
# A bounded fair-bit version of the connectivity algorithm
-/

namespace Papers.arxiv_2611_05981.FairBits

public section

section

open Finset

open Connectivity LocalRepair

variable {n k m t r : ℕ}
variable {b T limit : ℕ}

/-- Two independent random inputs. All entries are Booleans. -/
abbrev Input (n k m t : ℕ) :=
  Seed n k m t (width n k m t) × Seed n k m t (width n k m t)

/-- Deterministic execution on one ideal input. -/
@[expose] def trial (limit b : ℕ) (d : FormulaDraw n k m) (σ τ : Assignment n)
    (y : Tape n k m t) := execute limit b d y.1 σ τ y.2

/-- Try twice and keep the first verified success. No rejection loop is used. -/
@[expose] def run (hn : 0 < n) (hk : k ≤ n) (limit b : ℕ) (d : FormulaDraw n k m)
    (σ τ : Assignment n) (x : Input n k m t) : Option (List (Fin n)) :=
  match trial limit b d σ τ (decode hn hk x.1) with
  | some w => some w
  | none => trial limit b d σ τ (decode hn hk x.2)

theorem run_sound {hn : 0 < n} {hk : k ≤ n} {d : FormulaDraw n k m}
    {σ τ : Assignment n} {x : Input n k m (T * n)} {w : List (Fin n)}
    (h : run hn hk limit b d σ τ x = some w) :
    SatisfyingPath (drawFormula d) univ σ τ w ∧ w.length ≤ budget n m T b := by
  unfold run at h
  split at h
  next w' he =>
    obtain rfl := Option.some.inj h
    exact execute_correct he
  next => exact execute_correct h

/-- Ideal input tapes on which one call succeeds. -/
@[expose] noncomputable def event (limit b : ℕ) (d : FormulaDraw n k m) (σ τ : Assignment n)
    (t : ℕ) : Finset (Tape n k m t) := univ.filter fun y ↦ (trial limit b d σ τ y).isSome

/-- Finite product of all independent rows and sign choices. -/
local instance (n k m t r : ℕ) : Fintype (Seed n k m t r) := by
  unfold Seed
  infer_instance

open scoped Classical in
/-- Success probability with the fixed number of fair bits. -/
@[expose] noncomputable def probability (hn : 0 < n) (hk : k ≤ n) (limit b t : ℕ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) :=
  freq (univ.filter fun x : Input n k m t ↦ (run hn hk limit b d σ τ x).isSome)

open scoped Classical in
theorem probability_eq (hn : 0 < n) (hk : k ≤ n) (limit b t : ℕ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) :
    probability hn hk limit b t d σ τ =
      freq (either (accepts (decode (r := width n k m t) hn hk) (event limit b d σ τ t))) := by
  unfold probability
  apply congrArg freq
  ext x
  simp only [either, accepts, event, mem_filter, mem_univ, true_and, mem_compl, mem_product]
  unfold run
  split
  next w h => simp [h]
  next h => cases hx : trial limit b d σ τ (decode hn hk x.2) <;> simp [h]

theorem event_probability (hk : k ≤ n) (b t : ℕ) (d : FormulaDraw n k m) (σ τ : Assignment n) :
    freq (event (cutoff k) b d σ τ t) = runProbability hk (rule k) b t d σ τ := by
  classical
  rw [runProbability_execute, freq, event, ← sum_boole, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, Finset.sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [drawMass, ConnectEvents.scheduleRate, div_mul_eq_div_div_swap, inv_mul_eq_div]
  congr 2
  refine sum_congr rfl fun us _ ↦ ?_
  unfold trial
  split <;> simp_all

/-- Domination holds separately on every formula and pair of endpoints. -/
theorem probability_ge (hn : 0 < n) (hk : k ≤ n) (b t : ℕ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) :
    runProbability hk (rule k) b t d σ τ ≤ probability hn hk (cutoff k) b t d σ τ := by
  classical
  rw [← event_probability hk, probability_eq]
  exact (decode_balanced hn hk m t _).repeat (good_loss hn hk m t) _

end

end

end Papers.arxiv_2611_05981.FairBits
