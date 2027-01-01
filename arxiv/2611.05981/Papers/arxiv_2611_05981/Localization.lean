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

public import Papers.arxiv_2611_05981.AuxiliaryCore
import Papers.arxiv_2611_05981.DAGTrimming
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Component localization by trimming

A clause meeting a set of variables can introduce at most `k - 1` other
variables. We use this count for both the new sources and the outdegrees
of the jump graph in the proof of Lemma 8.4.
-/

namespace Papers.arxiv_2611_05981

public section

namespace AuxiliaryCore

open Finset Relation

variable {n m k D h : ℕ} {F : Formula n m} {x y z : Assignment n}
  {A W Q S : Finset (Fin n)} {ε κ N : ℝ}

/-- Forced disagreements, denoted by `W_y` in §8. -/
@[expose] def changes (F : Formula n m) (x y : Assignment n) : Finset (Fin n) :=
  delta x y \ unforced F x

/-- The forbidden witness in the statement of Lemma 8.4. -/
@[expose] def Witness (F : Formula n m) (x : Assignment n) (ε κ N : ℝ)
    (S : Finset (Fin n)) : Prop :=
  (∀ v ∈ S, v ∉ unforced F x) ∧ (6 / 7 - ε) * N ≤ S.card ∧
  (S.card : ℝ) ≤ (6 / 7 + ε) * N ∧
  ((sources F x S \ exceptionalSet F x S).card : ℝ) ≤ κ * N

/-- Incident clauses counted with multiplicity. -/
@[expose] def incident (F : Formula n m) (Q : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun j => ∃ u ∈ Q, u ∈ (F j).vars

/-- Incidence hypothesis, with the positive factor `4(k-1)` cleared. -/
@[expose] def SparseIncidence (F : Formula n m) (k D : ℕ) (ε κ N : ℝ) : Prop :=
  ∀ Q : Finset (Fin n), Q.card ≤ D →
    ((incident F Q).card : ℝ) * (k - 1 : ℕ) ≤ ε * κ * N / 4

theorem incident_bound (hw : ∀ j, (F j).vars.card = k)
    (hi : SparseIncidence F k D ε κ N) (hq : Q.card ≤ D)
    (hs : ∀ v ∈ S, v ∉ Q ∧ ∃ j, v ∈ (F j).vars ∧ ∃ u ∈ Q, u ∈ (F j).vars) :
    S.card ≤ ⌊ε * κ * N / 4⌋₊ := by
  have hsub : S ⊆ (incident F Q).biUnion fun j => (F j).vars \ Q := by
    intro v hv
    obtain ⟨hne, j, hj, hu⟩ := hs v hv
    exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hu⟩, mem_sdiff.mpr ⟨hj, hne⟩⟩
  have hle : ∀ j ∈ incident F Q, ((F j).vars \ Q).card ≤ k - 1 := by
    intro j hj
    obtain ⟨u, hq', hu⟩ := (mem_filter.mp hj).2
    have hpos := card_pos.mpr (show ((F j).vars ∩ Q).Nonempty from
      ⟨u, mem_inter.mpr ⟨hu, hq'⟩⟩)
    have heq := card_sdiff_add_card_inter (F j).vars Q
    rw [hw j] at heq
    omega
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ hle).trans ?_)
  apply Nat.le_floor
  rw [Nat.cast_mul]
  exact hi Q hq

theorem changes_step : (changes F x z \ changes F x y).card ≤ hammingDist y z := by
  rw [← card_delta]
  apply card_le_card
  intro v hv
  obtain ⟨hz, hy⟩ := mem_sdiff.mp hv
  obtain ⟨hxz, hforced⟩ := mem_sdiff.mp hz
  exact mem_delta.mpr fun he => hy (mem_sdiff.mpr
    ⟨mem_delta.mpr (fun hxy => mem_delta.mp hxz (hxy.trans he)), hforced⟩)

theorem trim_changes (hx : Satisfies F univ x) (hy : energy F y ≤ h)
    (hc : Closed F x (changes F x y \ core F x (changes F x y)) A)
    (hs : S = core F x (changes F x y) ∪ A) :
    ∃ z, energy F z ≤ h ∧ changes F x z = S ∧
      (sources F x S \ exceptionalSet F x S).card ≤ (sources F x A).card := by
  let W := changes F x y
  let B := delta x y ∩ unforced F x
  have hW : ∀ v ∈ W, v ∉ unforced F x := fun _ hv => (mem_sdiff.mp hv).2
  have hB : B ⊆ unforced F x := inter_subset_right
  have hy' : flipSet x (W ∪ B) = y := by
    have hu : W ∪ B = delta x y := sdiff_union_inter _ _
    rw [hu]
    funext v
    simp only [flipSet, mem_delta]
    cases x v <;> cases y v <;> decide
  subst S
  obtain ⟨he, hsrc⟩ := closed_trimming hx hW hB hc
  rw [hy'] at he
  refine ⟨_, he.trans hy, ?_, card_le_card hsrc⟩
  ext v
  have hd : v ∈ core F x W ∪ A → v ∉ unforced F x :=
    fun hv => hW v ((closed_union hc).1 hv)
  by_cases hv : v ∈ unforced F x
  · have hn : v ∉ core F x W ∪ A := fun h' => hd h' hv
    simp only [changes, mem_sdiff, hv, not_true_eq_false, and_false, false_iff]
    exact hn
  · have hn : v ∉ B := fun h' => hv (hB h')
    by_cases hu : v ∈ core F x W <;> simp [changes, flipSet, hv, hn, W] at hu ⊢ <;> simp [hu]

/-- The no-witness condition applies also to the solution obtained by trimming. -/
@[expose] def NoWitness (F : Formula n m) (x : Assignment n) (h : ℕ) (ε κ N : ℝ) : Prop :=
  ∀ y, energy F y ≤ h → ¬ Witness F x ε κ N (changes F x y)

theorem exclude_trim (hx : Satisfies F univ x) (hnw : NoWitness F x h ε κ N)
    (hy : energy F y ≤ h) (hc : Closed F x (changes F x y \ core F x (changes F x y)) A)
    (hs : S = core F x (changes F x y) ∪ A)
    (hlo : (6 / 7 - ε) * N ≤ S.card) (hhi : (S.card : ℝ) ≤ (6 / 7 + ε) * N)
    (hb : ((sources F x A).card : ℝ) ≤ κ * N) : False := by
  obtain ⟨z, hz, he, hs'⟩ := trim_changes hx hy hc hs
  apply hnw z hz
  rw [he]
  refine ⟨?_, hlo, hhi, (Nat.cast_le.mpr hs').trans hb⟩
  rw [← he]
  exact fun _ hv => (mem_sdiff.mp hv).2

theorem jump_large (hx : Satisfies F univ x) (hnw : NoWitness F x h ε κ N)
    (hy : energy F y ≤ h) (hb : 0 ≤ κ * N)
    (hlo : (6 / 7 - ε) * N ≤ (core F x (changes F x y)).card) :
    (6 / 7 + ε) * N < (core F x (changes F x y)).card := by
  by_contra! hhi
  have hsrc : sources F x ∅ = ∅ := by ext; simp [mem_sources]
  exact exclude_trim hx hnw hy (A := ∅) ⟨empty_subset _, by simp⟩
    (union_empty _).symm hlo hhi (by simpa [hsrc] using hb)

/-- Taking `L = ⌊4/ε⌋` gives the same two inequalities needed of the trimming
depth as the logarithmic choice in the paper. -/
private theorem depth_bounds (he : 0 < ε) (hk : 0 < κ) (hn : 0 < N)
    {a M s : ℕ} (hm : (M : ℝ) ≤ N)
    (hsize : M ≤ a + M / 2 ^ ⌊4 / ε⌋₊)
    (hs : s ≤ ⌊4 / ε⌋₊ * ⌊ε * κ * N / 4⌋₊) :
    (M : ℝ) ≤ a + ε * N / 4 ∧ (s : ℝ) ≤ κ * N := by
  let L := ⌊4 / ε⌋₊
  have hL : (L : ℝ) ≤ 4 / ε := Nat.floor_le (by positivity)
  have heL := (le_div_iff₀ he).mp hL
  have hpow : (4 : ℝ) / ε ≤ 2 ^ L := by
    have hle : (L : ℝ) + 1 ≤ 2 ^ L := by
      exact_mod_cast (show L + 1 ≤ 2 ^ L from Nat.lt_two_pow_self)
    exact (Nat.lt_floor_add_one _).le.trans hle
  constructor
  · let q := M / 2 ^ L
    have hq : (q : ℝ) * 2 ^ L ≤ M := by exact_mod_cast Nat.div_mul_le_self M (2 ^ L)
    have h1 : (q : ℝ) * (4 / ε) ≤ N :=
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg q)).trans (hq.trans hm)
    rw [← mul_div_assoc, div_le_iff₀ he] at h1
    have h2 : (M : ℝ) ≤ a + (q : ℝ) := by exact_mod_cast hsize
    linarith
  · have hc : (s : ℝ) ≤ (L : ℝ) * (⌊ε * κ * N / 4⌋₊ : ℝ) := by exact_mod_cast hs
    refine hc.trans ((mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
      (Nat.cast_nonneg L)).trans ?_)
    have hp := mul_le_mul_of_nonneg_right heL (mul_pos hk hn).le
    linarith

/-- Choose the target number of additional vertices. The floor costs at most
one unit, which the lower bound on `N` absorbs. -/
private theorem trimming_target {c c' q v : ℕ} (he : 0 < ε) (hn : 2 / ε ≤ N)
    (hsmall : (c : ℝ) < (6 / 7 - ε) * N) (hlarge : (6 / 7 + ε) * N < c')
    (hq : (q : ℝ) ≤ ε * N / 2) (hj : c' ≤ c + v + q) :
    ∃ M : ℕ, M ≤ v ∧ (M : ℝ) ≤ N ∧
      ∀ a : ℕ, a ≤ M → (M : ℝ) ≤ a + ε * N / 4 →
        (6 / 7 - ε) * N ≤ ((c + a : ℕ) : ℝ) ∧
          ((c + a : ℕ) : ℝ) ≤ (6 / 7 + ε) * N := by
  let t := ⌊6 / 7 * N⌋₊
  have hn' : 0 < N := (by positivity : 0 < 2 / ε).trans_le hn
  have ht : (t : ℝ) ≤ 6 / 7 * N := Nat.floor_le (by positivity)
  have ht' : 6 / 7 * N < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 := (div_le_iff₀ he).mp hn
  have hc : c ≤ t := Nat.le_floor (by linarith)
  have hv : t ≤ c + v := by
    have h1 : (c' : ℝ) ≤ (c : ℝ) + v + q := by exact_mod_cast hj
    exact_mod_cast (show (t : ℝ) ≤ (c : ℝ) + v by linarith)
  refine ⟨t - c, by omega, ?_, ?_⟩
  · rw [Nat.cast_sub hc]
    linarith [Nat.cast_nonneg (α := ℝ) c]
  · intro a ha hab
    rw [Nat.cast_sub hc] at hab
    have h1 : (c : ℝ) + a ≤ t := by exact_mod_cast (show c + a ≤ t by omega)
    rw [Nat.cast_add]
    constructor <;> linarith

/-- The new forced disagreements have to lie among the coordinates that changed. -/
private theorem jump_target (hx : Satisfies F univ x) (hnw : NoWitness F x h ε κ N)
    (he : 0 < ε) (hk : 0 < κ) (hn : 2 / ε ≤ N) (hd : (D : ℝ) ≤ ε * N / 2)
    (e : SublevelEdge F D h y z)
    (hsmall : ((core F x (changes F x y)).card : ℝ) < (6 / 7 - ε) * N)
    (hlo : (6 / 7 - ε) * N ≤ (core F x (changes F x z)).card) :
    ∃ M : ℕ, M ≤ (jumpSet F x (changes F x y) (changes F x z)).card ∧ (M : ℝ) ≤ N ∧
      ∀ a : ℕ, a ≤ M → (M : ℝ) ≤ a + ε * N / 4 →
        (6 / 7 - ε) * N ≤ (((core F x (changes F x y)).card + a : ℕ) : ℝ) ∧
          (((core F x (changes F x y)).card + a : ℕ) : ℝ) ≤ (6 / 7 + ε) * N := by
  have hp : 0 < N := (by positivity : 0 < 2 / ε).trans_le hn
  have hj := (core_jump F x (changes F x y) (changes F x z)).1
  have hlarge := jump_large hx hnw e.2.1 (mul_pos hk hp).le hlo
  have hq := (changes_step (F := F) (x := x)).trans e.2.2.2
  exact trimming_target he hn hsmall hlarge ((Nat.cast_le.mpr hq).trans hd)
    (hj.trans (Nat.add_le_add_right (card_union_le _ _) _))

private theorem jump_degree_bound (hw : ∀ j, (F j).vars.card = k)
    (hi : SparseIncidence F k D ε κ N) (hd : 1 ≤ D) {v : Fin n}
    (hs : ∀ w ∈ S, Arc F x v w) : S.card ≤ ⌊ε * κ * N / 4⌋₊ := by
  apply incident_bound hw hi (Q := {v}) (by simpa using hd)
  intro w hw'
  obtain ⟨hne, _, j, hf, hj⟩ := hs w hw'
  have hv : v ∈ sat (F j) x := hf.symm ▸ mem_singleton_self v
  exact ⟨fun he => hne (mem_singleton.mp he).symm, j, hj, v, mem_singleton_self _,
    (mem_sat.mp hv).1⟩

private theorem small_after_step (hx : Satisfies F univ x) (hnw : NoWitness F x h ε κ N)
    (hw : ∀ j, (F j).vars.card = k) (hi : SparseIncidence F k D ε κ N)
    (he : 0 < ε) (hk : 0 < κ) (hn : 2 / ε ≤ N) (hd : (D : ℝ) ≤ ε * N / 2)
    (e : SublevelEdge F D h y z)
    (hsmall : ((core F x (changes F x y)).card : ℝ) < (6 / 7 - ε) * N) :
    ((core F x (changes F x z)).card : ℝ) < (6 / 7 - ε) * N := by
  by_contra! hlo
  let W := changes F x y
  let W' := changes F x z
  let V := jumpSet F x W W'
  let d := ⌊ε * κ * N / 4⌋₊
  have hpos : 1 ≤ D := by
    have hp : 0 < hammingDist y z := Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp e.2.2.1)
    exact hp.trans_le e.2.2.2
  have hv : Closed F x (W \ core F x W) V := jumpSet_closed
  have hs : (sources F x V).card ≤ d :=
    incident_bound hw hi (changes_step.trans e.2.2.2) (core_jump F x W W').2
  have hdeg : ∀ v ∈ V, (outNeighbors F x V v).card ≤ d :=
    fun _ _ => jump_degree_bound hw hi hpos (fun _ h => (mem_outNeighbors.mp h).2)
  obtain ⟨M, hM, hMN, hrange⟩ := jump_target hx hnw he hk hn hd e hsmall hlo
  obtain ⟨A, ha, hhi, hsize, hsrc⟩ := dag_trimming
    (fun _ h => residual_has_source (h.trans hv.1)) hdeg hM ⌊4 / ε⌋₊
  have hp : 0 < N := (by positivity : 0 < 2 / ε).trans_le hn
  obtain ⟨hb, hb'⟩ := depth_bounds he hk hp hMN hsize
    (hsrc.trans (Nat.mul_le_mul_left _ (max_le hs le_rfl)))
  have hc : Closed F x (W \ core F x W) A :=
    ⟨ha.1.trans hv.1, fun u hu v hv' huv => ha.2 u hu v (hv.2 u (ha.1 hu) v hv' huv) huv⟩
  have hdis : Disjoint (core F x W) A :=
    disjoint_left.mpr fun _ hv' ha' => (mem_sdiff.mp (hc.1 ha')).2 hv'
  have hr := hrange A.card hhi hb
  rw [← card_union_of_disjoint hdis] at hr
  exact exclude_trim hx hnw e.1 hc rfl hr.1 hr.2 hb'

/-- Lemma 8.4. Under the stated incidence, step and no-witness hypotheses,
the entire low-energy component of `x` has small auxiliary cores. -/
theorem component_localization (hx : Satisfies F univ x) (hw : ∀ j, (F j).vars.card = k)
    (he : 0 < ε) (he' : ε < 6 / 7) (hk : 0 < κ) (hn : 2 / ε ≤ N)
    (hd : (D : ℝ) ≤ ε * N / 2) (hi : SparseIncidence F k D ε κ N)
    (hnw : NoWitness F x h ε κ N) (p : ReflTransGen (SublevelEdge F D h) x y) :
    ((core F x (changes F x y)).card : ℝ) < (6 / 7 - ε) * N := by
  induction p with
  | refl =>
    have hp : 0 < N := (by positivity : 0 < 2 / ε).trans_le hn
    have hc : core F x (changes F x x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi'
      have h := (mem_sdiff.mp (core_subset hi')).1
      exact mem_delta.mp h rfl
    simpa [hc] using mul_pos (sub_pos.mpr he') hp
  | tail _ e ih => exact small_after_step hx hnw hw hi he hk hn hd e ih

end AuxiliaryCore

end

end Papers.arxiv_2611_05981
