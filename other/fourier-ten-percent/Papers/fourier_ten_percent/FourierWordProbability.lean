/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierObservedWords
public import Papers.fourier_ten_percent.FourierCenteredWords
public import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Bound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The open-path bound for an actual list of observed color letters. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierWordProbability

open Matrix Finset RandomColorOpenPath
open scoped Matrix

variable {I B J Ω : Type*} [Fintype I]
/-- A choice of basis paired with a letter from that basis. -/
abbrev Label (B J : Type*) := B × J

open Classical in
/-- The sampled diagonal observable conjugated into the physical basis. -/
@[expose] def letter (U : B → Matrix I I ℂ) (f : Label B J → I → Ω → ℝ)
    (σ : I → Ω) (a : Label B J) : Matrix I I ℂ :=
  U a.1 * diagonal (fun i => (f a i (σ i) : ℂ)) * (U a.1)ᴴ

open Classical in
/-- The ordered matrix product of the sampled letters of a list. -/
@[expose] def word (U : B → Matrix I I ℂ) (f : Label B J → I → Ω → ℝ)
    (σ : I → Ω) (w : List (Label B J)) : Matrix I I ℂ :=
  (w.map (letter U f σ)).prod

/-- Express a matrix between the left and right observation bases. -/
@[expose] def observe (U : B → Matrix I I ℂ) (s t : B) (W : Matrix I I ℂ) :=
  (U s)ᴴ * W * U t

/-- Basis sequence of a word with the two observation bases appended at its ends. -/
def bases (s t : B) (w : List (Label B J)) : ℕ → B :=
  fun i => (s :: w.map Prod.fst ++ [t]).getD i t

/-- The response at each position of the word, extended by zero beyond its end. -/
def values (f : Label B J → I → Ω → ℝ) (w : List (Label B J)) :
    ℕ → I → Ω → ℝ :=
  fun q i a => ((w[q]?).map fun l => f l i a).getD 0

private theorem bases_start (s t : B) (w : List (Label B J)) :
    bases s t w 0=s := rfl

private theorem bases_interior (s t : B) {w : List (Label B J)} {i : ℕ} (h : i < w.length) :
    bases s t w (i+1)=w[i].1 := by
  simp [bases, List.getD, List.getElem?_append_left, h]

private theorem bases_last (s t : B) (w : List (Label B J)) :
    bases s t w (w.length+1)=t := by
  simp [bases, List.getD]

omit [Fintype I] in
private theorem values_interior (f : Label B J → I → Ω → ℝ) {w : List (Label B J)}
    {i : ℕ} (h : i < w.length) :
    values f w i=f w[i] := by
  funext j a
  simp [values,List.getElem?_eq_getElem h]

private theorem sampled_take (U : B → Matrix I I ℂ) (s t : B)
    (f : Label B J → I → Ω → ℝ) (w : List (Label B J)) (σ : I → Ω)
    (offset k : ℕ) (h : offset + k ≤ w.length) :
    FourierObservedWords.sampledProduct U (bases s t w) (values f w) σ offset k =
      word U f σ ((w.drop offset).take k) := by
  induction k generalizing offset with
  | zero => simp [word, FourierObservedWords.sampledProduct]
  | succ k ih =>
    have hq : offset<w.length := by omega
    rw [FourierObservedWords.sampledProduct, bases_interior s t hq, values_interior f hq,
      ih (offset+1) (by omega)]
    have drop : w.drop offset = w[offset] :: w.drop (offset+1) :=
      List.cons_getElem_drop_succ.symm
    rw [show (w.drop offset).take (k+1) = w[offset] :: (w.drop (offset+1)).take k by
      conv_lhs => rw [drop]
      rfl]
    rfl

/-- Observation of a finite list and the checked indexed-word model coincide. -/
theorem observed_list_eq (U : B → Matrix I I ℂ) (s t : B)
    (f : Label B J → I → Ω → ℝ) (w : List (Label B J)) (σ : I → Ω) :
    observe U s t (word U f σ w) =
      (U (bases s t w 0))ᴴ *
        FourierObservedWords.sampledProduct U (bases s t w) (values f w) σ 0 w.length *
        U (bases s t w (w.length+1)) := by
  rw [bases_start,bases_last,sampled_take _ _ _ _ _ _ _ _ (by simp)]
  simp [observe]

open Classical in
/-- The open path can be tested against the real matrices of an arbitrary finite
list, with a flat transition only where successive bases in that list differ. -/
theorem flat_list_tail [Nonempty I] [Fintype Ω] (P : Law I Ω)
    (U : B → Matrix I I ℂ) (s t : B)
    (f : Label B J → I → Ω → ℝ) (w : List (Label B J))
    (center : ∀ a i, ∑ ω, P.p i ω * f a i ω = 0)
    (bounded : ∀ a i ω, |f a i ω| ≤ 1)
    {C : ℝ} (hC : 0 ≤ C)
    (flat : ∀ u v, u ≠ v → ∀ i j, ‖((U u)ᴴ * U v) i j‖ ≤ C / Real.sqrt (Fintype.card I))
    (chain : (s :: w.map Prod.fst ++ [t]).IsChain (· ≠ ·))
    (r : ℕ) {η : ℝ} (hη : 0 < η) :
    (∑ σ ∈ univ.filter (fun v : I → Ω => ∃ i j, η≤‖observe U s t (word U f v w) i j‖), mass P σ) ≤
      (Fintype.card I:ℝ)^2 * (((r*w.length:ℕ):ℝ)^(2*r*w.length) *
        C^(2*r*(w.length+1))/(Fintype.card I:ℝ)^r)/η^(2*r) := by
  classical
  have center' (q : ℕ) (i : I) : ∑ ω, P.p i ω * values f w q i ω = 0 := by
    cases h : w[q]? with
    | none => simp [values,h]
    | some a => simpa [values,h] using center a i
  have bound' (q : ℕ) (i : I) (ω : Ω) : |values f w q i ω|≤1 := by
    cases h : w[q]? with
    | none => simp [values,h]
    | some a => simpa [values,h] using bounded a i ω
  have adj (q : ℕ) (hq : q≤w.length) : bases s t w q ≠ bases s t w (q+1) := by
    have hq' : q+1 < (s :: w.map Prod.fst ++ [t]).length := by
      simpa using Nat.succ_lt_succ (Nat.lt_succ_of_le hq)
    have hq0 : q < (s :: w.map Prod.fst ++ [t]).length := Nat.lt_of_succ_lt hq'
    have b0 : bases s t w q = (s :: w.map Prod.fst ++ [t])[q] := by
      unfold bases List.getD
      rw [List.getElem?_eq_getElem hq0]
      rfl
    have b1 : bases s t w (q+1) = (s :: w.map Prod.fst ++ [t])[q+1] := by
      unfold bases List.getD
      rw [List.getElem?_eq_getElem hq']
      rfl
    rw [b0,b1]
    exact List.isChain_iff_getElem.mp chain q (by omega)
  have ht := FourierObservedWords.observed_tail P U (bases s t w) (values f w)
    center' bound' hC 0 w.length r
    (fun q i j _ hq => flat _ _ (adj q (by simpa using hq)) i j) hη
  simp only [← observed_list_eq,zero_add] at ht
  exact ht


section EndpointTrim

/-- An exterior word in the same basis contributes a single diagonal factor. -/
def endpointWeight (f : Label B J → I → Ω → ℝ) (σ : I → Ω)
    (p : Option (Label B J)) (i : I) : ℂ :=
  match p with
  | none => 1
  | some a => f a i (σ i)

/-- Every label at this optional endpoint uses the specified observation basis. -/
def endpointMatches (s : B) (p : Option (Label B J)) : Prop :=
  ∀ a ∈ p.toList, a.1=s

open Classical in
private theorem observe_strip_left (U : B → Matrix I I ℂ) (s t : B)
    (unitary : ∀ a, (U a)ᴴ * U a = 1) (f : Label B J → I → Ω → ℝ)
    (σ : I → Ω) (p : Option (Label B J)) (hp : endpointMatches s p)
    (w : List (Label B J)) :
    observe U s t (word U f σ (p.toList++w)) =
      diagonal (endpointWeight f σ p) * observe U s t (word U f σ w) := by
  cases p with
  | none =>
    simp only [Option.toList, List.nil_append]
    change _ = diagonal (fun _ : I => (1:ℂ)) * _
    rw [diagonal_one, Matrix.one_mul]
  | some a =>
    have ea := hp a (by simp)
    have hword : word U f σ (a::w)=letter U f σ a * word U f σ w := rfl
    rw [show (some a).toList++w=a::w from rfl,hword]
    unfold observe letter
    rw [ea, FourierObservedWords.remove_left_endpoint _ _ _ _ (unitary s)]
    rfl

open Classical in
private theorem observe_strip_right (U : B → Matrix I I ℂ) (s t : B)
    (unitary : ∀ a, (U a)ᴴ * U a = 1) (f : Label B J → I → Ω → ℝ)
    (σ : I → Ω) (p : Option (Label B J)) (hp : endpointMatches t p)
    (w : List (Label B J)) :
    observe U s t (word U f σ (w++p.toList)) =
      observe U s t (word U f σ w) * diagonal (endpointWeight f σ p) := by
  cases p with
  | none =>
    simp only [Option.toList, List.append_nil]
    change _ = _ * diagonal (fun _ : I => (1:ℂ))
    rw [diagonal_one, Matrix.mul_one]
  | some a =>
    have ea := hp a (by simp)
    have hword : word U f σ (w++[a])=word U f σ w * letter U f σ a := by
      simp [word,List.map_append,List.prod_append]
    rw [show (some a).toList=[a] from rfl,hword]
    unfold observe letter
    rw [ea, FourierObservedWords.remove_right_endpoint _ _ _ _ (unitary t)]
    rfl

omit [Fintype I] in
private theorem norm_endpoint (f : Label B J → I → Ω → ℝ)
    (bounded : ∀ a i ω, |f a i ω| ≤ 1) (σ : I → Ω)
    (p : Option (Label B J)) (i : I) : ‖endpointWeight f σ p i‖≤1 := by
  cases p with
  | none => simp [endpointWeight]
  | some a => simpa [endpointWeight,Complex.norm_real,Real.norm_eq_abs] using bounded a i (σ i)

open Classical in
/-- Matched exterior letters multiply by scalars of magnitude at most one at
both observed endpoints. -/
theorem endpoint_comparison (U : B → Matrix I I ℂ) (s t : B)
    (unitary : ∀ a, (U a)ᴴ * U a = 1) (f : Label B J → I → Ω → ℝ)
    (bounded : ∀ a i ω, |f a i ω| ≤ 1) (σ : I → Ω)
    (p q : Option (Label B J)) (hp : endpointMatches s p) (hq : endpointMatches t q)
    (w : List (Label B J)) (i j : I) :
    ‖observe U s t (word U f σ (p.toList ++ w ++ q.toList)) i j‖ ≤
      ‖observe U s t (word U f σ w) i j‖ := by
  rw [observe_strip_right _ _ _ unitary _ _ _ hq, observe_strip_left _ _ _ unitary _ _ _ hp]
  exact FourierObservedWords.norm_diagonal_sandwich_entry _ _ _
    (norm_endpoint f bounded σ p) (norm_endpoint f bounded σ q) i j

/-- A centered alternating word can be made into a flat open path by
stripping at most one matching letter at each end. The excluded case is
exactly the diagonal contribution in an observation basis. -/
theorem trim_reduced (s t : B) (w : List (Label B J))
    (reduced : (w.map Prod.fst).IsChain (· ≠ ·))
    (other : s = t → ∃ a ∈ w, a.1 ≠ s) :
    ∃ p q : Option (Label B J), ∃ v : List (Label B J),
      w=p.toList++v++q.toList ∧ endpointMatches s p ∧ endpointMatches t q ∧
        (s::v.map Prod.fst++[t]).IsChain (· ≠ ·) := by
  classical
  have left : ∃ p : Option (Label B J), ∃ w' : List (Label B J),
      w=p.toList++w' ∧ endpointMatches s p ∧ (s::w'.map Prod.fst).IsChain (· ≠ ·) := by
    cases w with
    | nil => exact ⟨none,[],rfl,by simp [endpointMatches],by simp⟩
    | cons a w =>
      by_cases h : a.1=s
      · refine ⟨some a,w,rfl,by simpa [endpointMatches] using h,?_⟩
        simpa [← h] using reduced
      · refine ⟨none,a::w,rfl,by simp [endpointMatches],?_⟩
        exact List.isChain_cons_cons.mpr ⟨Ne.symm h,reduced⟩
  obtain ⟨p,w',hpw,hp,hchain⟩ := left
  cases w' using List.reverseRecOn with
  | nil =>
    have h : s≠t := by
      intro e
      obtain ⟨a,ha,hn⟩ := other e
      rw [hpw,List.append_nil] at ha
      exact hn (hp a ha)
    exact ⟨p,none,[],by simpa using hpw,hp,by simp [endpointMatches],by simp [h]⟩
  | append_singleton w' a =>
    by_cases e : a.1=t
    · refine ⟨p,some a,w',by simpa [List.append_assoc] using hpw,hp,
        by simpa [endpointMatches] using e,?_⟩
      simpa [List.map_append,e] using hchain
    · refine ⟨p,none,w'++[a],by simpa using hpw,hp,by simp [endpointMatches],?_⟩
      have hlast : (s :: (w' ++ [a]).map Prod.fst).getLast? = some a.1 := by
        rw [List.map_append]
        change ((s :: w'.map Prod.fst) ++ [a.1]).getLast? = _
        exact List.getLast?_concat
      apply List.IsChain.append hchain (List.isChain_singleton t)
      intro x hx y hy
      have ex : a.1=x := by
        rw [Option.mem_def,hlast] at hx
        exact Option.some.inj hx
      have ey : t=y := by simpa using hy
      rwa [← ex,← ey]

open Classical in
/-- The exact open-path tail, with an internal degree independent of the
sample, after matching endpoints have been removed from a reduced word. -/
theorem reduced_list_tail [Nonempty I] [Fintype Ω] (P : Law I Ω)
    (U : B → Matrix I I ℂ) (s t : B) (unitary : ∀ a, (U a)ᴴ * U a = 1)
    (f : Label B J → I → Ω → ℝ) (w : List (Label B J))
    (center : ∀ a i, ∑ ω, P.p i ω * f a i ω = 0)
    (bounded : ∀ a i ω, |f a i ω| ≤ 1)
    {C : ℝ} (hC : 0 ≤ C)
    (flat : ∀ u v, u ≠ v → ∀ i j, ‖((U u)ᴴ * U v) i j‖ ≤ C / Real.sqrt (Fintype.card I))
    (reduced : (w.map Prod.fst).IsChain (· ≠ ·))
    (other : s = t → ∃ a ∈ w, a.1 ≠ s) :
    ∃ k ≤ w.length, ∀ (r : ℕ) {η : ℝ}, 0<η →
    (∑ σ ∈ univ.filter (fun v : I → Ω => ∃ i j, η≤‖observe U s t (word U f v w) i j‖), mass P σ) ≤
      (Fintype.card I:ℝ)^2 * (((r*k:ℕ):ℝ)^(2*r*k) *
        C^(2*r*(k+1))/(Fintype.card I:ℝ)^r)/η^(2*r) := by
  classical
  obtain ⟨p,q,v,hv,hp,hq,hchain⟩ := trim_reduced s t w reduced other
  refine ⟨v.length,by rw [hv]; simp; omega,?_⟩
  intro r η hη
  refine le_trans ?_ (flat_list_tail P U s t f v center bounded hC flat hchain r hη)
  apply sum_le_sum_of_subset_of_nonneg
  · intro σ hσ
    obtain ⟨i,j,hij⟩ := (mem_filter.mp hσ).2
    rw [hv] at hij
    exact mem_filter.mpr ⟨mem_univ _,i,j,hij.trans
      (endpoint_comparison U s t unitary f bounded σ p q hp hq v i j)⟩
  · intro σ _ _
    exact mass_nonneg P σ

end EndpointTrim


section ConditionalComparison

open Classical in
/-- The diagonal contribution of a reduced word in one observation basis.
A reduced word entirely in that factor is either empty or a singleton. -/
@[expose] def referenceEntry (s t : B) (f : Label B J → I → Ω → ℝ) (σ : I → Ω)
    (w : List (Label B J)) (i j : I) : ℂ :=
  if s=t ∧ i=j then
    match w with
    | [] => 1
    | [a] => if a.1=s then (f a i (σ i) : ℂ) else 0
    | _ => 0
  else 0

omit [Fintype I] in
private theorem reference_other (s t : B) (f : Label B J → I → Ω → ℝ) (σ : I → Ω)
    (w : List (Label B J)) (other : s = t → ∃ a ∈ w, a.1 ≠ s) (i j : I) :
    referenceEntry s t f σ w i j=0 := by
  unfold referenceEntry
  split
  next h =>
    obtain ⟨a,ha,hn⟩ := other h.1
    cases w with
    | nil => simp at ha
    | cons b w =>
      cases w with
      | nil =>
        have hab : a=b := List.mem_singleton.mp ha
        subst a
        simp [hn]
      | cons c w => rfl
  next _ => rfl

open Classical in
/-- The same-basis empty and one-letter cases agree exactly with the
conditional diagonal. No concentration estimate is needed for them. -/
theorem actual_eq_reference_of_same (U : B → Matrix I I ℂ)
    (unitary : ∀ a, (U a)ᴴ * U a = 1) (s : B)
    (f : Label B J → I → Ω → ℝ) (σ : I → Ω) (w : List (Label B J))
    (reduced : (w.map Prod.fst).IsChain (· ≠ ·))
    (same : ∀ a ∈ w, a.1 = s) (i j : I) :
    observe U s s (word U f σ w) i j=referenceEntry s s f σ w i j := by
  cases w with
  | nil =>
    simp [observe,word,unitary s,referenceEntry,Matrix.one_apply]
  | cons a w =>
    have ha := same a (by simp)
    cases w with
    | nil =>
      have hdiag : observe U s s (word U f σ [a]) =
          diagonal (fun l => (f a l (σ l) : ℂ)) := by
        simp only [observe,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
          Matrix.mul_one,letter,ha]
        rw [← Matrix.mul_assoc (U s)ᴴ (U s * _) (U s)ᴴ,
          ← Matrix.mul_assoc (U s)ᴴ (U s) _,unitary s,Matrix.one_mul,
          Matrix.mul_assoc,unitary s,Matrix.mul_one]
      rw [hdiag]
      simp [referenceEntry,diagonal_apply,ha]
    | cons b w =>
      have hb := same b (by simp)
      exact ((List.isChain_cons_cons.mp reduced).1 (ha.trans hb.symm)).elim

open Classical in
/-- A common denominator for every observed word of bounded length. Matching
diagonal contributions are subtracted before taking the tail. -/
theorem comparison_tail [Nonempty I] [Fintype Ω] (P : Law I Ω)
    (U : B → Matrix I I ℂ) (s t : B) (unitary : ∀ a, (U a)ᴴ * U a = 1)
    (f : Label B J → I → Ω → ℝ) (w : List (Label B J))
    (center : ∀ a i, ∑ ω, P.p i ω * f a i ω = 0)
    (bounded : ∀ a i ω, |f a i ω| ≤ 1)
    {C : ℝ} (hC : 1 ≤ C)
    (flat : ∀ u v, u ≠ v → ∀ i j, ‖((U u)ᴴ * U v) i j‖ ≤ C / Real.sqrt (Fintype.card I))
    (reduced : (w.map Prod.fst).IsChain (· ≠ ·)) {K : ℕ} (hK : w.length ≤ K)
    (r : ℕ) {η : ℝ} (hη : 0 < η) :
    (∑ σ ∈ univ.filter (fun v : I → Ω => ∃ i j,
      η≤‖observe U s t (word U f v w) i j - referenceEntry s t f v w i j‖), mass P σ) ≤
      (Fintype.card I:ℝ)^2 * (((max 1 (r*K):ℕ):ℝ)^(2*r*K) *
        C^(2*r*(K+1))/(Fintype.card I:ℝ)^r)/η^(2*r) := by
  classical
  by_cases hother : s=t → ∃ a ∈ w, a.1≠s
  · obtain ⟨k,hk,ht⟩ := reduced_list_tail P U s t unitary f w center bounded
      (zero_le_one.trans hC) flat reduced hother
    have hrk : r*k ≤ r*K := Nat.mul_le_mul_left _ (hk.trans hK)
    have hbase : ((r*k:ℕ):ℝ) ≤ ((max 1 (r*K):ℕ):ℝ) := by
      exact_mod_cast hrk.trans (le_max_right 1 (r*K))
    have hmax : (1:ℝ) ≤ ((max 1 (r*K):ℕ):ℝ) := by
      exact_mod_cast le_max_left 1 (r*K)
    simp only [reference_other s t f _ w hother,sub_zero]
    refine (ht r hη).trans ?_
    have powk :
        ((r*k:ℕ):ℝ)^(2*r*k) ≤ ((max 1 (r*K):ℕ):ℝ)^(2*r*K) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _).trans
        (pow_le_pow_right₀ hmax (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hrk))
    have powC : C^(2*r*(k+1)) ≤ C^(2*r*(K+1)) :=
      pow_le_pow_right₀ hC (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hk.trans hK)))
    gcongr
  · have est : s=t := by by_contra hn; exact hother (fun h => (hn h).elim)
    subst t
    have hs : ∀ a∈w, a.1=s := by
      intro a ha
      by_contra hn
      exact hother (fun _ => ⟨a,ha,hn⟩)
    simpa [actual_eq_reference_of_same U unitary s f _ w reduced hs,not_le.mpr hη] using
      (show 0 ≤ (Fintype.card I:ℝ)^2 * (((max 1 (r*K):ℕ):ℝ)^(2*r*K) *
        C^(2*r*(K+1))/(Fintype.card I:ℝ)^r)/η^(2*r) by positivity)

end ConditionalComparison


section Simultaneous

variable [Fintype B] [Fintype J]

open Classical in
/-- All lists of labels of length `k`. -/
def wordsOfLength (k : ℕ) : Finset (List (Label B J)) :=
  (univ : Finset (Fin k → Label B J)).image List.ofFn

open Classical in
/-- All lists of labels of length at most `K`. -/
def wordsThrough (K : ℕ) : Finset (List (Label B J)) :=
  (range (K+1)).biUnion wordsOfLength

theorem mem_wordsThrough (K : ℕ) (w : List (Label B J)) :
    w ∈ wordsThrough K ↔ w.length≤K := by
  classical
  unfold wordsThrough wordsOfLength
  constructor
  · intro h
    obtain ⟨k,hk,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  · intro h
    refine Finset.mem_biUnion.mpr ⟨w.length, mem_range.mpr (Nat.lt_succ_of_le h),?_⟩
    exact mem_image.mpr ⟨w.get, mem_univ _, List.ofFn_get w⟩

theorem wordsThrough_card (K : ℕ) :
    (wordsThrough (B := B) (J := J) K).card≤
      (K+1)*(max 1 (Fintype.card (Label B J)))^K := by
  classical
  unfold wordsThrough
  calc
    _ ≤ (range (K+1)).card * (max 1 (Fintype.card (Label B J)))^K := by
      apply card_biUnion_le_card_mul
      intro k hk
      have hk' : k≤K := Nat.le_of_lt_succ (mem_range.mp hk)
      unfold wordsOfLength
      refine card_image_le.trans ?_
      rw [card_univ,Fintype.card_fun,Fintype.card_fin]
      exact (Nat.pow_le_pow_left (le_max_right _ _) _).trans
        (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)) hk')
    _ = _ := by rw [card_range]

open Classical in
/-- Probability of the given failure event under the site law. -/
@[expose] def failMass [Fintype Ω] (P : Law I Ω) (bad : (I → Ω) → Prop) : ℝ :=
  ∑ σ ∈ univ.filter bad, mass P σ

private theorem finite_union_fail [Fintype Ω] {T : Type*} (P : Law I Ω)
    (tests : Finset T) (bad : T → (I → Ω) → Prop) :
    failMass P (fun σ => ∃ t∈tests, bad t σ) ≤ ∑ t∈tests, failMass P (bad t) := by
  classical
  unfold failMass
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro σ _
  have nonneg (t : T) : 0 ≤ if bad t σ then mass P σ else 0 := by
    split <;> simp [mass_nonneg]
  by_cases h : ∃ t∈tests, bad t σ
  · rw [ite_eq_left h]
    obtain ⟨t,ht,hb⟩ := h
    have hu := single_le_sum (f := fun x => if bad x σ then mass P σ else 0)
      (fun t _ => nonneg t) ht
    simpa [hb] using hu
  · rw [ite_eq_right h]
    exact sum_nonneg (fun t _ => nonneg t)

open Classical in
/-- All observed entries of all centered alternating words through a fixed
degree are controlled on one event in the actual joint product law. -/
theorem simultaneous_tail [Nonempty I] [Fintype Ω] (P : Law I Ω)
    (U : B → Matrix I I ℂ) (unitary : ∀ a, (U a)ᴴ * U a = 1)
    (f : Label B J → I → Ω → ℝ)
    (center : ∀ a i, ∑ ω, P.p i ω * f a i ω = 0)
    (bounded : ∀ a i ω, |f a i ω| ≤ 1)
    {C : ℝ} (hC : 1 ≤ C)
    (flat : ∀ u v, u ≠ v → ∀ i j, ‖((U u)ᴴ * U v) i j‖ ≤ C / Real.sqrt (Fintype.card I))
    (K r : ℕ) {η : ℝ} (hη : 0 < η) :
    failMass P (fun σ => ∃ (s t : B) (w : List (Label B J)), w.length≤K ∧
      (w.map Prod.fst).IsChain (· ≠ ·) ∧ ∃ i j,
        η≤‖observe U s t (word U f σ w) i j-referenceEntry s t f σ w i j‖) ≤
      (Fintype.card B : ℝ)^2*((K:ℝ)+1)*(max 1 (Fintype.card (Label B J)):ℕ)^K *
      ((Fintype.card I:ℝ)^2 * (((max 1 (r*K):ℕ):ℝ)^(2*r*K) *
        C^(2*r*(K+1))/(Fintype.card I:ℝ)^r)/η^(2*r)) := by
  classical
  let T := B × B × List (Label B J)
  let tests : Finset T := univ.product (univ.product (wordsThrough K))
  let bad (a : T) (σ : I → Ω) := (a.2.2.map Prod.fst).IsChain (· ≠ ·) ∧ ∃ i j,
    η≤‖observe U a.1 a.2.1 (word U f σ a.2.2) i j-referenceEntry a.1 a.2.1 f σ a.2.2 i j‖
  let R : ℝ := (Fintype.card I:ℝ)^2 * (((max 1 (r*K):ℕ):ℝ)^(2*r*K) *
        C^(2*r*(K+1))/(Fintype.card I:ℝ)^r)/η^(2*r)
  have R0 : 0≤R := by
    unfold R
    positivity
  have eq : (fun σ => ∃ (s t : B) (w : List (Label B J)), w.length≤K ∧
      (w.map Prod.fst).IsChain (· ≠ ·) ∧ ∃ i j,
        η≤‖observe U s t (word U f σ w) i j-referenceEntry s t f σ w i j‖) =
      fun σ => ∃ a∈tests, bad a σ := by
    funext σ
    apply propext
    constructor
    · rintro ⟨s,t,w,hw,e⟩
      exact ⟨(s,t,w),mem_product.mpr ⟨mem_univ _,mem_product.mpr
        ⟨mem_univ _,(mem_wordsThrough K w).2 hw⟩⟩,e⟩
    · rintro ⟨⟨s,t,w⟩,hw,e⟩
      exact ⟨s,t,w,(mem_wordsThrough K w).1 (mem_product.mp (mem_product.mp hw).2).2,e⟩
  rw [eq]
  refine (finite_union_fail P tests bad).trans ?_
  calc
    _ ≤ ∑ _a∈tests, R := by
      apply sum_le_sum
      intro a ha
      have ha' : a.2.2.length≤K := by
        have h := Finset.mem_product.mp (Finset.mem_product.mp ha).2
        exact (mem_wordsThrough K a.2.2).mp h.2
      by_cases hr : (a.2.2.map Prod.fst).IsChain (· ≠ ·)
      · simpa [failMass,bad,hr,R] using
          comparison_tail P U a.1 a.2.1 unitary f a.2.2 center bounded hC flat hr ha' r hη
      · simpa [failMass,bad,hr] using R0
    _ = (tests.card:ℝ)*R := by simp
    _ ≤ _ := by
      have c : (tests.card:ℝ) ≤
          (Fintype.card B:ℝ)^2*((K:ℝ)+1)*(max 1 (Fintype.card (Label B J)):ℕ)^K := by
        have hd : tests.card ≤ (Fintype.card B)^2*((K+1)*
            (max 1 (Fintype.card (Label B J)))^K) := by
          have hcount : tests.card = Fintype.card B *
              (Fintype.card B * (wordsThrough (B := B) (J := J) K).card) := by
            calc
              _ = (univ : Finset B).card *
                ((univ : Finset B).product (wordsThrough (B := B) (J := J) K)).card :=
                Finset.card_product (univ : Finset B) _
              _ = (univ : Finset B).card * ((univ : Finset B).card *
                (wordsThrough (B := B) (J := J) K).card) := by
                rw [show ((univ : Finset B).product (wordsThrough (B := B) (J := J) K)).card = _
                  from Finset.card_product (univ : Finset B) _]
              _ = _ := by simp only [card_univ]
          rw [hcount,pow_two,← Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (wordsThrough_card (B := B) (J := J) K)
        calc
          _ ≤ (((Fintype.card B)^2*((K+1)*(max 1 (Fintype.card (Label B J)))^K):ℕ):ℝ) := by
            exact_mod_cast hd
          _ = _ := by push_cast; ring
      exact mul_le_mul_of_nonneg_right c R0

end Simultaneous

end FourierWordProbability

end

end Papers.fourier_ten_percent
