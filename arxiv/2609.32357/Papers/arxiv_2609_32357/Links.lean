/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.ExactUpper
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

/-!
# Products of links and squares

Definition 3.6 and Lemma 3.7 of arXiv:2609.32357v1. The index in the
vertex type counts interior layers, so there is always at least one link.
-/

namespace Papers.arxiv_2609_32357

public section

/-- The two end layers retain one bit each. Every interior layer retains both bits. -/
abbrev LinksVertex (n : ℕ) := Bool ⊕ ((Fin n × Bool × Bool) ⊕ Bool)

namespace LinksVertex

/-- Layer number, starting with zero at the left endpoint. -/
@[expose] def layer {n : ℕ} : LinksVertex n → ℕ
  | .inl _ => 0
  | .inr (.inl (i, _, _)) => i.val + 1
  | .inr (.inr _) => n + 1

/-- The vertex obtained after the two endpoint identifications. -/
@[expose] def atLayer {n : ℕ} (i : Fin (n + 2)) (a b : Bool) : LinksVertex n :=
  if h₀ : i.val = 0 then .inl a
  else if h₁ : i.val = n + 1 then .inr (.inr b)
  else .inr (.inl (⟨i.val - 1, by omega⟩, a, b))

@[simp] theorem layer_atLayer {n : ℕ} (i : Fin (n + 2)) (a b : Bool) :
    (atLayer i a b).layer = i.val := by
  unfold atLayer
  split
  · simp [layer, *]
  split
  · simp [layer, *]
  simp only [layer]
  omega

theorem card (n : ℕ) : Fintype.card (LinksVertex n) = 4 * (n + 1) := by
  simp [LinksVertex, Fintype.card_sum, Fintype.card_prod]
  omega

/-- Project onto the left bit before the cut and onto the right bit afterwards. -/
@[expose] def projection {n : ℕ} (k : ℕ) : LinksVertex n → Bool
  | .inl a => a
  | .inr (.inl (i, a, b)) => if i.val + 1 < k then a else b
  | .inr (.inr b) => b

theorem projection_atLayer_left {n : ℕ} {k : ℕ} (hk : k ≤ n + 1)
    (i : Fin (n + 2)) (a b : Bool) (hi : i.val < k) :
    projection k (atLayer i a b) = a := by
  unfold atLayer
  split
  · rfl
  split
  · omega
  simp [projection, show i.val - 1 + 1 < k by omega]

theorem projection_atLayer_right {n : ℕ} {k : ℕ} (hk : 0 < k)
    (i : Fin (n + 2)) (a b : Bool) (hi : k ≤ i.val) :
    projection k (atLayer i a b) = b := by
  unfold atLayer
  split
  · omega
  split
  · rfl
  simp [projection, show ¬ i.val - 1 + 1 < k by omega]

end LinksVertex

/-- The tuples, relation and side choices for one link. -/
abbrev LinkShape (Γ : Language) :=
  Σ R : {R // R ∈ Γ}, (↥R.val.tuples × ↥R.val.tuples) × (Fin R.val.arity → Bool)

/-- The constraint generated from one pair of tuples and one choice of layers. -/
@[expose] def linkConstraint {Γ : Language} {n : ℕ} (j : Fin (n + 1))
    (s : LinkShape Γ) : Constraint (LinksVertex n) :=
  ⟨s.1.val, fun i => LinksVertex.atLayer
    (if s.2.2 i then j.succ else j.castSucc) (s.2.1.1.val i) (s.2.1.2.val i)⟩

/-- Definition 3.6, with one occurrence for each choice of link, relation, tuples and sides. -/
@[expose] def linksInstance (Γ : Language) (n : ℕ) : Instance (LinksVertex n) :=
  (Finset.univ : Finset (Fin (n + 1) × LinkShape Γ)).val.map
    (fun js => linkConstraint js.1 js.2)

@[simp] theorem mem_linksInstance {Γ : Language} {n : ℕ} {c : Constraint (LinksVertex n)} :
    c ∈ linksInstance Γ n ↔ ∃ j : Fin (n + 1), ∃ s : LinkShape Γ, linkConstraint j s = c := by
  simp [linksInstance, Multiset.mem_map, Prod.exists]

theorem linksInstance_over (Γ : Language) (n : ℕ) : (linksInstance Γ n).Over Γ := by
  intro c hc
  obtain ⟨j, s, rfl⟩ := mem_linksInstance.mp hc
  exact s.1.property

theorem linksInstance_card (Γ : Language) (n : ℕ) :
    (linksInstance Γ n).card = (n + 1) * Fintype.card (LinkShape Γ) := by
  simp [linksInstance]

theorem layer_of_scope {Γ : Language} {n : ℕ} (j : Fin (n + 1)) (s : LinkShape Γ)
    (i : Fin s.1.val.arity) :
    ((linkConstraint j s).scope i).layer = j.val ∨
      ((linkConstraint j s).scope i).layer = j.val + 1 := by
  simp only [linkConstraint, LinksVertex.layer_atLayer]
  split <;> simp

/-- Removing any layer leaves a satisfiable induced subinstance (Lemma 3.7(ii)). -/
theorem linksInstance_withoutLayer (Γ : Language) (n : ℕ) (k : Fin (n + 2)) :
    ((linksInstance Γ n).inducedOn
      (Finset.univ.filter fun v => v.layer ≠ k.val)).Satisfiable := by
  refine ⟨LinksVertex.projection (k.val + if k.val = 0 then 1 else 0), ?_⟩
  intro c hc
  obtain ⟨hc, hscope⟩ := Instance.mem_inducedOn.mp hc
  obtain ⟨j, s, rfl⟩ := mem_linksInstance.mp hc
  have hne (i : Fin s.1.val.arity) : ((linkConstraint j s).scope i).layer ≠ k.val := by
    exact (Finset.mem_filter.mp (hscope (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))).2
  by_cases hj : j.val < k.val
  · have heq : (fun i => LinksVertex.projection (k.val + if k.val = 0 then 1 else 0)
        ((linkConstraint j s).scope i)) = s.2.1.1.val := by
      funext i
      have hlt := layer_of_scope j s i
      have hi := hne i
      simp only [linkConstraint, LinksVertex.layer_atLayer] at hlt hi ⊢
      have hk : k.val ≠ 0 := by omega
      simp only [hk, ite_false, Nat.add_zero]
      exact LinksVertex.projection_atLayer_left (by omega) _ _ _ (by
        rcases hlt with h | h <;> omega)
    unfold Constraint.Satisfies
    rw [heq]
    exact s.2.1.1.property
  · have heq : (fun i => LinksVertex.projection (k.val + if k.val = 0 then 1 else 0)
        ((linkConstraint j s).scope i)) = s.2.1.2.val := by
      funext i
      have hlt := layer_of_scope j s i
      have hi := hne i
      simp only [linkConstraint, LinksVertex.layer_atLayer] at hlt hi ⊢
      exact LinksVertex.projection_atLayer_right (by split <;> omega) _ _ _ (by
        rcases hlt with h | h <;> split <;> omega)
    unfold Constraint.Satisfies
    rw [heq]
    exact s.2.1.2.property

private theorem const_of_eq {α : Bool → Bool} (h : α false = α true) (b : Bool) :
    α b = α false := by
  cases b
  · rfl
  · exact h.symm

private theorem involutive_of_ne {α : Bool → Bool} (h : α false ≠ α true) (b : Bool) :
    α (α b) = b := by
  cases h₀ : α false <;> cases h₁ : α true <;> cases b <;> simp_all

private theorem safeToFlip_of_mix {R : BooleanRelation} (bias : Bool)
    (g : Bool → Bool → Bool) (hflip : g (!bias) bias = bias)
    (hmix : ∀ a ∈ R.tuples, ∀ b ∈ R.tuples, ∀ S : Finset (Fin R.arity),
      (fun i => if i ∈ S then g (a i) (b i) else a i) ∈ R.tuples) :
    R.SafeToFlip bias := by
  classical
  intro a ha target hstay hwitness
  have hpartial (S : Finset (Fin R.arity)) :
      (fun i => if i ∈ S then target i else a i) ∈ R.tuples := by
    induction S using Finset.induction_on with
    | empty => simpa using ha
    | @insert i S hi ih =>
      by_cases heq : target i = a i
      · convert ih using 1
        ext j
        by_cases hj : j = i
        · subst j
          simp [hi, heq]
        · simp [Finset.mem_insert, hj]
      have habias : a i = !bias := by
        cases bias <;> cases hai : a i <;> cases hti : target i <;>
          simp_all
      have htbias : target i = bias := by
        cases bias <;> cases hti : target i <;> simp_all
      obtain ⟨d, hd, hdi⟩ := hwitness i htbias
      have hm := hmix (fun j => if j ∈ S then target j else a j) ih
        d hd {i}
      convert hm using 1
      ext j
      by_cases hj : j = i
      · subst j
        simp [hi, htbias, habias, hdi, hflip]
      · simp [Finset.mem_insert, hj]
  simpa using hpartial Finset.univ

private theorem structural_of_firstChange {Γ : Language}
    (hne : ∀ R ∈ Γ, R.tuples.Nonempty) (g : Bool → Bool → Bool)
    (hchange : g ≠ fun a _ => a)
    (hmix : ∀ R ∈ Γ, ∀ a ∈ R.tuples, ∀ b ∈ R.tuples,
      ∀ S : Finset (Fin R.arity),
        (fun i => if i ∈ S then g (a i) (b i) else a i) ∈ R.tuples) :
    Γ.Structural := by
  classical
  have hvalid (b : Bool) (hb : g (!b) (!b) = b) : Γ.ValidAt b := by
    intro R hR
    obtain ⟨a, ha⟩ := hne R hR
    convert hmix R hR a ha a ha (Finset.univ.filter fun i => a i ≠ b) using 1
    ext i
    cases h : a i <;> cases b <;> simp_all
  by_cases h₀ : g false false = true
  · exact Or.inr (Or.inl (hvalid true h₀))
  by_cases h₁ : g true true = false
  · exact Or.inl (hvalid false h₁)
  by_cases h₂ : g false true = true
  · refine Or.inr (Or.inr (Or.inl fun R hR => ?_))
    exact (R.strictlyEssential_iff_safeToFlip true).mpr <|
      safeToFlip_of_mix true g h₂ (hmix R hR)
  by_cases h₃ : g true false = false
  · refine Or.inr (Or.inr (Or.inr fun R hR => ?_))
    exact (R.strictlyEssential_iff_safeToFlip false).mpr <|
      safeToFlip_of_mix false g h₃ (hmix R hR)
  exfalso
  apply hchange
  funext a b
  cases a <;> cases b <;> simp_all

/-- A satisfying assignment to the products of links and squares forces one of the four
structural classes in the Boolean finite-duality criterion. -/
theorem structural_of_linksInstance_satisfiable {Γ : Language}
    (hΓ : Γ.WellFormed) {n : ℕ} (hsat : (linksInstance Γ n).Satisfiable) :
    Γ.Structural := by
  classical
  obtain ⟨x, hx⟩ := hsat
  let f (i : Fin (n + 2)) (a b : Bool) := x (LinksVertex.atLayer i a b)
  let α (a : Bool) := x (Sum.inl a)
  let β (b : Bool) := x (Sum.inr (Sum.inr b))
  have hf₀ (a b : Bool) : f 0 a b = α a := by
    simp [f, α, LinksVertex.atLayer]
  have hfN (a b : Bool) : f (Fin.last (n + 1)) a b = β b := by
    simp [f, β, LinksVertex.atLayer]
  have mix (R : BooleanRelation) (hR : R ∈ Γ) (a b : Fin R.arity → Bool)
      (ha : a ∈ R.tuples) (hb : b ∈ R.tuples) (j : Fin (n + 1))
      (δ : Fin R.arity → Bool) :
      (fun i => f (if δ i then j.succ else j.castSucc) (a i) (b i)) ∈ R.tuples := by
    let s : LinkShape Γ := ⟨⟨R, hR⟩, (⟨a, ha⟩, ⟨b, hb⟩), δ⟩
    exact hx (linkConstraint j s) (mem_linksInstance.mpr ⟨j, s, rfl⟩)
  have endoα (R : BooleanRelation) (hR : R ∈ Γ) (a : Fin R.arity → Bool)
      (ha : a ∈ R.tuples) : (fun i => α (a i)) ∈ R.tuples := by
    simpa [hf₀] using mix R hR a a ha ha 0 (fun _ => false)
  have endoβ (R : BooleanRelation) (hR : R ∈ Γ) (a : Fin R.arity → Bool)
      (ha : a ∈ R.tuples) : (fun i => β (a i)) ∈ R.tuples := by
    have heq : (Fin.last n).succ = Fin.last (n + 1) := rfl
    simpa [heq, hfN] using mix R hR a a ha ha (Fin.last n) (fun _ => true)
  by_cases hα : α false = α true
  · have hv : Γ.ValidAt (α false) := by
      intro R hR
      obtain ⟨a, ha⟩ := (hΓ.2 R hR).2
      simpa only [const_of_eq hα] using endoα R hR a ha
    cases h : α false
    · exact Or.inl (h ▸ hv)
    · exact Or.inr (Or.inl (h ▸ hv))
  by_cases hβ : β false = β true
  · have hv : Γ.ValidAt (β false) := by
      intro R hR
      obtain ⟨a, ha⟩ := (hΓ.2 R hR).2
      simpa only [const_of_eq hβ] using endoβ R hR a ha
    cases h : β false
    · exact Or.inl (h ▸ hv)
    · exact Or.inr (Or.inl (h ▸ hv))
  let g (i : Fin (n + 2)) (a b : Bool) := f i (α a) (β b)
  have hg₀ : g 0 = fun a _ => a := by
    funext a b
    exact (hf₀ _ _).trans (involutive_of_ne hα a)
  have hgN : g (Fin.last (n + 1)) = fun _ b => b := by
    funext a b
    exact (hfN _ _).trans (involutive_of_ne hβ b)
  by_contra hn
  have hevery (k : ℕ) (hk : k < n + 2) : g ⟨k, hk⟩ = fun a _ => a := by
    induction k with
    | zero => exact hg₀
    | succ k ih =>
      let j : Fin (n + 1) := ⟨k, by omega⟩
      have hj : g j.castSucc = fun a _ => a := ih (by omega)
      change g j.succ = _
      by_contra hchange
      apply hn (structural_of_firstChange (fun R hR => (hΓ.2 R hR).2)
        (g j.succ) hchange ?_)
      intro R hR a ha b hb S
      have hm := mix R hR _ _ (endoα R hR a ha) (endoβ R hR b hb)
        j (fun i => decide (i ∈ S))
      convert hm using 1
      ext i
      by_cases hi : i ∈ S
      · simp [hi, g]
      · simpa [hi] using (congrFun (congrFun hj (a i)) (b i)).symm
  have hf := congrFun (congrFun (hgN.symm.trans (hevery (n + 1) (by omega))) false) true
  contradiction

/-- Lemma 3.7(i), via the structural consequence of a solution. -/
theorem linksInstance_unsatisfiable {Γ : Language} (hΓ : Γ.WellFormed)
    (h : ¬ Γ.FiniteDuality) (n : ℕ) : ¬ (linksInstance Γ n).Satisfiable :=
  fun hs => h (Language.finiteDuality_of_structural (structural_of_linksInstance_satisfiable hΓ hs))

/-- Proposition 2.6. The converse follows from the arbitrarily many indispensable layers
of the product-of-links-and-squares instances. -/
theorem finiteDuality_iff_structural {Γ : Language} (hΓ : Γ.WellFormed) :
    Γ.FiniteDuality ↔ Γ.Structural := by
  classical
  refine ⟨?_, Language.finiteDuality_of_structural⟩
  rintro ⟨d, hd⟩
  by_contra hnot
  have hunsat : ¬ (linksInstance Γ d).Satisfiable :=
    fun h => hnot (structural_of_linksInstance_satisfiable hΓ h)
  obtain ⟨U, hU, hbad⟩ := hd _ (linksInstance_over Γ d) hunsat
  have hex : ∃ k : Fin (d + 2), ∀ v ∈ U, v.layer ≠ k.val := by
    by_contra! h
    have hsub : (Finset.range (d + 2)) ⊆ U.image LinksVertex.layer := by
      intro k hk
      obtain ⟨v, hv, heq⟩ := h ⟨k, Finset.mem_range.mp hk⟩
      exact Finset.mem_image.mpr ⟨v, hv, heq⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hcard' : (U.image LinksVertex.layer).card ≤ U.card := Finset.card_image_le
    omega
  obtain ⟨k, hmissing⟩ := hex
  obtain ⟨x, hx⟩ := linksInstance_withoutLayer Γ d k
  apply hbad
  refine ⟨x, fun c hc => hx c ?_⟩
  obtain ⟨hc, hscope⟩ := Instance.mem_inducedOn.mp hc
  exact Instance.mem_inducedOn.mpr ⟨hc, fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmissing v (hscope hv)⟩⟩

end

end Papers.arxiv_2609_32357
