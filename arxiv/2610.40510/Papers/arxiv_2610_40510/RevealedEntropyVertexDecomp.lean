module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.RevealedEntropyEdgeInc

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Reverse Vertex-Addition Construction and Fiber Decomposition (Appendix E.3, Step 2(b))

Exact combinatorial coupling between partial pairings on `n + 1` vertices (`CM_{n+1,d,K}`) and
partial pairings on `n` vertices (`CM_{n,d,K-k-l}`) used in Step 2(b) of Appendix E.3 of
Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking
Threshold* (arXiv:2610.40510v2):

1. Reverse construction (`extendWithLoop`, `insertEdges`, `attachNewVertex`) and exact
   configuration-weight factorization (`partialConfigWeight_attachNewVertex`).
2. Exact `l!`-to-1 fiber bijection over `(k, l)`-realizations (`card_fiber_mul_factorial`),
   exact factorial cardinality (`card_partialPairingFinset_mul_eq`), and exact unplanted
   expectation decomposition (`cmPartialMeasure_vertex_decomp`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

section NewVertexCoupling

private lemma regHalfEdge_ext {d n : ℕ} {x y : RegHalfEdge d n} (h1 : x.1 = y.1) (h2 : x.2 = y.2) :
    x = y := by
  rcases x with ⟨u, r⟩; rcases y with ⟨v, s⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

/-- Embed an old half-edge on `Fin n` into `Fin (n + 1)`. -/
@[expose] def castSuccHalfEdge {d n : ℕ} (e : RegHalfEdge d n) : RegHalfEdge d (n + 1) :=
  ⟨e.1.castSucc, e.2⟩

/-- Half-edge `r : Fin d` on the newly added vertex `Fin.last n`. -/
@[expose] def newHalfEdge {d n : ℕ} (r : Fin d) : RegHalfEdge d (n + 1) :=
  ⟨Fin.last n, r⟩

private lemma castSuccHalfEdge_injective {d n : ℕ} :
    Function.Injective (castSuccHalfEdge (d := d) (n := n)) := fun x y h => by
  rcases x with ⟨u, r⟩; rcases y with ⟨v, s⟩
  have h1 : u = v := Fin.castSucc_injective n (congrArg Sigma.fst h)
  subst h1
  exact regHalfEdge_ext rfl (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

private lemma newHalfEdge_injective {d n : ℕ} :
    Function.Injective (newHalfEdge (d := d) (n := n)) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj_iff.mp h).2

private lemma castSuccHalfEdge_ne_newHalfEdge {d n : ℕ} (x : RegHalfEdge d n) (r : Fin d) :
    castSuccHalfEdge x ≠ newHalfEdge r := fun h =>
  Fin.castSucc_ne_last x.1 (congrArg Sigma.fst h)

/-- Self-loop half-edges incident to the last vertex `Fin.last n`. -/
@[expose] def loopHalfEdges {d n : ℕ} (g' : RegPairing d (n + 1)) : Finset (Fin d) :=
  Finset.univ.filter fun r =>
    (g' (newHalfEdge r)).1 = Fin.last n ∧ g' (newHalfEdge r) ≠ newHalfEdge r

/-- External half-edges on `Fin.last n` matched to vertices `< Fin.last n`. -/
@[expose] def extHalfEdges {d n : ℕ} (g' : RegPairing d (n + 1)) : Finset (Fin d) :=
  Finset.univ.filter fun r => (g' (newHalfEdge r)).1 ≠ Fin.last n

/-- Number of self-loops on `Fin.last n`. -/
@[expose] def loopCount {d n : ℕ} (g' : RegPairing d (n + 1)) : ℕ := #(loopHalfEdges g') / 2

/-- Number of external edges from `Fin.last n` to `[n]`. -/
@[expose] def extCount {d n : ℕ} (g' : RegPairing d (n + 1)) : ℕ := #(extHalfEdges g')

/-- Valid `(k, l)` pairs of `(self-loops, external edges)` on a vertex of degree `d`. -/
@[expose] def validPairs (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter fun b => 2 * b.1 + b.2 ≤ d

/-- Ordered new-vertex configurations `(ρ, r)` consisting of a `k`-loop partial pairing `ρ` on
`Fin d` and an injective `l`-tuple `r : Fin l → Fin d` of fixed points of `ρ`. -/
@[expose] def newVertexConf (d k l : ℕ) : Finset (Equiv.Perm (Fin d) × (Fin l → Fin d)) :=
  Finset.univ.filter fun c =>
    IsPartialPairingJ c.1 k ∧ Function.Injective c.2 ∧ ∀ i, c.1 (c.2 i) = c.2 i

/-- Extend an old partial pairing `g` on `[n]` by a loop permutation `ρ` on vertex `Fin.last n`. -/
@[expose] def extendWithLoop {d n : ℕ} (g : RegPairing d n) (ρ : Equiv.Perm (Fin d)) :
    RegPairing d (n + 1) where
  toFun p := if h : p.1 = Fin.last n then newHalfEdge (ρ p.2)
    else castSuccHalfEdge (g ⟨p.1.castPred h, p.2⟩)
  invFun p := if h : p.1 = Fin.last n then newHalfEdge (ρ.symm p.2)
    else castSuccHalfEdge (g.symm ⟨p.1.castPred h, p.2⟩)
  left_inv p := by
    rcases p with ⟨v, s⟩
    by_cases h : v = Fin.last n
    · subst h; simp [newHalfEdge]
    · simp only [h, ↓reduceDIte, castSuccHalfEdge, Fin.castSucc_ne_last, Fin.castPred_castSucc,
        Sigma.eta, Equiv.symm_apply_apply]
      exact regHalfEdge_ext (Fin.castSucc_castPred v h) rfl
  right_inv p := by
    rcases p with ⟨v, s⟩
    by_cases h : v = Fin.last n
    · subst h; simp [newHalfEdge]
    · simp only [h, ↓reduceDIte, castSuccHalfEdge, Fin.castSucc_ne_last, Fin.castPred_castSucc,
        Sigma.eta, Equiv.apply_symm_apply]
      exact regHalfEdge_ext (Fin.castSucc_castPred v h) rfl

@[simp] private lemma extendWithLoop_castSucc {d n : ℕ} (g : RegPairing d n)
    (ρ : Equiv.Perm (Fin d)) (x : RegHalfEdge d n) :
    extendWithLoop g ρ (castSuccHalfEdge x) = castSuccHalfEdge (g x) := by
  rcases x with ⟨v, s⟩
  simp [extendWithLoop, castSuccHalfEdge, Fin.castSucc_ne_last]

@[simp] private lemma extendWithLoop_new {d n : ℕ} (g : RegPairing d n)
    (ρ : Equiv.Perm (Fin d)) (r : Fin d) :
    extendWithLoop g ρ (newHalfEdge r) = newHalfEdge (ρ r) := by
  simp [extendWithLoop, newHalfEdge]

private lemma isPartialPairingJ_extendWithLoop {d n j k : ℕ} {g : RegPairing d n}
    {ρ : Equiv.Perm (Fin d)} (hg : IsPartialPairingJ g j) (hρ : IsPartialPairingJ ρ k) :
    IsPartialPairingJ (extendWithLoop g ρ) (j + k) := by
  refine ⟨fun p => ?_, ?_⟩
  · rcases p with ⟨v, s⟩
    by_cases h : v = Fin.last n
    · subst h; rw [show (⟨Fin.last n, s⟩ : RegHalfEdge d (n + 1)) = newHalfEdge s from rfl,
        extendWithLoop_new, extendWithLoop_new, hρ.1 s]
    · have hp : (⟨v, s⟩ : RegHalfEdge d (n + 1)) = castSuccHalfEdge ⟨v.castPred h, s⟩ :=
        regHalfEdge_ext (Fin.castSucc_castPred v h).symm rfl
      rw [hp, extendWithLoop_castSucc, extendWithLoop_castSucc, hg.1]
  · let S₁ := (Finset.univ.filter fun x : RegHalfEdge d n => g x ≠ x).image castSuccHalfEdge
    let S₂ := (Finset.univ.filter fun r : Fin d => ρ r ≠ r).image (newHalfEdge (d := d) (n := n))
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hp2
      exact castSuccHalfEdge_ne_newHalfEdge x r hr.symm
    have hset : (Finset.univ.filter fun p : RegHalfEdge d (n + 1) => extendWithLoop g ρ p ≠ p) =
        S₁ ∪ S₂ := by
      ext ⟨v, s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        S₁, S₂]
      by_cases h : v = Fin.last n
      · subst h
        change extendWithLoop g ρ (newHalfEdge s) ≠ newHalfEdge s ↔ _
        rw [extendWithLoop_new, ne_eq, newHalfEdge_injective.eq_iff]
        constructor
        · intro hne; exact Or.inr ⟨s, hne, rfl⟩
        · rintro (⟨x, _, hx⟩ | ⟨r, hr, hreq⟩)
          · exact False.elim (castSuccHalfEdge_ne_newHalfEdge x s hx)
          · rw [← newHalfEdge_injective hreq]; exact hr
      · have hp : (⟨v, s⟩ : RegHalfEdge d (n + 1)) = castSuccHalfEdge ⟨v.castPred h, s⟩ :=
          regHalfEdge_ext (Fin.castSucc_castPred v h).symm rfl
        rw [hp, extendWithLoop_castSucc, ne_eq, castSuccHalfEdge_injective.eq_iff]
        constructor
        · intro hne; exact Or.inl ⟨⟨v.castPred h, s⟩, hne, rfl⟩
        · rintro (⟨x, hx, hxeq⟩ | ⟨r, _, hr⟩)
          · rw [← castSuccHalfEdge_injective hxeq]; exact hx
          · exact False.elim (castSuccHalfEdge_ne_newHalfEdge _ r hr.symm)
    rw [hset, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ castSuccHalfEdge_injective,
      Finset.card_image_of_injective _ newHalfEdge_injective, hg.2, hρ.2]
    omega

private lemma partialConfigWeight_extendWithLoop {d n k : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) {g : RegPairing d n} {ρ : Equiv.Perm (Fin d)}
    (hρ : IsPartialPairingJ ρ k) (σ' : Fin (n + 1) → Ω) :
    partialConfigWeight bk (extendWithLoop g ρ) t σ' =
      partialConfigWeight bk g t (σ' ∘ Fin.castSucc) *
        (bk.π (t : ℂ) (σ' (Fin.last n))).re * ((bk.M (t : ℂ) (σ' (Fin.last n))
          (σ' (Fin.last n))).re) ^ k := by
  have hpi : ∏ v : Fin (n + 1), (bk.π (t : ℂ) (σ' v)).re =
      (∏ v : Fin n, (bk.π (t : ℂ) (σ' v.castSucc)).re) * (bk.π (t : ℂ) (σ' (Fin.last n))).re :=
    Fin.prod_univ_castSucc (fun v => (bk.π (t : ℂ) (σ' v)).re)
  let E₁ := (partialPairingEdges g).image (Sym2.map castSuccHalfEdge)
  let E₂ := (partialPairingEdges ρ).image (Sym2.map (newHalfEdge (d := d) (n := n)))
  have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e he1 he2 => by
    obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨e2, _, heq⟩ := Finset.mem_image.mp he2
    induction e1 using Sym2.ind with | _ x y =>
    induction e2 using Sym2.ind with | _ r s =>
    change s(newHalfEdge r, newHalfEdge s) = s(castSuccHalfEdge x, castSuccHalfEdge y) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact castSuccHalfEdge_ne_newHalfEdge x r h1.symm
    · exact castSuccHalfEdge_ne_newHalfEdge y r h1.symm
  have hedges : partialPairingEdges (extendWithLoop g ρ) = E₁ ∪ E₂ := by
    ext e
    simp only [mem_partialPairingEdges_iff, Finset.mem_union, Finset.mem_image, E₁, E₂]
    constructor
    · rintro ⟨⟨v, s⟩, hne, rfl⟩
      by_cases h : v = Fin.last n
      · subst h
        change extendWithLoop g ρ (newHalfEdge s) ≠ newHalfEdge s at hne
        rw [extendWithLoop_new] at hne
        have hne' : ρ s ≠ s := fun heq => hne (by rw [heq])
        exact Or.inr ⟨s(s, ρ s), ⟨s, hne', rfl⟩, by
          change Sym2.map newHalfEdge s(s, ρ s) =
            s(newHalfEdge s, extendWithLoop g ρ (newHalfEdge s))
          rw [extendWithLoop_new]; rfl⟩
      · have hp : (⟨v, s⟩ : RegHalfEdge d (n + 1)) = castSuccHalfEdge ⟨v.castPred h, s⟩ :=
          regHalfEdge_ext (Fin.castSucc_castPred v h).symm rfl
        rw [hp, extendWithLoop_castSucc] at hne ⊢
        have hne' : g ⟨v.castPred h, s⟩ ≠ ⟨v.castPred h, s⟩ := fun heq => hne (by rw [heq])
        exact Or.inl ⟨s(⟨v.castPred h, s⟩, g ⟨v.castPred h, s⟩), ⟨_, hne', rfl⟩, rfl⟩
    · rintro (⟨e1, ⟨x, hx, rfl⟩, rfl⟩ | ⟨e2, ⟨r, hr, rfl⟩, rfl⟩)
      · refine ⟨castSuccHalfEdge x, ?_, ?_⟩
        · rw [extendWithLoop_castSucc]; exact fun h => hx (castSuccHalfEdge_injective h)
        · rw [extendWithLoop_castSucc]; rfl
      · refine ⟨newHalfEdge r, ?_, ?_⟩
        · rw [extendWithLoop_new]; exact fun h => hr (newHalfEdge_injective h)
        · rw [extendWithLoop_new]; rfl
  have hedge : partialEdgeWeight bk (extendWithLoop g ρ) t σ' =
      partialEdgeWeight bk g t (σ' ∘ Fin.castSucc) *
        ((bk.M (t : ℂ) (σ' (Fin.last n)) (σ' (Fin.last n))).re) ^ k := by
    unfold partialEdgeWeight
    rw [hedges, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h => Sym2.map.injective castSuccHalfEdge_injective h),
      Finset.prod_image (fun _ _ _ _ h => Sym2.map.injective newHalfEdge_injective h)]
    congr 1
    · refine Finset.prod_congr rfl fun e _ => ?_
      induction e using Sym2.ind with | _ x y => rfl
    · have hconst : ∀ e ∈ partialPairingEdges ρ,
          Sym2.lift ⟨fun x y : RegHalfEdge d (n + 1) => (bk.M (t : ℂ) (σ' x.1) (σ' y.1)).re,
            fun _ _ => congrArg Complex.re (bk.M_symm (t : ℂ) _ _)⟩
            (Sym2.map (newHalfEdge (d := d) (n := n)) e) =
          (bk.M (t : ℂ) (σ' (Fin.last n)) (σ' (Fin.last n))).re := fun e _ => by
        induction e using Sym2.ind with | _ r s => rfl
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hρ.card_edges]
  unfold partialConfigWeight
  rw [hpi, hedge]
  simp only [Function.comp_apply]
  ring

/-- Insert `l` disjoint edges `(a i, b i)` sequentially into a partial pairing. -/
@[expose] def insertEdges {d n : ℕ} : {l : ℕ} → RegPairing d (n + 1) →
    (Fin l → RegHalfEdge d (n + 1)) → (Fin l → RegHalfEdge d (n + 1)) → RegPairing d (n + 1)
  | 0, g, _, _ => g
  | _ + 1, g, a, b =>
      insertEdge (insertEdges g (a ∘ Fin.castSucc) (b ∘ Fin.castSucc))
        (a (Fin.last _)) (b (Fin.last _))

private lemma insertEdges_spec {d n l : ℕ} {g : RegPairing d (n + 1)}
    {a b : Fin l → RegHalfEdge d (n + 1)} (hg : IsPartialPairing g)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b) (hdisj : ∀ i j, a i ≠ b j)
    (ha_fix : ∀ i, g (a i) = a i) (hb_fix : ∀ i, g (b i) = b i) :
    IsPartialPairing (insertEdges g a b) ∧
      (∀ i, insertEdges g a b (a i) = b i) ∧
      (∀ i, insertEdges g a b (b i) = a i) ∧
      (∀ x, (∀ i, x ≠ a i) → (∀ i, x ≠ b i) → insertEdges g a b x = g x) := by
  induction l with
  | zero => exact ⟨hg, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ _ _ => rfl⟩
  | succ l ih =>
    have ha' : Function.Injective (a ∘ Fin.castSucc) :=
      fun _ _ h => Fin.castSucc_injective l (ha_inj h)
    have hb' : Function.Injective (b ∘ Fin.castSucc) :=
      fun _ _ h => Fin.castSucc_injective l (hb_inj h)
    obtain ⟨hg1, hl1, hr1, hne1⟩ := ih ha' hb' (fun u v => hdisj u.castSucc v.castSucc)
      (fun i => ha_fix i.castSucc) (fun i => hb_fix i.castSucc)
    have hfa : insertEdges g (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (a (Fin.last l)) =
        a (Fin.last l) :=
      (hne1 _ (fun i h => (Fin.castSucc_ne_last i) (ha_inj h.symm))
        (fun i => hdisj (Fin.last l) i.castSucc)).trans (ha_fix _)
    have hfb : insertEdges g (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (b (Fin.last l)) =
        b (Fin.last l) :=
      (hne1 _ (fun i => (hdisj i.castSucc (Fin.last l)).symm)
        (fun i h => (Fin.castSucc_ne_last i) (hb_inj h.symm))).trans (hb_fix _)
    have hinv : IsPartialPairing (insertEdges g a b) := by
      simp only [insertEdges]
      exact (isPartialPairingJ_insertEdge ⟨hg1, (two_mul_card_partialPairingEdges hg1).symm⟩
        hfa hfb (hdisj (Fin.last l) (Fin.last l))).1
    refine ⟨hinv, fun i => ?_, fun i => ?_, fun x hxa hxb => ?_⟩
    · simp only [insertEdges]
      refine Fin.lastCases (insertEdge_apply_left hfa) (fun j => ?_) i
      rw [insertEdge_apply_of_ne hg1 hfa hfb
        (fun h => (Fin.castSucc_ne_last j) (ha_inj h)) (hdisj j.castSucc (Fin.last l))]
      exact hl1 j
    · simp only [insertEdges]
      refine Fin.lastCases (insertEdge_apply_right hfb) (fun j => ?_) i
      rw [insertEdge_apply_of_ne hg1 hfa hfb
        (hdisj (Fin.last l) j.castSucc).symm (fun h => (Fin.castSucc_ne_last j) (hb_inj h))]
      exact hr1 j
    · simp only [insertEdges]
      rw [insertEdge_apply_of_ne hg1 hfa hfb (hxa (Fin.last l)) (hxb (Fin.last l))]
      exact hne1 x (fun i => hxa i.castSucc) (fun i => hxb i.castSucc)

private lemma isPartialPairingJ_insertEdges {d n l m : ℕ} {g : RegPairing d (n + 1)}
    {a b : Fin l → RegHalfEdge d (n + 1)} (hg : IsPartialPairingJ g m)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b) (hdisj : ∀ i j, a i ≠ b j)
    (ha_fix : ∀ i, g (a i) = a i) (hb_fix : ∀ i, g (b i) = b i) :
    IsPartialPairingJ (insertEdges g a b) (m + l) := by
  induction l with
  | zero => simpa [insertEdges] using hg
  | succ l ih =>
    have ha' : Function.Injective (a ∘ Fin.castSucc) :=
      fun _ _ h => Fin.castSucc_injective l (ha_inj h)
    have hb' : Function.Injective (b ∘ Fin.castSucc) :=
      fun _ _ h => Fin.castSucc_injective l (hb_inj h)
    have hg1 := ih ha' hb' (fun u v => hdisj u.castSucc v.castSucc)
      (fun i => ha_fix i.castSucc) (fun i => hb_fix i.castSucc)
    have hne1 := (insertEdges_spec hg.1 ha' hb' (fun u v => hdisj u.castSucc v.castSucc)
      (fun i => ha_fix i.castSucc) (fun i => hb_fix i.castSucc)).2.2.2
    have hfa : insertEdges g (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (a (Fin.last l)) =
        a (Fin.last l) :=
      (hne1 _ (fun i h => (Fin.castSucc_ne_last i) (ha_inj h.symm))
        (fun i => hdisj (Fin.last l) i.castSucc)).trans (ha_fix _)
    have hfb : insertEdges g (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (b (Fin.last l)) =
        b (Fin.last l) :=
      (hne1 _ (fun i => (hdisj i.castSucc (Fin.last l)).symm)
        (fun i h => (Fin.castSucc_ne_last i) (hb_inj h.symm))).trans (hb_fix _)
    simpa [insertEdges, Nat.add_assoc] using
      isPartialPairingJ_insertEdge hg1 hfa hfb (hdisj (Fin.last l) (Fin.last l))

private lemma partialConfigWeight_insertEdges {d n l : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) {g : RegPairing d (n + 1)} {a b : Fin l → RegHalfEdge d (n + 1)}
    (hg : IsPartialPairing g) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hdisj : ∀ i j, a i ≠ b j) (ha_fix : ∀ i, g (a i) = a i) (hb_fix : ∀ i, g (b i) = b i)
    (σ' : Fin (n + 1) → Ω) :
    partialConfigWeight bk (insertEdges g a b) t σ' =
      partialConfigWeight bk g t σ' *
        ∏ i : Fin l, (bk.M (t : ℂ) (σ' (a i).1) (σ' (b i).1)).re := by
  induction l with
  | zero => simp [insertEdges]
  | succ l ih =>
    have ha' : Function.Injective (a ∘ Fin.castSucc) :=
      fun _ _ h => Fin.castSucc_injective l (ha_inj h)
    have hb' : Function.Injective (b ∘ Fin.castSucc) :=
      fun _ _ h => Fin.castSucc_injective l (hb_inj h)
    obtain ⟨hg1_inv, _, _, hne1⟩ := insertEdges_spec hg ha' hb'
      (fun u v => hdisj u.castSucc v.castSucc)
      (fun i => ha_fix i.castSucc) (fun i => hb_fix i.castSucc)
    have hfa : insertEdges g (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (a (Fin.last l)) =
        a (Fin.last l) :=
      (hne1 _ (fun i h => (Fin.castSucc_ne_last i) (ha_inj h.symm))
        (fun i => hdisj (Fin.last l) i.castSucc)).trans (ha_fix _)
    have hfb : insertEdges g (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (b (Fin.last l)) =
        b (Fin.last l) :=
      (hne1 _ (fun i => (hdisj i.castSucc (Fin.last l)).symm)
        (fun i h => (Fin.castSucc_ne_last i) (hb_inj h.symm))).trans (hb_fix _)
    simp only [insertEdges]
    rw [partialConfigWeight_insertEdge bk hg1_inv t σ' hfa hfb (hdisj (Fin.last l) (Fin.last l)),
      ih ha' hb' (fun u v => hdisj u.castSucc v.castSucc)
        (fun i => ha_fix i.castSucc) (fun i => hb_fix i.castSucc),
      Fin.prod_univ_castSucc, mul_assoc]
    rfl

/-- Reverse construction: attach vertex `Fin.last n` with loop involution `ρ`, external half-edges
`r : Fin l → Fin d`, and target unmatched old half-edges `e : Fin l → RegHalfEdge d n`. -/
@[expose] def attachNewVertex {d n l : ℕ} (g : RegPairing d n) (ρ : Equiv.Perm (Fin d))
    (r : Fin l → Fin d) (e : Fin l → RegHalfEdge d n) : RegPairing d (n + 1) :=
  insertEdges (extendWithLoop g ρ) (fun i => castSuccHalfEdge (e i)) (fun i => newHalfEdge (r i))

/-- Weight factorization for `attachNewVertex`: independent of the concrete choice of `(ρ, r)`. -/
theorem partialConfigWeight_attachNewVertex {d n j k l : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) {g : RegPairing d n}
    (hg : IsPartialPairingJ g j) {c : Equiv.Perm (Fin d) × (Fin l → Fin d)}
    (hc : c ∈ newVertexConf d k l) {e : Fin l → RegHalfEdge d n}
    (he : e ∈ unmatchedTuples g l) (σ' : Fin (n + 1) → Ω) :
    partialConfigWeight bk (attachNewVertex g c.1 c.2 e) t σ' =
      partialConfigWeight bk g t (σ' ∘ Fin.castSucc) *
        (bk.π (t : ℂ) (σ' (Fin.last n))).re *
        vertexWeight bk t k l (σ' ∘ Fin.castSucc) e (σ' (Fin.last n)) := by
  obtain ⟨hρ, hr_inj, hr_fix⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨he_fix, he_inj⟩ := mem_unmatchedTuples.mp he
  have h1 := partialConfigWeight_insertEdges (a := fun i => castSuccHalfEdge (e i))
    (b := fun i => newHalfEdge (c.2 i)) bk t (isPartialPairingJ_extendWithLoop hg hρ).1
    (fun _ _ h => he_inj (castSuccHalfEdge_injective h))
    (fun _ _ h => hr_inj (newHalfEdge_injective h))
    (fun i u => castSuccHalfEdge_ne_newHalfEdge (e i) (c.2 u))
    (fun i => by simp [he_fix i]) (fun i => by simp [hr_fix i]) σ'
  rw [attachNewVertex, h1, partialConfigWeight_extendWithLoop bk t hρ σ']
  unfold vertexWeight
  have hprod : ∏ i : Fin l, (bk.M (t : ℂ) (σ' (castSuccHalfEdge (e i)).1)
      (σ' (newHalfEdge (c.2 i)).1)).re =
      ∏ i : Fin l, (bk.M (t : ℂ) (σ' (Fin.last n)) ((σ' ∘ Fin.castSucc) (e i).1)).re :=
    Finset.prod_congr rfl fun i _ => congrArg Complex.re (bk.M_symm (t : ℂ) _ _)
  rw [hprod]; ring

private def loopInvFun {d n : ℕ} (g' : RegPairing d (n + 1)) (r : Fin d) : Fin d :=
  if (g' (newHalfEdge r)).1 = Fin.last n then (g' (newHalfEdge r)).2 else r

private lemma loopInvFun_invol {d n : ℕ} {g' : RegPairing d (n + 1)} (hg' : IsPartialPairing g')
    (r : Fin d) : loopInvFun g' (loopInvFun g' r) = r := by
  unfold loopInvFun
  by_cases h : (g' (newHalfEdge r)).1 = Fin.last n
  · have heq : g' (newHalfEdge r) = newHalfEdge (g' (newHalfEdge r)).2 := regHalfEdge_ext h rfl
    have hback : g' (newHalfEdge (g' (newHalfEdge r)).2) = newHalfEdge r := by rw [← heq, hg']
    simp only [h, ↓reduceIte]
    rw [hback]
    simp [newHalfEdge]
  · simp only [h, ↓reduceIte]

/-- Extract the self-loop involution on `Fin d` at vertex `Fin.last n`. -/
private def loopInvOf {d n : ℕ} (g' : RegPairing d (n + 1)) : Equiv.Perm (Fin d) :=
  if hg' : IsPartialPairing g' then
    { toFun := loopInvFun g'
      invFun := loopInvFun g'
      left_inv := loopInvFun_invol hg'
      right_inv := loopInvFun_invol hg' }
  else 1

private def restrictOldFun {d n : ℕ} (g' : RegPairing d (n + 1)) (x : RegHalfEdge d n) :
    RegHalfEdge d n :=
  if h : (g' (castSuccHalfEdge x)).1 = Fin.last n then x
  else ⟨(g' (castSuccHalfEdge x)).1.castPred h, (g' (castSuccHalfEdge x)).2⟩

private lemma restrictOldFun_invol {d n : ℕ} {g' : RegPairing d (n + 1)} (hg' : IsPartialPairing g')
    (x : RegHalfEdge d n) : restrictOldFun g' (restrictOldFun g' x) = x := by
  unfold restrictOldFun
  by_cases h : (g' (castSuccHalfEdge x)).1 = Fin.last n
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    have heq : castSuccHalfEdge ⟨(g' (castSuccHalfEdge x)).1.castPred h,
        (g' (castSuccHalfEdge x)).2⟩ = g' (castSuccHalfEdge x) :=
      regHalfEdge_ext (Fin.castSucc_castPred _ h) rfl
    have hback : g' (castSuccHalfEdge ⟨(g' (castSuccHalfEdge x)).1.castPred h,
        (g' (castSuccHalfEdge x)).2⟩) = castSuccHalfEdge x := by
      rw [heq, hg']
    simp only [hback]
    simp only [castSuccHalfEdge, Fin.castSucc_ne_last, ↓reduceDIte]
    exact regHalfEdge_ext Fin.castPred_castSucc rfl

/-- Restrict a partial pairing `g'` on `n + 1` vertices to `[n]`, unmatching half-edges paired
with `Fin.last n`. -/
private def restrictOld {d n : ℕ} (g' : RegPairing d (n + 1)) : RegPairing d n :=
  if hg' : IsPartialPairing g' then
    { toFun := restrictOldFun g'
      invFun := restrictOldFun g'
      left_inv := restrictOldFun_invol hg'
      right_inv := restrictOldFun_invol hg' }
  else 1

private lemma loopInvOf_apply {d n : ℕ} {g' : RegPairing d (n + 1)} (hg' : IsPartialPairing g')
    (r : Fin d) : loopInvOf g' r = loopInvFun g' r := by
  simp [loopInvOf, hg']

private lemma restrictOld_apply {d n : ℕ} {g' : RegPairing d (n + 1)} (hg' : IsPartialPairing g')
    (x : RegHalfEdge d n) : restrictOld g' x = restrictOldFun g' x := by
  simp [restrictOld, hg']

private lemma loopInvOf_isPartialPairingJ {d n : ℕ} {g' : RegPairing d (n + 1)}
    (hg' : IsPartialPairing g') :
    IsPartialPairingJ (loopInvOf g') (loopCount g') ∧
      2 * loopCount g' = #(loopHalfEdges g') := by
  have hinv : IsPartialPairing (loopInvOf g') := fun r => by
    rw [loopInvOf_apply hg', loopInvOf_apply hg', loopInvFun_invol hg']
  have hfilt : (Finset.univ.filter fun r : Fin d => loopInvOf g' r ≠ r) = loopHalfEdges g' := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, loopInvOf_apply hg', loopInvFun,
      loopHalfEdges]
    by_cases h : (g' (newHalfEdge r)).1 = Fin.last n
    · simp only [h, ↓reduceIte, true_and]
      exact ⟨fun hne hEq => hne (by rw [hEq]; rfl), fun hne hEq => hne (regHalfEdge_ext h hEq)⟩
    · simp [h]
  have heven := two_mul_card_partialPairingEdges hinv
  rw [hfilt] at heven
  have h2 : 2 * loopCount g' = #(loopHalfEdges g') := by dsimp only [loopCount]; omega
  exact ⟨⟨hinv, by rw [hfilt, h2]⟩, h2⟩

private lemma validPairs_of_isPartialPairingJ {d n K : ℕ} {g' : RegPairing d (n + 1)}
    (hg' : IsPartialPairingJ g' K) :
    (loopCount g', extCount g') ∈ validPairs d ∧
      loopCount g' + extCount g' ≤ K ∧
      IsPartialPairingJ (restrictOld g') (K - loopCount g' - extCount g') := by
  have ⟨_, h2k⟩ := loopInvOf_isPartialPairingJ hg'.1
  have hdisj_le : Disjoint (loopHalfEdges g') (extHalfEdges g') :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
  have h2kl_le : 2 * loopCount g' + extCount g' ≤ d := by
    rw [h2k, extCount, ← Finset.card_union_of_disjoint hdisj_le]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  have hvalid : (loopCount g', extCount g') ∈ validPairs d :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, h2kl_le⟩
  have hro_inv : IsPartialPairing (restrictOld g') := fun x => by
    rw [restrictOld_apply hg'.1, restrictOld_apply hg'.1, restrictOldFun_invol hg'.1]
  let M := Finset.univ.filter fun p : RegHalfEdge d (n + 1) => g' p ≠ p
  let M_new := M.filter fun p => p.1 = Fin.last n
  let M_old := M.filter fun p => p.1 ≠ Fin.last n
  have hM_split : #M = #M_new + #M_old := by
    simpa [M_new, M_old] using (Finset.card_filter_add_card_filter_not (s := M)
      (p := fun p : RegHalfEdge d (n + 1) => p.1 = Fin.last n)).symm
  have hM_new : #M_new = 2 * loopCount g' + extCount g' := by
    have hbij : #M_new = #(loopHalfEdges g' ∪ extHalfEdges g') :=
      Finset.card_bij (fun p _ => p.2)
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hM, hlast⟩
          have hp_eq : p = newHalfEdge p.2 := regHalfEdge_ext hlast rfl
          have hne : g' (newHalfEdge p.2) ≠ newHalfEdge p.2 := by
            rw [← hp_eq]; exact (Finset.mem_filter.mp hM).2
          rw [Finset.mem_union]
          by_cases h : (g' (newHalfEdge p.2)).1 = Fin.last n
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hne⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (fun p1 hp1 p2 hp2 h => regHalfEdge_ext
          ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) h)
        (fun r hr => by
          refine ⟨newHalfEdge r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩, rfl⟩, rfl⟩
          rcases Finset.mem_union.mp hr with h1 | h2
          · exact (Finset.mem_filter.mp h1).2.2
          · exact fun hEq => (Finset.mem_filter.mp h2).2 (by rw [hEq]; rfl))
    rw [hbij, Finset.card_union_of_disjoint hdisj_le, ← h2k, extCount]
  let M_oe := M_old.filter fun p => (g' p).1 = Fin.last n
  let M_oo := M_old.filter fun p => (g' p).1 ≠ Fin.last n
  have hM_old_split : #M_old = #M_oe + #M_oo := by
    simpa [M_oe, M_oo] using (Finset.card_filter_add_card_filter_not (s := M_old)
      (p := fun p : RegHalfEdge d (n + 1) => (g' p).1 = Fin.last n)).symm
  have hM_oe : #M_oe = extCount g' := by
    unfold extCount
    exact Finset.card_bij (fun p _ => (g' p).2)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hp_old, hlast⟩
        have hgp : g' p = newHalfEdge (g' p).2 := regHalfEdge_ext hlast rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hgp, hg'.1]; exact (Finset.mem_filter.mp hp_old).2)
      (fun p1 hp1 p2 hp2 h => by
        have h1 : g' p1 = newHalfEdge (g' p1).2 := regHalfEdge_ext (Finset.mem_filter.mp hp1).2 rfl
        have h2 : g' p2 = newHalfEdge (g' p2).2 := regHalfEdge_ext (Finset.mem_filter.mp hp2).2 rfl
        exact g'.injective (by rw [h1, h2, h]))
      (fun r hr => by
        have hne_last : (g' (newHalfEdge r)).1 ≠ Fin.last n := (Finset.mem_filter.mp hr).2
        have hne_self : g' (g' (newHalfEdge r)) ≠ g' (newHalfEdge r) := by
          rw [hg'.1]; exact fun hEq => hne_last (by rw [← hEq]; rfl)
        exact ⟨g' (newHalfEdge r), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_self⟩, hne_last⟩,
            by rw [hg'.1]; rfl⟩, by rw [hg'.1]; rfl⟩)
  have hM_oo : #M_oo = #(Finset.univ.filter fun x : RegHalfEdge d n => restrictOld g' x ≠ x) := by
    symm
    refine Finset.card_bij (fun x _ => castSuccHalfEdge x) (fun x hx => ?_)
      (fun _ _ _ _ h => castSuccHalfEdge_injective h) (fun p hp => ?_)
    · have hne : restrictOld g' x ≠ x := (Finset.mem_filter.mp hx).2
      rw [restrictOld_apply hg'.1, restrictOldFun] at hne
      have hnl : (g' (castSuccHalfEdge x)).1 ≠ Fin.last n := fun h => by simp [h] at hne
      have hne_g : g' (castSuccHalfEdge x) ≠ castSuccHalfEdge x := fun hEq => by
        rw [hEq] at hne
        simp only [castSuccHalfEdge, Fin.castSucc_ne_last, ↓reduceDIte] at hne
        exact hne rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_g⟩, Fin.castSucc_ne_last x.1⟩, hnl⟩
    · rcases Finset.mem_filter.mp hp with ⟨hp_old, hgnl⟩
      rcases Finset.mem_filter.mp hp_old with ⟨hp_M, hpnl⟩
      let x : RegHalfEdge d n := ⟨p.1.castPred hpnl, p.2⟩
      have hx_eq : castSuccHalfEdge x = p := regHalfEdge_ext (Fin.castSucc_castPred p.1 hpnl) rfl
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx_eq⟩
      rw [restrictOld_apply hg'.1, restrictOldFun, hx_eq]
      simp only [hgnl, ↓reduceDIte]
      intro hEq
      have h1 : g' p = p := by
        calc g' p = castSuccHalfEdge ⟨(g' p).1.castPred hgnl, (g' p).2⟩ :=
              regHalfEdge_ext (Fin.castSucc_castPred _ hgnl).symm rfl
          _ = castSuccHalfEdge x := congrArg castSuccHalfEdge hEq
          _ = p := hx_eq
      exact (Finset.mem_filter.mp hp_M).2 h1
  have hM_card : #M = 2 * K := hg'.2
  refine ⟨hvalid, by omega, ⟨hro_inv, by omega⟩⟩

/-- Exact `l!`-to-1 fiber bijection for `attachNewVertex` over `(k, l)`-realizations of
`P_{n+1}(K)`. -/
private lemma attachNewVertex_fiber_card {d n K k l : ℕ} (hklK : k + l ≤ K) :
    let Dom := (partialPairingFinset (RegHalfEdge d n) (K - k - l)).sigma fun g =>
      newVertexConf d k l ×ˢ unmatchedTuples g l
    let Fib := (partialPairingFinset (RegHalfEdge d (n + 1)) K).filter fun g' =>
      loopCount g' = k ∧ extCount g' = l
    (∀ z ∈ Dom, attachNewVertex z.1 z.2.1.1 z.2.1.2 z.2.2 ∈ Fib) ∧
      ∀ g' ∈ Fib, #(Dom.filter fun z => attachNewVertex z.1 z.2.1.1 z.2.1.2 z.2.2 = g') =
        l.factorial := by
  intro Dom Fib
  have hspec : ∀ (g : RegPairing d n) (ρ : Equiv.Perm (Fin d)) (r : Fin l → Fin d)
      (e : Fin l → RegHalfEdge d n), IsPartialPairing g → IsPartialPairing ρ →
      Function.Injective r → (∀ i, ρ (r i) = r i) → (∀ i, g (e i) = e i) → Function.Injective e →
      (∀ i, attachNewVertex g ρ r e (castSuccHalfEdge (e i)) = newHalfEdge (r i)) ∧
        (∀ i, attachNewVertex g ρ r e (newHalfEdge (r i)) = castSuccHalfEdge (e i)) ∧
        (∀ x, (∀ i, x ≠ castSuccHalfEdge (e i)) → (∀ i, x ≠ newHalfEdge (r i)) →
          attachNewVertex g ρ r e x = extendWithLoop g ρ x) := by
    intro g ρ r e hg hρ hr_inj hr_fix he_fix he_inj
    have hgj : ∃ j, IsPartialPairingJ g j :=
      ⟨#(partialPairingEdges g), hg, (two_mul_card_partialPairingEdges hg).symm⟩
    have hρk : ∃ k', IsPartialPairingJ ρ k' :=
      ⟨#(partialPairingEdges ρ), hρ, (two_mul_card_partialPairingEdges hρ).symm⟩
    rcases hgj with ⟨j, hgj⟩; rcases hρk with ⟨k', hρk⟩
    have hs := insertEdges_spec (isPartialPairingJ_extendWithLoop hgj hρk).1
      (castSuccHalfEdge_injective.comp he_inj) (newHalfEdge_injective.comp hr_inj)
      (fun i u => castSuccHalfEdge_ne_newHalfEdge (e i) (r u))
      (fun i => by simp [he_fix i]) (fun i => by simp [hr_fix i])
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩
  have hmaps : ∀ z ∈ Dom, attachNewVertex z.1 z.2.1.1 z.2.1.2 z.2.2 ∈ Fib := by
    intro ⟨g, ⟨ρ, r⟩, e⟩ hz
    rcases Finset.mem_sigma.mp hz with ⟨hg_mem, hce_mem⟩
    rcases Finset.mem_product.mp hce_mem with ⟨hc_mem, he_mem⟩
    have hg := mem_partialPairingFinset.mp hg_mem
    obtain ⟨hρ, hr_inj, hr_fix⟩ := (Finset.mem_filter.mp hc_mem).2
    obtain ⟨he_fix, he_inj⟩ := mem_unmatchedTuples.mp he_mem
    obtain ⟨_, hright, hne⟩ := hspec g ρ r e hg.1 hρ.1 hr_inj hr_fix he_fix he_inj
    have hg'J : IsPartialPairingJ (attachNewVertex g ρ r e) K := by
      have h := isPartialPairingJ_insertEdges (isPartialPairingJ_extendWithLoop hg hρ)
        (castSuccHalfEdge_injective.comp he_inj) (newHalfEdge_injective.comp hr_inj)
        (fun i u => castSuccHalfEdge_ne_newHalfEdge (e i) (r u))
        (fun i => by simp [he_fix i]) (fun i => by simp [hr_fix i])
      rwa [show K - k - l + k + l = K by omega] at h
    have hext_eq : extHalfEdges (attachNewVertex g ρ r e) = Finset.univ.image r := by
      ext s
      simp only [extHalfEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hnl
        by_contra hnr
        push Not at hnr
        have happ : attachNewVertex g ρ r e (newHalfEdge s) = newHalfEdge (ρ s) :=
          (hne (newHalfEdge s) (fun i => (castSuccHalfEdge_ne_newHalfEdge (e i) s).symm)
            (fun i h => hnr i (newHalfEdge_injective h.symm))).trans (extendWithLoop_new g ρ s)
        exact hnl (by rw [happ]; rfl)
      · rintro ⟨i, rfl⟩
        rw [hright i]; exact Fin.castSucc_ne_last (e i).1
    have hloop_eq : loopHalfEdges (attachNewVertex g ρ r e) =
        Finset.univ.filter fun s : Fin d => ρ s ≠ s := by
      ext s
      simp only [loopHalfEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hmem : ∃ i : Fin l, r i = s
      · rcases hmem with ⟨i, rfl⟩
        rw [hright i, hr_fix i]
        simp [castSuccHalfEdge, Fin.castSucc_ne_last]
      · push Not at hmem
        have happ : attachNewVertex g ρ r e (newHalfEdge s) = newHalfEdge (ρ s) :=
          (hne (newHalfEdge s) (fun i => (castSuccHalfEdge_ne_newHalfEdge (e i) s).symm)
            (fun i h => hmem i (newHalfEdge_injective h.symm))).trans (extendWithLoop_new g ρ s)
        rw [happ, ne_eq, newHalfEdge_injective.eq_iff]
        simp [newHalfEdge]
    refine Finset.mem_filter.mpr ⟨mem_partialPairingFinset.mpr hg'J, ?_, ?_⟩
    · simp only [loopCount, hloop_eq, hρ.2]; omega
    · simp only [extCount, hext_eq, Finset.card_image_of_injective _ hr_inj, Finset.card_univ,
        Fintype.card_fin]
  refine ⟨hmaps, fun g' hg' => ?_⟩
  rcases Finset.mem_filter.mp hg' with ⟨hg'K_mem, hk_eq, hl_eq⟩
  have hg'K := mem_partialPairingFinset.mp hg'K_mem
  have ⟨hloopJ, _⟩ := loopInvOf_isPartialPairingJ hg'K.1
  have ⟨_, _, hroJ⟩ := validPairs_of_isPartialPairingJ hg'K
  rw [hk_eq] at hloopJ hroJ
  rw [hl_eq] at hroJ
  let R := injTuples (extHalfEdges g') l
  have hR_card : #R = l.factorial := by
    rw [card_injTuples, show #(extHalfEdges g') = l from hl_eq, Nat.descFactorial_self]
  rw [← hR_card]
  refine Finset.card_bij (fun z _ => z.2.1.2) (fun z hz => ?_) (fun z1 hz1 z2 hz2 hr_eq => ?_)
    (fun r hr => ?_)
  · rcases Finset.mem_filter.mp hz with ⟨hzDom, hEq⟩
    rcases Finset.mem_sigma.mp hzDom with ⟨hg_mem, hce⟩
    rcases Finset.mem_product.mp hce with ⟨hc, he⟩
    obtain ⟨hρ, hr_inj, hr_fix⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨he_fix, he_inj⟩ := mem_unmatchedTuples.mp he
    obtain ⟨_, hright, _⟩ := hspec z.1 z.2.1.1 z.2.1.2 z.2.2
      (mem_partialPairingFinset.mp hg_mem).1 hρ.1 hr_inj hr_fix he_fix he_inj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_, hr_inj⟩
    have happ : g' (newHalfEdge (z.2.1.2 i)) = castSuccHalfEdge (z.2.2 i) := by
      rw [← hEq]; exact hright i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [happ]; exact Fin.castSucc_ne_last _⟩
  · have huniq : ∀ z ∈ Dom.filter (fun z => attachNewVertex z.1 z.2.1.1 z.2.1.2 z.2.2 = g'),
        z.1 = restrictOld g' ∧ z.2.1.1 = loopInvOf g' ∧
          ∀ i, castSuccHalfEdge (z.2.2 i) = g' (newHalfEdge (z.2.1.2 i)) := by
      rintro ⟨g, ⟨ρ, r⟩, e⟩ hz
      rcases Finset.mem_filter.mp hz with ⟨hzDom, hEq⟩
      rcases Finset.mem_sigma.mp hzDom with ⟨hg_mem, hce⟩
      rcases Finset.mem_product.mp hce with ⟨hc, he⟩
      obtain ⟨hρ, hr_inj, hr_fix⟩ := (Finset.mem_filter.mp hc).2
      obtain ⟨he_fix, he_inj⟩ := mem_unmatchedTuples.mp he
      obtain ⟨hleft, hright, hne⟩ := hspec g ρ r e (mem_partialPairingFinset.mp hg_mem).1 hρ.1
        hr_inj hr_fix he_fix he_inj
      have he_eq : ∀ i, castSuccHalfEdge (e i) = g' (newHalfEdge (r i)) := fun i => by
        rw [← hEq]; exact (hright i).symm
      have hg_eq : g = restrictOld g' := Equiv.ext fun x => by
        rw [restrictOld_apply hg'K.1, restrictOldFun]
        by_cases hx : ∃ i : Fin l, e i = x
        · rcases hx with ⟨i, rfl⟩
          have happ : g' (castSuccHalfEdge (e i)) = newHalfEdge (r i) := by
            rw [← hEq]; exact hleft i
          simp [happ, newHalfEdge, he_fix i]
        · push Not at hx
          have happ : g' (castSuccHalfEdge x) = castSuccHalfEdge (g x) := by
            rw [← hEq]
            exact (hne (castSuccHalfEdge x) (fun i h => hx i (castSuccHalfEdge_injective h.symm))
              (fun i => castSuccHalfEdge_ne_newHalfEdge x (r i))).trans
              (extendWithLoop_castSucc g ρ x)
          simp only [happ]
          simp only [castSuccHalfEdge, Fin.castSucc_ne_last, ↓reduceDIte]
          exact regHalfEdge_ext Fin.castPred_castSucc.symm rfl
      have hρ_eq : ρ = loopInvOf g' := Equiv.ext fun s => by
        rw [loopInvOf_apply hg'K.1, loopInvFun]
        by_cases hs : ∃ i : Fin l, r i = s
        · rcases hs with ⟨i, rfl⟩
          rw [← he_eq i]; simp [castSuccHalfEdge, Fin.castSucc_ne_last, hr_fix i]
        · push Not at hs
          have happ : g' (newHalfEdge s) = newHalfEdge (ρ s) := by
            rw [← hEq]
            exact (hne (newHalfEdge s) (fun i => (castSuccHalfEdge_ne_newHalfEdge (e i) s).symm)
              (fun i h => hs i (newHalfEdge_injective h.symm))).trans (extendWithLoop_new g ρ s)
          rw [happ]; simp [newHalfEdge]
      exact ⟨hg_eq, hρ_eq, he_eq⟩
    obtain ⟨hg1, hρ1, he1⟩ := huniq z1 hz1
    obtain ⟨hg2, hρ2, he2⟩ := huniq z2 hz2
    rcases z1 with ⟨g1, ⟨ρ1, r1⟩, e1⟩; rcases z2 with ⟨g2, ⟨ρ2, r2⟩, e2⟩
    dsimp only at hr_eq hg1 hρ1 he1 hg2 hρ2 he2
    subst hr_eq
    have he_eq : e1 = e2 := funext fun i =>
      castSuccHalfEdge_injective ((he1 i).trans (he2 i).symm)
    rw [hg1, ← hg2, hρ1, ← hρ2, he_eq]
  · obtain ⟨hr_mem, hr_inj⟩ := (Finset.mem_filter.mp hr).2
    have hr_nl : ∀ i, (g' (newHalfEdge (r i))).1 ≠ Fin.last n := fun i =>
      (Finset.mem_filter.mp (hr_mem i)).2
    let e : Fin l → RegHalfEdge d n := fun i =>
      ⟨(g' (newHalfEdge (r i))).1.castPred (hr_nl i), (g' (newHalfEdge (r i))).2⟩
    have he_cast : ∀ i, castSuccHalfEdge (e i) = g' (newHalfEdge (r i)) := fun i =>
      regHalfEdge_ext (Fin.castSucc_castPred _ (hr_nl i)) rfl
    have he_inj : Function.Injective e := fun i u h => by
      have h1 : g' (newHalfEdge (r i)) = g' (newHalfEdge (r u)) := by
        rw [← he_cast i, ← he_cast u, h]
      exact hr_inj (newHalfEdge_injective (g'.injective h1))
    have he_fix : ∀ i, restrictOld g' (e i) = e i := fun i => by
      rw [restrictOld_apply hg'K.1, restrictOldFun, he_cast i, hg'K.1]
      simp [newHalfEdge]
    have hr_fix : ∀ i, loopInvOf g' (r i) = r i := fun i => by
      rw [loopInvOf_apply hg'K.1, loopInvFun]; simp [hr_nl i]
    have hc_mem : (loopInvOf g', r) ∈ newVertexConf d k l :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloopJ, hr_inj, hr_fix⟩
    have he_mem : e ∈ unmatchedTuples (restrictOld g') l :=
      mem_unmatchedTuples.mpr ⟨he_fix, he_inj⟩
    have hz_dom : (⟨restrictOld g', ((loopInvOf g', r), e)⟩ :
        Σ _ : RegPairing d n, (Equiv.Perm (Fin d) × (Fin l → Fin d)) ×
          (Fin l → RegHalfEdge d n)) ∈ Dom :=
      Finset.mem_sigma.mpr ⟨mem_partialPairingFinset.mpr hroJ,
        Finset.mem_product.mpr ⟨hc_mem, he_mem⟩⟩
    obtain ⟨hleft, hright, hne⟩ := hspec (restrictOld g') (loopInvOf g') r e hroJ.1 hloopJ.1
      hr_inj hr_fix he_fix he_inj
    have hattach : attachNewVertex (restrictOld g') (loopInvOf g') r e = g' := Equiv.ext fun p => by
      rcases p with ⟨v, s⟩
      by_cases hlast : v = Fin.last n
      · subst hlast
        change attachNewVertex (restrictOld g') (loopInvOf g') r e (newHalfEdge s) =
          g' (newHalfEdge s)
        by_cases hmem : ∃ i : Fin l, r i = s
        · rcases hmem with ⟨i, rfl⟩
          rw [hright i, he_cast i]
        · push Not at hmem
          have hnot_ext : s ∉ extHalfEdges g' := fun hs => by
            have himg : Finset.univ.image r = extHalfEdges g' := Finset.eq_of_subset_of_card_le
              (fun t ht => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht; exact hr_mem i)
              (by rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin,
                show #(extHalfEdges g') = l from hl_eq])
            rw [← himg] at hs
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
            exact hmem i hi
          have hgl : (g' (newHalfEdge s)).1 = Fin.last n := by
            by_contra hne_l; exact hnot_ext (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_l⟩)
          rw [hne (newHalfEdge s) (fun i => (castSuccHalfEdge_ne_newHalfEdge (e i) s).symm)
            (fun i h => hmem i (newHalfEdge_injective h.symm)), extendWithLoop_new,
            loopInvOf_apply hg'K.1, loopInvFun]
          simp only [hgl, ↓reduceIte]
          exact regHalfEdge_ext hgl.symm rfl
      · let x : RegHalfEdge d n := ⟨v.castPred hlast, s⟩
        have hp_eq : (⟨v, s⟩ : RegHalfEdge d (n + 1)) = castSuccHalfEdge x :=
          regHalfEdge_ext (Fin.castSucc_castPred v hlast).symm rfl
        rw [hp_eq]
        by_cases hmem : ∃ i : Fin l, e i = x
        · rcases hmem with ⟨i, hi⟩
          rw [← hi, hleft i, he_cast i, hg'K.1]
        · push Not at hmem
          have hgnl : (g' (castSuccHalfEdge x)).1 ≠ Fin.last n := fun hgl => by
            let t : Fin d := (g' (castSuccHalfEdge x)).2
            have ht_eq : g' (castSuccHalfEdge x) = newHalfEdge t := regHalfEdge_ext hgl rfl
            have ht_ext : t ∈ extHalfEdges g' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← ht_eq, hg'K.1]; exact Fin.castSucc_ne_last x.1⟩
            have himg : Finset.univ.image r = extHalfEdges g' := Finset.eq_of_subset_of_card_le
              (fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hr_mem i)
              (by rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin,
                show #(extHalfEdges g') = l from hl_eq])
            rw [← himg] at ht_ext
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht_ext
            have hei : castSuccHalfEdge (e i) = castSuccHalfEdge x := by
              rw [he_cast i, hi, ← ht_eq, hg'K.1]
            exact hmem i (castSuccHalfEdge_injective hei)
          rw [hne (castSuccHalfEdge x) (fun i h => hmem i (castSuccHalfEdge_injective h.symm))
            (fun i => castSuccHalfEdge_ne_newHalfEdge x (r i)), extendWithLoop_castSucc,
            restrictOld_apply hg'K.1, restrictOldFun]
          simp only [hgnl, ↓reduceDIte]
          exact regHalfEdge_ext (Fin.castSucc_castPred _ hgnl) rfl
    exact ⟨⟨restrictOld g', ((loopInvOf g', r), e)⟩,
      Finset.mem_filter.mpr ⟨hz_dom, hattach⟩, rfl⟩

/-- Unplanted probability `q_{(k, l)} = Pr_{CM_{n+1,d,K}}[K_loop = k, L_ext = l]`. -/
@[expose] noncomputable def vertexPairProb (d n K k l : ℕ) : ℝ :=
  (#((partialPairingFinset (RegHalfEdge d (n + 1)) K).filter
      fun g' => loopCount g' = k ∧ extCount g' = l) : ℝ) /
    (#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ)

/-- Exact factorial cardinality of `partialPairingFinset (RegHalfEdge d n) j`. -/
theorem card_partialPairingFinset_mul_eq (d n j : ℕ) (hj : 2 * j ≤ d * n) :
    #(partialPairingFinset (RegHalfEdge d n) j) *
      (2 ^ j * j.factorial * (d * n - 2 * j).factorial) = (d * n).factorial := by
  induction j with
  | zero =>
    have h0 : partialPairingFinset (RegHalfEdge d n) 0 = {1} := by
      ext g; simp only [mem_partialPairingFinset, Finset.mem_singleton, IsPartialPairingJ,
        mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
        not_not]
      exact ⟨fun h => Equiv.ext h.2, fun h => by rw [h]; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
    simp [h0]
  | succ j ih =>
    have hstep := card_partialPairingFinset_succ d n j
    have hsub1 : (d * n - 2 * j) * ((d * n - 2 * j - 1) * (d * n - 2 * (j + 1)).factorial) =
        (d * n - 2 * j).factorial := by
      have h1 : d * n - 2 * j = (d * n - 2 * j - 1) + 1 := by omega
      have h2 : d * n - 2 * j - 1 = (d * n - 2 * (j + 1)) + 1 := by omega
      conv_rhs => rw [h1, Nat.factorial_succ, ← h1]
      congr 1
      conv_rhs => rw [h2, Nat.factorial_succ, ← h2]
    calc #(partialPairingFinset (RegHalfEdge d n) (j + 1)) *
            (2 ^ (j + 1) * (j + 1).factorial * (d * n - 2 * (j + 1)).factorial)
        = (#(partialPairingFinset (RegHalfEdge d n) (j + 1)) * (2 * (j + 1))) *
            (2 ^ j * j.factorial * (d * n - 2 * (j + 1)).factorial) := by
          rw [pow_succ, Nat.factorial_succ]; ring
      _ = (#(partialPairingFinset (RegHalfEdge d n) j) *
            ((d * n - 2 * j) * (d * n - 2 * j - 1))) *
            (2 ^ j * j.factorial * (d * n - 2 * (j + 1)).factorial) := by rw [hstep]
      _ = #(partialPairingFinset (RegHalfEdge d n) j) *
            (2 ^ j * j.factorial *
              ((d * n - 2 * j) * ((d * n - 2 * j - 1) * (d * n - 2 * (j + 1)).factorial))) := by
          ring
      _ = #(partialPairingFinset (RegHalfEdge d n) j) *
            (2 ^ j * j.factorial * (d * n - 2 * j).factorial) := by rw [hsub1]
      _ = (d * n).factorial := ih (by omega)

/-- Nonemptiness of `partialPairingFinset (RegHalfEdge d n) j` whenever `2 j ≤ d n`. -/
theorem card_partialPairingFinset_pos (d n j : ℕ) (hj : 2 * j ≤ d * n) :
    0 < #(partialPairingFinset (RegHalfEdge d n) j) := by
  have h := card_partialPairingFinset_mul_eq d n j hj
  by_contra h0
  push Not at h0
  rw [Nat.le_zero.mp h0, zero_mul] at h
  exact (Nat.factorial_pos (d * n)).ne' h.symm

/-- Exact cardinality of `newVertexConf d k l`. -/
theorem card_newVertexConf_eq (d k l : ℕ) (hkl : 2 * k + l ≤ d) :
    #(newVertexConf d k l) =
      #(partialPairingFinset (Fin d) k) * Nat.descFactorial (d - 2 * k) l := by
  let S := (partialPairingFinset (Fin d) k).sigma fun ρ =>
    injTuples (Finset.univ.filter fun r : Fin d => ρ r = r) l
  have hbij : #(newVertexConf d k l) = #S := Finset.card_bij
    (fun c _ => ⟨c.1, c.2⟩)
    (fun c hc => by
      obtain ⟨hρ, hr_inj, hr_fix⟩ := (Finset.mem_filter.mp hc).2
      exact Finset.mem_sigma.mpr ⟨mem_partialPairingFinset.mpr hρ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_fix i⟩, hr_inj⟩⟩)
    (fun c1 _ c2 _ h => by
      rcases c1 with ⟨ρ1, r1⟩; rcases c2 with ⟨ρ2, r2⟩
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.1 h.2)
    (fun ⟨ρ, r⟩ h => by
      rcases Finset.mem_sigma.mp h with ⟨hρ, hr⟩
      obtain ⟨hr_mem, hr_inj⟩ := (Finset.mem_filter.mp hr).2
      exact ⟨(ρ, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_partialPairingFinset.mp hρ,
        hr_inj, fun i => (Finset.mem_filter.mp (hr_mem i)).2⟩, rfl⟩)
  rw [hbij, Finset.card_sigma]
  have heach : ∀ ρ ∈ partialPairingFinset (Fin d) k,
      #(injTuples (Finset.univ.filter fun r : Fin d => ρ r = r) l) =
        Nat.descFactorial (d - 2 * k) l := fun ρ hρ => by
    rw [card_injTuples]
    have hρJ := mem_partialPairingFinset.mp hρ
    have hcard : #(Finset.univ.filter fun r : Fin d => ρ r = r) = d - 2 * k := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := fun r => ρ r = r)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      have hne : #(Finset.univ.filter fun r : Fin d => ¬ ρ r = r) = 2 * k := hρJ.2
      omega
    rw [hcard]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]

/-- Loop-free specialization `#(newVertexConf d 0 l) = d.descFactorial l`. -/
theorem card_newVertexConf_zero (d l : ℕ) (hl : l ≤ d) :
    #(newVertexConf d 0 l) = Nat.descFactorial d l := by
  rw [card_newVertexConf_eq d 0 l (by omega)]
  have h0 : partialPairingFinset (Fin d) 0 = {1} := by
    ext ρ; simp only [mem_partialPairingFinset, Finset.mem_singleton, IsPartialPairingJ,
      mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
      not_not]
    exact ⟨fun h => Equiv.ext h.2, fun h => by rw [h]; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
  simp [h0]

/-- Exact fiber-size identity for `(k, l)`-realizations of `P_{n+1}(K)`. -/
theorem card_fiber_mul_factorial {d n K k l : ℕ} (hklK : k + l ≤ K) :
    #((partialPairingFinset (RegHalfEdge d (n + 1)) K).filter
        fun g' => loopCount g' = k ∧ extCount g' = l) * l.factorial =
      #(partialPairingFinset (RegHalfEdge d n) (K - k - l)) *
        #(newVertexConf d k l) * Nat.descFactorial (d * n - 2 * (K - k - l)) l := by
  obtain ⟨hmaps, hfib⟩ := attachNewVertex_fiber_card (d := d) (n := n) hklK
  set Dom := (partialPairingFinset (RegHalfEdge d n) (K - k - l)).sigma fun g =>
    newVertexConf d k l ×ˢ unmatchedTuples g l
  set Fib := (partialPairingFinset (RegHalfEdge d (n + 1)) K).filter fun g' =>
    loopCount g' = k ∧ extCount g' = l
  have hdom_card : #Dom = #(partialPairingFinset (RegHalfEdge d n) (K - k - l)) *
      #(newVertexConf d k l) * Nat.descFactorial (d * n - 2 * (K - k - l)) l := by
    rw [Finset.card_sigma]
    have heach : ∀ g ∈ partialPairingFinset (RegHalfEdge d n) (K - k - l),
        #(newVertexConf d k l ×ˢ unmatchedTuples g l) =
          #(newVertexConf d k l) * Nat.descFactorial (d * n - 2 * (K - k - l)) l := fun g hg => by
      rw [Finset.card_product, card_unmatchedTuples,
        card_unmatchedHalfEdges (mem_partialPairingFinset.mp hg)]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_assoc]
  have hcnt := Finset.card_eq_sum_card_fiberwise
    (f := fun z : (Σ _ : RegPairing d n, (Equiv.Perm (Fin d) × (Fin l → Fin d)) ×
      (Fin l → RegHalfEdge d n)) => attachNewVertex z.1 z.2.1.1 z.2.1.2 z.2.2)
    (s := Dom) (t := Fib) (fun z hz => hmaps z hz)
  rw [Finset.sum_congr rfl (fun g' hg' => hfib g' hg'), Finset.sum_const, smul_eq_mul] at hcnt
  rw [← hcnt, hdom_card]

/-- Equivalence `RegHalfEdge d 1 ≃ Fin d` for computing `#(partialPairingFinset (Fin d) k)`. -/
theorem card_partialPairingFinset_fin_eq (d k : ℕ) :
    #(partialPairingFinset (Fin d) k) = #(partialPairingFinset (RegHalfEdge d 1) k) := by
  let e1 : RegHalfEdge d 1 ≃ Fin d :=
    { toFun := Sigma.snd, invFun := fun r => ⟨0, r⟩,
      left_inv := fun ⟨v, r⟩ => regHalfEdge_ext (Fin.eq_zero v).symm rfl,
      right_inv := fun _ => rfl }
  symm
  exact Finset.card_bij (fun g _ => e1.permCongr g)
    (fun g hg => mem_partialPairingFinset.mpr
      ((isPartialPairingJ_permCongr_iff e1 g k).mpr (mem_partialPairingFinset.mp hg)))
    (fun _ _ _ _ h => e1.permCongr.injective h)
    (fun ρ hρ => ⟨e1.symm.permCongr ρ,
      mem_partialPairingFinset.mpr ((isPartialPairingJ_permCongr_iff e1.symm ρ k).mpr
        (mem_partialPairingFinset.mp hρ)),
      Equiv.ext fun r => by simp [e1]⟩)

/-- **Exact vertex-addition decomposition of `cmPartialMeasure d (n + 1) K`**: for `d ≤ K` and
`2 K ≤ d n`, any observable `F` averaged over `CM_{n+1,d,K}` decomposes over `(k, l) ∈ validPairs d`
via `vertexPairProb` and `attachNewVertex`. -/
theorem cmPartialMeasure_vertex_decomp {d n K : ℕ} (hKd : d ≤ K) (hK2 : 2 * K ≤ d * n)
    (F : RegPairing d (n + 1) → ℝ) :
    ∫ g', F g' ∂cmPartialMeasure d (n + 1) K =
      ∑ b ∈ validPairs d, vertexPairProb d n K b.1 b.2 *
        ∫ g, ((#(newVertexConf d b.1 b.2) : ℝ)⁻¹ * ∑ c ∈ newVertexConf d b.1 b.2,
          (#(unmatchedTuples g b.2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g b.2,
            F (attachNewVertex g c.1 c.2 e))
          ∂cmPartialMeasure d n (K - b.1 - b.2) := by
  have hPK_pos : (0 : ℝ) < (#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ) :=
    Nat.cast_pos.mpr (card_partialPairingFinset_pos d (n + 1) K (by nlinarith))
  have hLHS : ∫ g', F g' ∂cmPartialMeasure d (n + 1) K =
      (#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ)⁻¹ *
        ∑ g' ∈ partialPairingFinset (RegHalfEdge d (n + 1)) K, F g' := by
    rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
    have hsub := Finset.sum_subset
      (f := fun g' => (cmPartialMeasure d (n + 1) K).real {g'} • F g')
      (Finset.subset_univ (partialPairingFinset (RegHalfEdge d (n + 1)) K))
      (fun g' _ hnot => by
        rw [smul_eq_mul, cmPartialMeasure, Measure.real,
          Finset.uniformOn_coe_finset_apply_singleton]
        simp [hnot])
    rw [← hsub]
    refine Finset.sum_congr rfl fun g' hg' => ?_
    rw [smul_eq_mul, cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
    simp [hg']
  rw [hLHS]
  have hpart : ∑ g' ∈ partialPairingFinset (RegHalfEdge d (n + 1)) K, F g' =
      ∑ b ∈ validPairs d, ∑ g' ∈ (partialPairingFinset (RegHalfEdge d (n + 1)) K).filter
        (fun g' => loopCount g' = b.1 ∧ extCount g' = b.2), F g' := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun g' => (loopCount g', extCount g'))
      (t := validPairs d) (fun g' hg' =>
        (validPairs_of_isPartialPairingJ (mem_partialPairingFinset.mp hg')).1)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr (by ext g'; simp [Prod.ext_iff])
      fun _ _ => rfl
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨k, l⟩ hb => ?_
  have h2kl : 2 * k + l ≤ d := (Finset.mem_filter.mp hb).2
  have hklK : k + l ≤ K := by omega
  let Fib := (partialPairingFinset (RegHalfEdge d (n + 1)) K).filter
    fun g' => loopCount g' = k ∧ extCount g' = l
  let Dom := (partialPairingFinset (RegHalfEdge d n) (K - k - l)).sigma fun g =>
    newVertexConf d k l ×ˢ unmatchedTuples g l
  obtain ⟨hmaps, hfib⟩ := attachNewVertex_fiber_card (d := d) (n := n) (K := K) hklK
  have hsum_fib : (l.factorial : ℝ) * ∑ g' ∈ Fib, F g' =
      ∑ g ∈ partialPairingFinset (RegHalfEdge d n) (K - k - l),
        ∑ c ∈ newVertexConf d k l, ∑ e ∈ unmatchedTuples g l,
          F (attachNewVertex g c.1 c.2 e) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Dom) (t := Fib)
      (g := fun z => attachNewVertex z.1 z.2.1.1 z.2.1.2 z.2.2) hmaps
      (f := fun z => F (attachNewVertex z.1 z.2.1.1 z.2.1.2 z.2.2))
    have hL : ∑ g' ∈ Fib,
        ∑ z ∈ Dom.filter (fun z => attachNewVertex z.1 z.2.1.1 z.2.1.2 z.2.2 = g'),
        F (attachNewVertex z.1 z.2.1.1 z.2.1.2 z.2.2) = (l.factorial : ℝ) * ∑ g' ∈ Fib, F g' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g' hg' => ?_
      rw [Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2],
        Finset.sum_const, nsmul_eq_mul, hfib g' hg']
    rw [← hL, h1]
    simp only [Dom, Finset.sum_sigma, Finset.sum_product]
  have hPn_pos : (0 : ℝ) < (#(partialPairingFinset (RegHalfEdge d n) (K - k - l)) : ℝ) :=
    Nat.cast_pos.mpr (card_partialPairingFinset_pos d n (K - k - l) (by omega))
  have hU_pos : (0 : ℝ) < (Nat.descFactorial (d * n - 2 * (K - k - l)) l : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hnc_pos : (0 : ℝ) < (#(newVertexConf d k l) : ℝ) := by
    rw [card_newVertexConf_eq d k l h2kl, card_partialPairingFinset_fin_eq]
    have h1 : 0 < #(partialPairingFinset (RegHalfEdge d 1) k) :=
      card_partialPairingFinset_pos d 1 k (by omega)
    have h2 : 0 < Nat.descFactorial (d - 2 * k) l := Nat.descFactorial_pos.mpr (by omega)
    exact Nat.cast_pos.mpr (Nat.mul_pos h1 h2)
  have hcard_eq : (#Fib : ℝ) * (l.factorial : ℝ) =
      (#(partialPairingFinset (RegHalfEdge d n) (K - k - l)) : ℝ) *
        (#(newVertexConf d k l) : ℝ) *
        (Nat.descFactorial (d * n - 2 * (K - k - l)) l : ℝ) := by
    exact_mod_cast card_fiber_mul_factorial (d := d) (n := n) (K := K) (k := k) (l := l) hklK
  have hRHS : ∫ g, ((#(newVertexConf d k l) : ℝ)⁻¹ * ∑ c ∈ newVertexConf d k l,
        (#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
          F (attachNewVertex g c.1 c.2 e))
        ∂cmPartialMeasure d n (K - k - l) =
      (#(partialPairingFinset (RegHalfEdge d n) (K - k - l)) : ℝ)⁻¹ *
        (#(newVertexConf d k l) : ℝ)⁻¹ *
        (Nat.descFactorial (d * n - 2 * (K - k - l)) l : ℝ)⁻¹ *
        ∑ g ∈ partialPairingFinset (RegHalfEdge d n) (K - k - l),
          ∑ c ∈ newVertexConf d k l, ∑ e ∈ unmatchedTuples g l,
            F (attachNewVertex g c.1 c.2 e) := by
    rw [integral_fintype Integrable.of_finite]
    have hsub := Finset.sum_subset
      (f := fun g => (cmPartialMeasure d n (K - k - l)).real {g} •
        ((#(newVertexConf d k l) : ℝ)⁻¹ * ∑ c ∈ newVertexConf d k l,
          (#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
            F (attachNewVertex g c.1 c.2 e)))
      (Finset.subset_univ (partialPairingFinset (RegHalfEdge d n) (K - k - l)))
      (fun g _ hnot => by
        rw [smul_eq_mul, cmPartialMeasure, Measure.real,
          Finset.uniformOn_coe_finset_apply_singleton]
        simp [hnot])
    rw [← hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [smul_eq_mul, cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
    simp only [hg, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have huc : #(unmatchedTuples g l) = Nat.descFactorial (d * n - 2 * (K - k - l)) l := by
      rw [card_unmatchedTuples, card_unmatchedHalfEdges (mem_partialPairingFinset.mp hg)]
    simp_rw [huc, ← Finset.mul_sum]
    ring
  rw [hRHS, vertexPairProb]
  change (#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ)⁻¹ * ∑ g' ∈ Fib, F g' =
    (#Fib : ℝ) / (#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ) * _
  rw [← hsum_fib]
  have hden_ne : (#(partialPairingFinset (RegHalfEdge d n) (K - k - l)) : ℝ) *
      (#(newVertexConf d k l) : ℝ) *
      (Nat.descFactorial (d * n - 2 * (K - k - l)) l : ℝ) ≠ 0 := by positivity
  have hrat : (#Fib : ℝ) *
      ((#(partialPairingFinset (RegHalfEdge d n) (K - k - l)) : ℝ)⁻¹ *
        (#(newVertexConf d k l) : ℝ)⁻¹ *
        (Nat.descFactorial (d * n - 2 * (K - k - l)) l : ℝ)⁻¹) * (l.factorial : ℝ) = 1 := by
    have h1 : (#Fib : ℝ) * (l.factorial : ℝ) /
        ((#(partialPairingFinset (RegHalfEdge d n) (K - k - l)) : ℝ) *
          (#(newVertexConf d k l) : ℝ) *
          (Nat.descFactorial (d * n - 2 * (K - k - l)) l : ℝ)) = 1 := by
      rw [hcard_eq, div_self hden_ne]
    field_simp [hPn_pos.ne', hnc_pos.ne', hU_pos.ne'] at h1 ⊢
    linarith
  calc (#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ)⁻¹ * ∑ g' ∈ Fib, F g'
      = (#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ)⁻¹ *
          ((#Fib : ℝ) * ((#(partialPairingFinset (RegHalfEdge d n) (K - k - l)) : ℝ)⁻¹ *
            (#(newVertexConf d k l) : ℝ)⁻¹ *
            (Nat.descFactorial (d * n - 2 * (K - k - l)) l : ℝ)⁻¹) * (l.factorial : ℝ)) *
          ∑ g' ∈ Fib, F g' := by rw [hrat, mul_one]
    _ = (#Fib : ℝ) / (#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ) *
          ((#(partialPairingFinset (RegHalfEdge d n) (K - k - l)) : ℝ)⁻¹ *
            (#(newVertexConf d k l) : ℝ)⁻¹ *
            (Nat.descFactorial (d * n - 2 * (K - k - l)) l : ℝ)⁻¹ *
            ((l.factorial : ℝ) * ∑ g' ∈ Fib, F g')) := by ring

end NewVertexCoupling

end Papers.arxiv_2610_40510
