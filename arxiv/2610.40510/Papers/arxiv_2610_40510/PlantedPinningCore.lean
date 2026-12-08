module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels

import Mathlib.Data.Fintype.Perm
import TauCeti.Probability.Moments.Azuma

/-!
# Partial-Pairing Profiles, Sub-Gaussian MGF Calculus, and Canonical Factor Slots

Core combinatorial and probabilistic infrastructure for Appendix E.1–E.2 of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

1. Partial pairings (`IsPartialPairing`, `partialPairingEdges`), integer/normalized profiles
   (`IntProfile`, `PairingProfile`, `profileFiber`, `intProfileOf_permCongr`), and edit distance
   (`edgeMult`, `edgeSymDiff`, `hammingDist`, `editDist`, `IsEditLipschitz`).
2. Unified finite sub-Gaussian MGF calculus (`mgf_oscillation_le`, `mgf_weighted_prod_of_slice`,
   `chernoff_abs_le_of_mgf`, `mgf_perm_uniform_le`, `mgf_pi_perm_uniform_le`, `mgf_pi_bool_le`).
3. Canonical factor-slot realization (`FactorSlot`, `factorSlots`, `exists_slot_equiv`,
   `exists_typePreserving_conj`, `edgeSymDiff_permCongr_invol_le`, `intProfileOf_eCount_diag_even`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Partial pairings, profiles, and edit distance -/

section PartialPairingsAndProfiles

/-- Constant-fiber averaging identity on finite sets. -/
theorem avg_comp_of_const_fiber {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → β} {c : ℕ} (hc : 0 < c)
    (hmaps : ∀ x ∈ s, f x ∈ t) (hfib : ∀ y ∈ t, #(s.filter fun x => f x = y) = c)
    (F : β → ℝ) :
    (#s : ℝ)⁻¹ * ∑ x ∈ s, F (f x) = (#t : ℝ)⁻¹ * ∑ y ∈ t, F y := by
  have hcard : #s = #t * c := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
      Finset.sum_const, smul_eq_mul]
  have hsum : ∑ x ∈ s, F (f x) = (c : ℝ) * ∑ y ∈ t, F y := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, hfib y hy, nsmul_eq_mul]
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [hcard, Nat.cast_mul, hsum]; field_simp [hcR]

/-- A permutation `g : Equiv.Perm α` is a *partial pairing* (involution). -/
@[expose] def IsPartialPairing {α : Type*} (g : Equiv.Perm α) : Prop := ∀ x : α, g (g x) = x

instance instDecidableIsPartialPairing {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) : Decidable (IsPartialPairing g) :=
  inferInstanceAs (Decidable (∀ x : α, g (g x) = x))

/-- Every full pairing (`SimpleGraph.IsPairing`) is a partial pairing. -/
theorem IsPartialPairing.of_isPairing {α : Type*} {g : Equiv.Perm α}
    (hg : SimpleGraph.IsPairing g) : IsPartialPairing g := hg.1

/-- Conjugation preserves `IsPartialPairing`. -/
@[simp]
theorem isPartialPairing_permCongr_iff {α β : Type*} (e : α ≃ β) (g : Equiv.Perm α) :
    IsPartialPairing (e.permCongr g) ↔ IsPartialPairing g := by
  simp only [IsPartialPairing, Equiv.permCongr_apply]
  exact ⟨fun h x => e.injective (by simpa using h (e x)), fun h y => by simp [h]⟩

/-- The unordered paired edges `{s(x, g x) | g x ≠ x}` of a partial pairing `g`. -/
@[expose] def partialPairingEdges {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) : Finset (Sym2 α) :=
  (Finset.univ.filter fun x : α => g x ≠ x).image fun x => s(x, g x)

@[simp]
theorem mem_partialPairingEdges_iff {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} {e : Sym2 α} :
    e ∈ partialPairingEdges g ↔ ∃ x : α, g x ≠ x ∧ s(x, g x) = e := by simp [partialPairingEdges]

/-- On a full pairing, `partialPairingEdges` agrees with `pairingEdges`. -/
theorem partialPairingEdges_eq_pairingEdges {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {g : Equiv.Perm (SimpleGraph.HalfEdge d)} (hg : SimpleGraph.IsPairing g) :
    partialPairingEdges g = pairingEdges g := by
  ext e; simp only [mem_partialPairingEdges_iff, mem_pairingEdges_iff]
  exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hg.apply_ne x, hx⟩⟩

/-- For a partial pairing `g`, `2 * #(partialPairingEdges g)` equals the count of moved points. -/
theorem two_mul_card_partialPairingEdges {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} (hg : IsPartialPairing g) :
    2 * #(partialPairingEdges g) = #(Finset.univ.filter fun x : α => g x ≠ x) := by
  set M := Finset.univ.filter fun x : α => g x ≠ x
  have hcard := Finset.card_eq_sum_card_fiberwise (s := M) (t := partialPairingEdges g)
    (f := fun x => s(x, g x)) fun x hx => Finset.mem_image_of_mem _ hx
  have hfib : ∀ e ∈ partialPairingEdges g, #(M.filter fun x => s(x, g x) = e) = 2 := by
    intro e he; rcases mem_partialPairingEdges_iff.mp he with ⟨a, ha, rfl⟩
    have hset : M.filter (fun x => s(x, g x) = s(a, g a)) = {a, g a} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff, M]
      exact ⟨fun ⟨_, h⟩ => h.elim (fun ⟨h, _⟩ => .inl h) (fun ⟨h, _⟩ => .inr h),
        fun h => h.elim (fun h => ⟨h ▸ ha, .inl ⟨h, by rw [h]⟩⟩)
          (fun h => ⟨by rw [h, hg a]; exact ha.symm, .inr ⟨h, by rw [h, hg a]⟩⟩)⟩
    rw [hset, Finset.card_pair ha.symm]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hcard; exact hcard.symm

/-- Integer-valued profile `(N_τ, M_{τ,τ'}, U_τ)` of a partial pairing and spin assignment. -/
structure IntProfile (Ω : Type*) where
  /-- Number of vertices of spin `a`. -/
  vCount : Ω → ℕ
  /-- Number of directed paired half-edges `(x, g x)` of spin type `(a, b)` (loops count twice). -/
  eCount : Ω → Ω → ℕ
  /-- Number of unmatched half-edges at vertices of spin `a`. -/
  uCount : Ω → ℕ

@[ext]
theorem IntProfile.ext {Ω : Type*} {p q : IntProfile Ω}
    (hv : p.vCount = q.vCount) (he : p.eCount = q.eCount) (hu : p.uCount = q.uCount) :
    p = q := by cases p; cases q; simp_all

instance instDecidableEqIntProfile {Ω : Type*} [Fintype Ω] : DecidableEq (IntProfile Ω) :=
  fun p q => decidable_of_iff (p.vCount = q.vCount ∧ p.eCount = q.eCount ∧ p.uCount = q.uCount)
    ⟨fun ⟨hv, he, hu⟩ => IntProfile.ext hv he hu, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Real-valued normalized profile `(ρ, W, u)` on spin space `Ω` (Appendix E.1). -/
structure PairingProfile (Ω : Type*) where
  /-- Empirical vertex spin distribution `ρ_a = N_a / n`. -/
  ρ : Ω → ℝ
  /-- Normalized directed paired-edge count matrix `W_{ab} = M_{ab} / n`. -/
  W : Ω → Ω → ℝ
  /-- Normalized unmatched half-edge counts `u_a = U_a / n`. -/
  u : Ω → ℝ

/-- Integer profile of `(g, τ)` on `Fin n` with degree `d`. -/
@[expose] def intProfileOf {d n : ℕ} {Ω : Type*} [DecidableEq Ω]
    (g : RegPairing d n) (τ : Fin n → Ω) : IntProfile Ω where
  vCount a := #(Finset.univ.filter fun v : Fin n => τ v = a)
  eCount a b := #(Finset.univ.filter fun x : RegHalfEdge d n =>
    g x ≠ x ∧ τ x.1 = a ∧ τ (g x).1 = b)
  uCount a := #(Finset.univ.filter fun x : RegHalfEdge d n => g x = x ∧ τ x.1 = a)

/-- Normalization of an integer profile by `n`. -/
@[expose] noncomputable def profileOfInt (n : ℕ) {Ω : Type*} (p : IntProfile Ω) :
    PairingProfile Ω where
  ρ a := (p.vCount a : ℝ) / (n : ℝ)
  W a b := (p.eCount a b : ℝ) / (n : ℝ)
  u a := (p.uCount a : ℝ) / (n : ℝ)

/-- Normalized profile `profileOf g τ = (ρ, W, u)` of `(g, τ)` (Appendix E.1). -/
@[expose] noncomputable def profileOf {d n : ℕ} {Ω : Type*} [DecidableEq Ω]
    (g : RegPairing d n) (τ : Fin n → Ω) : PairingProfile Ω :=
  profileOfInt n (intProfileOf g τ)

/-- `ℓ₁` distance `‖p - p'‖₁ = ‖ρ - ρ'‖₁ + ‖W - W'‖₁ + ‖u - u'‖₁`. -/
@[expose] noncomputable def profileL1Dist {Ω : Type*} [Fintype Ω]
    (p p' : PairingProfile Ω) : ℝ :=
  (∑ a : Ω, |p.ρ a - p'.ρ a|) + (∑ a : Ω, ∑ b : Ω, |p.W a b - p'.W a b|) +
    (∑ a : Ω, |p.u a - p'.u a|)

theorem profileL1Dist_nonneg {Ω : Type*} [Fintype Ω] (p p' : PairingProfile Ω) :
    0 ≤ profileL1Dist p p' := by unfold profileL1Dist; positivity

theorem profileL1Dist_symm {Ω : Type*} [Fintype Ω] (p p' : PairingProfile Ω) :
    profileL1Dist p p' = profileL1Dist p' p := by simp only [profileL1Dist, abs_sub_comm]

theorem profileL1Dist_triangle {Ω : Type*} [Fintype Ω] (p q r : PairingProfile Ω) :
    profileL1Dist p r ≤ profileL1Dist p q + profileL1Dist q r := by
  have h1 : (∑ a : Ω, |p.ρ a - r.ρ a|) ≤ (∑ a, |p.ρ a - q.ρ a|) + ∑ a, |q.ρ a - r.ρ a| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun a _ => abs_sub_le _ _ _
  have h2 : (∑ a : Ω, ∑ b : Ω, |p.W a b - r.W a b|) ≤
      (∑ a, ∑ b, |p.W a b - q.W a b|) + ∑ a, ∑ b, |q.W a b - r.W a b| := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => abs_sub_le _ _ _
  have h3 : (∑ a : Ω, |p.u a - r.u a|) ≤ (∑ a, |p.u a - q.u a|) + ∑ a, |q.u a - r.u a| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun a _ => abs_sub_le _ _ _
  unfold profileL1Dist; linarith

/-- Half-edge degree conservation: `(∑ b, eCount a b) + uCount a = d * vCount a`. -/
theorem intProfileOf_sum_eCount_add_uCount {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (g : RegPairing d n) (τ : Fin n → Ω) (a : Ω) :
    (∑ b : Ω, (intProfileOf g τ).eCount a b) + (intProfileOf g τ).uCount a =
      d * (intProfileOf g τ).vCount a := by
  have he : (∑ b : Ω, (intProfileOf g τ).eCount a b) =
      #(Finset.univ.filter fun x : RegHalfEdge d n => g x ≠ x ∧ τ x.1 = a) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : RegHalfEdge d n => τ (g x).1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun b _ => congrArg Finset.card (by ext x; simp [and_assoc])
  have htot : #(Finset.univ.filter fun x : RegHalfEdge d n => τ x.1 = a) =
      #(Finset.univ.filter fun x : RegHalfEdge d n => g x ≠ x ∧ τ x.1 = a) +
      #(Finset.univ.filter fun x : RegHalfEdge d n => g x = x ∧ τ x.1 = a) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1)]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  have hdv : #(Finset.univ.filter fun x : RegHalfEdge d n => τ x.1 = a) =
      d * (intProfileOf g τ).vCount a := by
    rw [show (Finset.univ.filter fun x : RegHalfEdge d n => τ x.1 = a) =
        (Finset.univ.filter fun v : Fin n => τ v = a).sigma (fun _ => Finset.univ) by
        ext ⟨v, i⟩; simp,
      Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin, mul_comm]; rfl
  rw [he]; simp only [intProfileOf] at htot hdv ⊢; omega

/-- Directed edge counts of a partial pairing are symmetric: `eCount a b = eCount b a`. -/
theorem intProfileOf_eCount_symm {d n : ℕ} {Ω : Type*} [DecidableEq Ω]
    {g : RegPairing d n} (hg : IsPartialPairing g) (τ : Fin n → Ω) (a b : Ω) :
    (intProfileOf g τ).eCount a b = (intProfileOf g τ).eCount b a :=
  Finset.card_bij (fun x _ => g x)
    (fun x hx => by
      rcases Finset.mem_filter.mp hx with ⟨_, h1, h2, h3⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg x]; exact h1.symm,
        h3, by rw [hg x]; exact h2⟩)
    (fun _ _ _ _ h => g.injective h)
    (fun y hy => by
      rcases Finset.mem_filter.mp hy with ⟨_, h1, h2, h3⟩
      exact ⟨g y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg y]; exact h1.symm,
        h3, by rw [hg y]; exact h2⟩, hg y⟩)

/-- A half-edge bijection `α` compatible with a vertex relabeling `π` preserves `intProfileOf`. -/
theorem intProfileOf_permCongr {d n : ℕ} {Ω : Type*} [DecidableEq Ω]
    {g : RegPairing d n} {τ : Fin n → Ω} (α : RegPairing d n) (π : Equiv.Perm (Fin n))
    (hα : ∀ x, τ (π.symm (α x).1) = τ x.1) :
    intProfileOf (α.permCongr g) (τ ∘ π.symm) = intProfileOf g τ := by
  ext a
  · dsimp only [intProfileOf]
    exact Finset.card_bij (fun v _ => π.symm v)
      (fun v hv => by simpa [Function.comp_def] using hv)
      (fun _ _ _ _ h => π.symm.injective h)
      (fun v hv => ⟨π v, by simpa [Function.comp_def] using hv, by simp⟩)
  · rename_i b; dsimp only [intProfileOf]
    exact Finset.card_bij (fun x _ => α.symm x)
      (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨_, hne, h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro h; apply hne
          simpa [Equiv.permCongr_apply] using congrArg α h
        · have h' := hα (α.symm x); rw [α.apply_symm_apply] at h'; exact h'.symm.trans h1
        · have h' := hα (g (α.symm x))
          exact h'.symm.trans (by simpa [Equiv.permCongr_apply] using h2))
      (fun _ _ _ _ h => α.symm.injective h)
      (fun y hy => by
        rcases Finset.mem_filter.mp hy with ⟨_, hne, h1, h2⟩
        refine ⟨α y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, by simp⟩
        · intro h; apply hne; exact α.injective (by simpa [Equiv.permCongr_apply] using h)
        · exact (hα y).trans h1
        · simpa [Equiv.permCongr_apply, Function.comp_def] using (hα (g y)).trans h2)
  · dsimp only [intProfileOf]
    exact Finset.card_bij (fun x _ => α.symm x)
      (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨_, hfix, h1⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact α.injective (by simpa [Equiv.permCongr_apply] using hfix)
        · have h' := hα (α.symm x); rw [α.apply_symm_apply] at h'; exact h'.symm.trans h1)
      (fun _ _ _ _ h => α.symm.injective h)
      (fun y hy => by
        rcases Finset.mem_filter.mp hy with ⟨_, hfix, h1⟩
        refine ⟨α y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
        · simp [hfix]
        · exact (hα y).trans h1)

/-- Fiber of all partial pairings and spin assignments with integer profile `p`. -/
@[expose] def profileFiber (d n : ℕ) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : IntProfile Ω) :
    Finset (RegPairing d n × (Fin n → Ω)) :=
  Finset.univ.filter fun x => IsPartialPairing x.1 ∧ intProfileOf x.1 x.2 = p

@[simp]
theorem mem_profileFiber {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {p : IntProfile Ω}
    {x : RegPairing d n × (Fin n → Ω)} :
    x ∈ profileFiber d n p ↔ IsPartialPairing x.1 ∧ intProfileOf x.1 x.2 = p := by
  simp [profileFiber]

/-- Edge multiplicity `mult_G({u, v})` of an unordered vertex pair `e` in `g`. -/
@[expose] def edgeMult {d n : ℕ} (g : RegPairing d n) (e : Sym2 (Fin n)) : ℕ :=
  #((partialPairingEdges g).filter fun h => Sym2.map Sigma.fst h = e)

/-- Symmetric difference `|E(G) △ E(G')|` of edge multisets with multiplicity. -/
@[expose] def edgeSymDiff {d n : ℕ} (g g' : RegPairing d n) : ℕ :=
  ∑ e : Sym2 (Fin n), Int.natAbs ((edgeMult g e : ℤ) - (edgeMult g' e : ℤ))

/-- Hamming distance between two finite tuples. -/
@[expose] def hammingDist {ι α : Type*} [Fintype ι] [DecidableEq α] (f f' : ι → α) : ℕ :=
  #(Finset.univ.filter fun i : ι => f i ≠ f' i)

/-- Edit distance `d_edit((G, τ, ξ), (G', τ', ξ'))` (Appendix E.1). -/
@[expose] def editDist {d n : ℕ} {Ω : Type*} [DecidableEq Ω]
    (x x' : RegPairing d n × (Fin n → Ω) × (Fin n → Bool)) : ℕ :=
  edgeSymDiff x.1 x'.1 + hammingDist x.2.1 x'.2.1 + hammingDist x.2.2 x'.2.2

/-- An observable `H` is `L`-edit-Lipschitz on a set `S` (Eq. 45). -/
@[expose] def IsEditLipschitz {d n : ℕ} {Ω : Type*} [DecidableEq Ω]
    (S : Set (RegPairing d n × (Fin n → Ω) × (Fin n → Bool))) (L : ℝ)
    (H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ) : Prop :=
  ∀ x ∈ S, ∀ x' ∈ S, |H x - H x'| ≤ L * (editDist x x' : ℝ)

/-- Upper bound `edgeSymDiff g g' ≤ #(E \ E') + #(E' \ E)` via half-edge pair sets. -/
theorem edgeSymDiff_le_card_sdiff {d n : ℕ} (g g' : RegPairing d n) :
    edgeSymDiff g g' ≤
      #(partialPairingEdges g \ partialPairingEdges g') +
        #(partialPairingEdges g' \ partialPairingEdges g) := by
  let f : Sym2 (RegHalfEdge d n) → Sym2 (Fin n) := Sym2.map Sigma.fst
  set A := partialPairingEdges g; set B := partialPairingEdges g'
  have hterm : ∀ e : Sym2 (Fin n),
      Int.natAbs ((edgeMult g e : ℤ) - (edgeMult g' e : ℤ)) ≤
        #((A \ B).filter fun h => f h = e) + #((B \ A).filter fun h => f h = e) := fun e => by
    have hA : edgeMult g e = #((A ∩ B).filter (f · = e)) + #((A \ B).filter (f · = e)) := by
      rw [edgeMult, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2))]
      congr 1; ext h; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff]; tauto
    have hB : edgeMult g' e = #((A ∩ B).filter (f · = e)) + #((B \ A).filter (f · = e)) := by
      rw [edgeMult, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1))]
      congr 1; ext h; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff]; tauto
    rw [hA, hB]; omega
  calc edgeSymDiff g g'
      ≤ (∑ e, #((A \ B).filter (f · = e))) + ∑ e, #((B \ A).filter (f · = e)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun e _ => hterm e
    _ = #(A \ B) + #(B \ A) := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _),
          ← Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]

end PartialPairingsAndProfiles

/-! ### 2. Sub-Gaussian MGF calculus and canonical factor slots -/

section SubgaussianAndSlots

theorem abs_weighted_sum_sub_le {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) {f g : α → ℝ} {c : ℝ}
    (hfg : ∀ x, 0 < w x → |f x - g x| ≤ c) :
    |(∑ x, w x * f x) - ∑ x, w x * g x| ≤ c := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ x, (w x * f x - w x * g x)|
      ≤ ∑ x, w x * c := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw x)]
        by_cases hx : 0 < w x
        · exact mul_le_mul_of_nonneg_left (hfg x hx) hx.le
        · have : w x = 0 := le_antisymm (not_lt.mp hx) (hw x); simp [this])
    _ = c := by rw [← Finset.sum_mul, hsum, one_mul]

theorem sum_bool_prob {μ : Measure Bool} [IsProbabilityMeasure μ] :
    ∑ b : Bool, μ.real {b} = 1 := by
  rw [Fintype.sum_bool, ← measureReal_union (Set.disjoint_singleton.mpr (by decide))
    (MeasurableSet.singleton _)]
  have hun : ({true} ∪ {false} : Set Bool) = Set.univ := by ext b; cases b <;> simp
  rw [hun, probReal_univ]

theorem sum_pi_bool_prob {n : ℕ} (ν : Fin n → Measure Bool)
    [∀ v, IsProbabilityMeasure (ν v)] :
    ∑ ξ : Fin n → Bool, ∏ v, (ν v).real {ξ v} = 1 := by
  rw [← Fintype.prod_sum (fun (v : Fin n) (b : Bool) => (ν v).real {b})]
  exact Finset.prod_eq_one fun v _ => sum_bool_prob

theorem mgf_oscillation_le {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x : α, w x = 1) {X : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hosc : ∀ x y, 0 < w x → 0 < w y → |X x - X y| ≤ c) (t : ℝ) :
    ∑ x : α, w x * Real.exp (t * (X x - ∑ y, w y * X y)) ≤ Real.exp ((c / 2) ^ 2 * t ^ 2 / 2) := by
  classical
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x : α, 0 < w x := by
    by_contra hall; push Not at hall
    have h0 : ∑ x : α, w x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (hw x)
    linarith
  let X' : α → ℝ := fun x => if 0 < w x then X x else X x₀
  have hosc' : ∀ x y : α, |X' x - X' y| ≤ c := fun x y => by
    by_cases hx : 0 < w x <;> by_cases hy : 0 < w y <;> simp only [X', hx, hy, ↓reduceIte]
    · exact hosc x y hx hy
    · exact hosc x x₀ hx hx₀
    · exact hosc x₀ y hx₀ hy
    · simpa using hc
  let μ : Measure α := Measure.sum fun x => ENNReal.ofReal (w x) • Measure.dirac x
  have hμ_sing : ∀ x : α, μ.real {x} = w x := fun x => by
    rw [Measure.real, Measure.sum_apply _ (MeasurableSet.singleton _), tsum_fintype,
      Finset.sum_eq_single x]
    · simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), ENNReal.toReal_ofReal (hw x)]
    · intro y _ hy; simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hy]
    · intro h; exact absurd (Finset.mem_univ x) h
  have : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x), hsum, ENNReal.ofReal_one]⟩
  have hint : ∀ f : α → ℝ, ∫ x, f x ∂μ = ∑ x : α, w x * f x := fun f => by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun x _ => by rw [smul_eq_mul, hμ_sing x]
  have hX'mean : ∑ y : α, w y * X' y = ∑ y : α, w y * X y :=
    Finset.sum_congr rfl fun y _ => by
      dsimp only [X']; split_ifs with hy
      · rfl
      · have : w y = 0 := le_antisymm (not_lt.mp hy) (hw y); simp [this]
  have hX'exp : (∑ x : α, w x * Real.exp (t * (X x - ∑ y, w y * X y))) =
      ∫ x, Real.exp (t * (X' x - ∫ y, X' y ∂μ)) ∂μ := by
    rw [hint, hint, hX'mean]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [X']; split_ifs with hx
    · rfl
    · have : w x = 0 := le_antisymm (not_lt.mp hx) (hw x); simp [this]
  rw [hX'exp]
  exact Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le μ
    (Measurable.of_discrete.aemeasurable) hosc' t

theorem mgf_weighted_prod_of_slice {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} {q : β → ℝ} (hq : ∀ y, 0 ≤ q y) {f : α → β → ℝ} {v₁ v₂ t : ℝ}
    (h1 : ∀ y, 0 < q y →
      ∑ x, p x * Real.exp (t * (f x y - ∑ x', p x' * f x' y)) ≤ Real.exp (v₁ * t ^ 2 / 2))
    (h2 : ∑ y, q y * Real.exp (t * ((∑ x, p x * f x y) -
        ∑ x', ∑ y', p x' * q y' * f x' y')) ≤ Real.exp (v₂ * t ^ 2 / 2)) :
    ∑ x, ∑ y, p x * q y *
        Real.exp (t * (f x y - ∑ x', ∑ y', p x' * q y' * f x' y')) ≤
      Real.exp ((v₁ + v₂) * t ^ 2 / 2) := by
  let μ := ∑ x', ∑ y', p x' * q y' * f x' y'
  let m : β → ℝ := fun y => ∑ x', p x' * f x' y
  calc ∑ x, ∑ y, p x * q y * Real.exp (t * (f x y - μ))
      = ∑ y, q y * Real.exp (t * (m y - μ)) * ∑ x, p x * Real.exp (t * (f x y - m y)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [show t * (f x y - μ) = t * (m y - μ) + t * (f x y - m y) by ring, Real.exp_add]; ring
    _ ≤ ∑ y, q y * Real.exp (t * (m y - μ)) * Real.exp (v₁ * t ^ 2 / 2) :=
        Finset.sum_le_sum fun y _ => by
          by_cases hqy : 0 < q y
          · exact mul_le_mul_of_nonneg_left (h1 y hqy) (by positivity)
          · have : q y = 0 := le_antisymm (not_lt.mp hqy) (hq y); simp [this]
    _ = (∑ y, q y * Real.exp (t * (m y - μ))) * Real.exp (v₁ * t ^ 2 / 2) := by
        rw [← Finset.sum_mul]
    _ ≤ Real.exp (v₂ * t ^ 2 / 2) * Real.exp (v₁ * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp ((v₁ + v₂) * t ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring

theorem chernoff_abs_le_of_mgf {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) {X : α → ℝ} {μ v r : ℝ} (hv : 0 < v) (hr : 0 ≤ r)
    (hmgf : ∀ t : ℝ, ∑ x, w x * Real.exp (t * (X x - μ)) ≤ Real.exp (v * t ^ 2 / 2)) :
    ∑ x ∈ Finset.univ.filter (fun x => r ≤ |X x - μ|), w x ≤
      2 * Real.exp (-r ^ 2 / (2 * v)) := by
  classical
  have hone : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∑ x ∈ Finset.univ.filter (fun x => r ≤ s * (X x - μ)), w x ≤
        Real.exp (-r ^ 2 / (2 * v)) := fun s hs => by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    set t := s * (r / v)
    have hmarkov : Real.exp (r ^ 2 / v) *
        ∑ x ∈ Finset.univ.filter (fun x => r ≤ s * (X x - μ)), w x ≤
        ∑ x, w x * Real.exp (t * (X x - μ)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun x hx => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => mul_nonneg (hw x) (Real.exp_pos _).le)
      have hle : r ^ 2 / v ≤ t * (X x - μ) := by
        have := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 (div_nonneg hr hv.le)
        simpa [t, sq, div_mul_eq_mul_div, mul_assoc, mul_left_comm] using this
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (hw x)
    have hexp : Real.exp (-(r ^ 2 / v)) * Real.exp (v * t ^ 2 / 2) =
        Real.exp (-r ^ 2 / (2 * v)) := by
      rw [← Real.exp_add]; congr 1; simp only [t, mul_pow, hs2, one_mul]; field_simp [hv.ne']; ring
    calc ∑ x ∈ Finset.univ.filter (fun x => r ≤ s * (X x - μ)), w x
        = Real.exp (-(r ^ 2 / v)) * (Real.exp (r ^ 2 / v) *
            ∑ x ∈ Finset.univ.filter (fun x => r ≤ s * (X x - μ)), w x) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(r ^ 2 / v)) * Real.exp (v * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hmarkov.trans (hmgf t)) (Real.exp_pos _).le
      _ = Real.exp (-r ^ 2 / (2 * v)) := hexp
  set A := Finset.univ.filter fun x => r ≤ 1 * (X x - μ)
  set B := Finset.univ.filter fun x => r ≤ (-1) * (X x - μ)
  have hsub : Finset.univ.filter (fun x => r ≤ |X x - μ|) ⊆ A ∪ B := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hx ⊢
    rcases le_abs.mp hx with h | h <;> [exact .inl (by linarith); exact .inr (by linarith)]
  have hun : ∑ x ∈ A ∪ B, w x ≤ (∑ x ∈ A, w x) + ∑ x ∈ B, w x := by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
    linarith [Finset.sum_nonneg (s := A ∩ B) (f := w) fun x _ => hw x]
  calc ∑ x ∈ Finset.univ.filter (fun x => r ≤ |X x - μ|), w x
      ≤ ∑ x ∈ A ∪ B, w x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw x
    _ ≤ (∑ x ∈ A, w x) + ∑ x ∈ B, w x := hun
    _ ≤ Real.exp (-r ^ 2 / (2 * v)) + Real.exp (-r ^ 2 / (2 * v)) :=
        add_le_add (hone 1 (.inl rfl)) (hone (-1) (.inr rfl))
    _ = 2 * Real.exp (-r ^ 2 / (2 * v)) := by ring

private def liftFinPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.lastCases (Fin.last k) (fun i => (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last k) (fun i => (τ.symm i).castSucc)
  left_inv x := by refine Fin.lastCases ?_ (fun i => ?_) x <;> simp
  right_inv x := by refine Fin.lastCases ?_ (fun i => ?_) x <;> simp

private lemma liftFinPerm_mul {k : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin k)) :
    liftFinPerm (τ₁ * τ₂) = liftFinPerm τ₁ * liftFinPerm τ₂ := by
  ext x; refine Fin.lastCases ?_ (fun i => ?_) x <;> simp [liftFinPerm]

private lemma liftFinPerm_swap {k : ℕ} (a b : Fin k) :
    liftFinPerm (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  ext x; refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [liftFinPerm, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm
      (Fin.castSucc_ne_last b).symm]
  · simp only [liftFinPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Equiv.swap_apply_def]
    split_ifs <;> simp_all

theorem swap_mul_swap_comm {α : Type*} [DecidableEq α] (s : Equiv.Perm α) (a b : α) :
    s * Equiv.swap a b = Equiv.swap (s a) (s b) * s := by
  ext x; by_cases ha : x = a <;> by_cases hb : x = b <;>
    simp_all [Equiv.Perm.mul_apply, Equiv.swap_apply_def]

private lemma permCongr_swap_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a b : α) : e.permCongr (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext y; by_cases ha : y = e a
  · subst ha; simp
  · by_cases hb : y = e b
    · subst hb; simp
    · simp [Equiv.permCongr_apply, Equiv.swap_apply_def, ha, hb,
        show e.symm y ≠ a from fun h => ha (by rw [← h, e.apply_symm_apply]),
        show e.symm y ≠ b from fun h => hb (by rw [← h, e.apply_symm_apply])]

private lemma mgf_perm_fin_uniform_le : ∀ (m : ℕ) (f : Equiv.Perm (Fin m) → ℝ) {c : ℝ},
    0 ≤ c → (∀ σ x y, |f σ - f (Equiv.swap x y * σ)| ≤ c) → ∀ t : ℝ,
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin m), Real.exp (t * (f σ -
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * ∑ τ, f τ)) ≤
      Real.exp ((m : ℝ) * (c / 2) ^ 2 * t ^ 2 / 2) := by
  intro m; induction m with
  | zero =>
    intro f c _ _ t
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ _, fun σ _ => by ext x; exact Fin.elim0 x⟩
    rw [huniv]; simp
  | succ k ih =>
    intro f c hc hlip t
    let e : Fin (k + 1) × Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin (k + 1)) :=
      { toFun := fun p => Equiv.swap p.1 (Fin.last k) * liftFinPerm p.2
        invFun := fun σ =>
          (σ (Fin.last k),
            { toFun := fun i =>
                let z := (Equiv.swap (σ (Fin.last k)) (Fin.last k) * σ) i.castSucc
                ⟨z.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp z.2) fun h =>
                  Fin.castSucc_ne_last i (σ.injective (by
                    have h1 : z = Fin.last k := Fin.ext h
                    have := congrArg (Equiv.swap (σ (Fin.last k)) (Fin.last k)) h1
                    simp [z] at this))⟩
              invFun := fun i =>
                let z := (σ.symm * Equiv.swap (σ (Fin.last k)) (Fin.last k)) i.castSucc
                ⟨z.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp z.2) fun h =>
                  Fin.castSucc_ne_last i (by
                    have h1 : z = Fin.last k := Fin.ext h
                    have := congrArg (Equiv.swap (σ (Fin.last k)) (Fin.last k) * σ) h1
                    simp [z] at this)⟩
              left_inv := fun i => Fin.ext (by
                change ((σ.symm * Equiv.swap (σ (Fin.last k)) (Fin.last k))
                  ((Equiv.swap (σ (Fin.last k)) (Fin.last k) * σ) i.castSucc)).1 = i.1; simp)
              right_inv := fun i => Fin.ext (by
                change ((Equiv.swap (σ (Fin.last k)) (Fin.last k) * σ)
                  ((σ.symm * Equiv.swap (σ (Fin.last k)) (Fin.last k)) i.castSucc)).1 = i.1
                simp) })
        left_inv := fun ⟨y, τ⟩ => by
          refine Prod.ext (by simp [liftFinPerm]) ?_; ext i; simp [liftFinPerm]
        right_inv := fun σ => by
          ext x; refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [liftFinPerm]
          · simp only [Equiv.Perm.mul_apply, liftFinPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc,
              Fin.castSucc_mk, Fin.eta]
            simp }
    have he_apply : ∀ y τ, e (y, τ) = Equiv.swap y (Fin.last k) * liftFinPerm τ := fun _ _ => rfl
    have hcard_prod : (Fintype.card (Equiv.Perm (Fin (k + 1))) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
      have := Fintype.card_congr e.symm; rw [Fintype.card_prod, Fintype.card_fin] at this
      exact_mod_cast this
    let p : Equiv.Perm (Fin k) → ℝ := fun _ => (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹
    let q : Fin (k + 1) → ℝ := fun _ => ((k + 1 : ℕ) : ℝ)⁻¹
    let F : Equiv.Perm (Fin k) → Fin (k + 1) → ℝ := fun τ y => f (e (y, τ))
    have hps : ∑ τ : Equiv.Perm (Fin k), p τ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    have hqs : ∑ y : Fin (k + 1), q y = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
    have hsum_eq : ∀ g : Equiv.Perm (Fin (k + 1)) → ℝ,
        (Fintype.card (Equiv.Perm (Fin (k + 1))) : ℝ)⁻¹ * ∑ σ, g σ =
          ∑ τ : Equiv.Perm (Fin k), ∑ y : Fin (k + 1), p τ * q y * g (e (y, τ)) := fun g => by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, hcard_prod, mul_inv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by simp only [p, q]; ring
    rw [hsum_eq (fun σ => Real.exp (t * (f σ - _))), hsum_eq f]
    have h1 : ∀ y : Fin (k + 1), 0 < q y →
        ∑ τ, p τ * Real.exp (t * (F τ y - ∑ τ', p τ' * F τ' y)) ≤
          Real.exp ((k : ℝ) * (c / 2) ^ 2 * t ^ 2 / 2) := fun y _ => by
      have hlip_y : ∀ τ a b, |F τ y - F (Equiv.swap a b * τ) y| ≤ c := fun τ a b => by
        have hmul : e (y, Equiv.swap a b * τ) =
            Equiv.swap (Equiv.swap y (Fin.last k) a.castSucc)
              (Equiv.swap y (Fin.last k) b.castSucc) * e (y, τ) := by
          rw [he_apply, he_apply, liftFinPerm_mul, liftFinPerm_swap, ← mul_assoc,
            swap_mul_swap_comm, mul_assoc]
        dsimp only [F]; rw [hmul]; exact hlip _ _ _
      simpa only [p, ← Finset.mul_sum] using ih (fun τ => F τ y) hc hlip_y t
    have h2 : ∑ y : Fin (k + 1), q y * Real.exp (t * ((∑ τ, p τ * F τ y) -
          ∑ τ', ∑ y', p τ' * q y' * F τ' y')) ≤ Real.exp ((c / 2) ^ 2 * t ^ 2 / 2) := by
      have hmean : (∑ τ', ∑ y', p τ' * q y' * F τ' y') = ∑ y', q y' * ∑ τ', p τ' * F τ' y' := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ' _ => by ring
      rw [hmean]
      refine mgf_oscillation_le (fun _ => by positivity) hqs hc (fun y y' _ _ => ?_) t
      let ρ₀ : Equiv.Perm (Fin (k + 1)) :=
        Equiv.swap y' (Fin.last k) * Equiv.swap y y' * Equiv.swap y (Fin.last k)
      have hfix : ρ₀ (Fin.last k) = Fin.last k := by simp [ρ₀]
      obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin k), liftFinPerm ρ = ρ₀ := by
        refine ⟨(e.symm ρ₀).2, ?_⟩
        have hEq := e.apply_symm_apply ρ₀
        change Equiv.swap (ρ₀ (Fin.last k)) (Fin.last k) * liftFinPerm (e.symm ρ₀).2 = ρ₀ at hEq
        rw [hfix, Equiv.swap_self] at hEq; exact (one_mul _).symm.trans hEq
      have hshift : ∑ τ : Equiv.Perm (Fin k), p τ * F τ y' =
          ∑ τ : Equiv.Perm (Fin k), p τ * f (Equiv.swap y y' * e (y, τ)) := by
        rw [← Equiv.sum_comp (Equiv.mulLeft ρ)]
        refine Finset.sum_congr rfl fun τ _ => by
          congr 1; change f (e (y', ρ * τ)) = f (Equiv.swap y y' * e (y, τ))
          congr 1; rw [he_apply, he_apply, liftFinPerm_mul, hρ]; ext z; simp [ρ₀]
      rw [hshift]
      exact abs_weighted_sum_sub_le (fun _ => by positivity) hps fun τ _ => hlip _ _ _
    exact (mgf_weighted_prod_of_slice (fun _ => by positivity) h1 h2).trans_eq
      (by congr 1; push_cast; ring)

theorem mgf_perm_uniform_le {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hlip : ∀ σ x y, |f σ - f (Equiv.swap x y * σ)| ≤ c) (t : ℝ) :
    (Fintype.card (Equiv.Perm α) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm α, Real.exp (t * (f σ -
        (Fintype.card (Equiv.Perm α) : ℝ)⁻¹ * ∑ τ, f τ)) ≤
      Real.exp ((Fintype.card α : ℝ) * (c / 2) ^ 2 * t ^ 2 / 2) := by
  let e : Equiv.Perm (Fin (Fintype.card α)) ≃ Equiv.Perm α := (Fintype.equivFin α).symm.permCongr
  rw [Fintype.card_congr e.symm, ← Equiv.sum_comp e, ← Equiv.sum_comp e]
  refine mgf_perm_fin_uniform_le (Fintype.card α) (f ∘ e) hc (fun σ x y => ?_) t
  simpa [e, Equiv.permCongr_mul, permCongr_swap_eq] using
    hlip (e σ) ((Fintype.equivFin α).symm x) ((Fintype.equivFin α).symm y)

/-- Unified finite-product sub-Gaussian MGF lemma via coordinate-wise predicates closed under
weighted averages. -/
private lemma mgf_pi_fin_le : ∀ {m : ℕ} {α : Fin m → Type} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ), (∀ i y, 0 ≤ w i y) → (∀ i, ∑ y, w i y = 1) →
    ∀ (P : ∀ i, (α i → ℝ) → Prop) (v : Fin m → ℝ),
    (∀ i {β : Type} [Fintype β] {p : β → ℝ}, (∀ r, 0 ≤ p r) → ∑ r, p r = 1 →
      ∀ f : β → α i → ℝ, (∀ r, 0 < p r → P i (f r)) → P i (fun y => ∑ r, p r * f r y)) →
    (∀ i (h : α i → ℝ) (t : ℝ), P i h →
      ∑ y, w i y * Real.exp (t * (h y - ∑ y', w i y' * h y')) ≤ Real.exp (v i * t ^ 2 / 2)) →
    ∀ (g : (∀ i, α i) → ℝ),
    (∀ i x, (∀ j, 0 < w j (x j)) → P i (fun y => g (Function.update x i y))) → ∀ (t : ℝ),
    ∑ x : ∀ i, α i, (∏ i, w i (x i)) *
        Real.exp (t * (g x - ∑ x', (∏ i, w i (x' i)) * g x')) ≤
      Real.exp ((∑ i, v i) * t ^ 2 / 2) := by
  intro m; induction m with
  | zero =>
    intro α _ w _ _ _ v _ _ g _ t
    have huniv : (Finset.univ : Finset (∀ i : Fin 0, α i)) = {fun i => Fin.elim0 i} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ _, fun x _ => funext fun i => Fin.elim0 i⟩
    rw [huniv]; simp
  | succ k ih =>
    intro α _ w hw hws P v havg hmgf g hg t
    let E : (∀ j : Fin k, α j.castSucc) × α (Fin.last k) ≃ (∀ i : Fin (k + 1), α i) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun x => (fun j => x j.castSucc, x (Fin.last k))
        left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun j => Fin.snoc_castSucc b a j)
          (Fin.snoc_last b a)
        right_inv := fun x => funext fun i => Fin.lastCases (Fin.snoc_last _ _)
          (fun j => Fin.snoc_castSucc _ _ j) i }
    let p : (∀ j : Fin k, α j.castSucc) → ℝ := fun x => ∏ j : Fin k, w j.castSucc (x j)
    let q : α (Fin.last k) → ℝ := fun y => w (Fin.last k) y
    have hp_nn : ∀ x, 0 ≤ p x := fun x => Finset.prod_nonneg fun j _ => hw j.castSucc (x j)
    have hp_s : ∑ x, p x = 1 := by
      dsimp only [p]; rw [← Fintype.prod_sum (fun (j : Fin k) y => w j.castSucc y)]
      exact Finset.prod_eq_one fun j _ => hws j.castSucc
    have hsum_eq : ∀ h : (∀ i : Fin (k + 1), α i) → ℝ,
        ∑ x, (∏ i, w i (x i)) * h x = ∑ x, ∑ y, p x * q y * h (E (x, y)) := fun h => by
      rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [p, q, E, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsum_eq (fun x => Real.exp (t * (g x - _))), hsum_eq g, Fin.sum_univ_castSucc]
    refine (mgf_weighted_prod_of_slice (hw (Fin.last k)) (fun y hy => ?_) ?_)
    · refine ih (fun j => w j.castSucc) (fun j => hw j.castSucc) (fun j => hws j.castSucc)
        (fun j => P j.castSucc) (fun j => v j.castSucc) (fun j => havg j.castSucc)
        (fun j => hmgf j.castSucc) (fun x => g (E (x, y))) (fun j x hx => ?_) t
      have hall : ∀ u : Fin (k + 1), 0 < w u (E (x, y) u) := fun u =>
        Fin.lastCases (by simpa [E] using hy) (fun r => by simpa [E] using hx r) u
      have hupd : (fun z => g (E (Function.update x j z, y))) =
          fun z => g (Function.update (E (x, y)) j.castSucc z) := by
        funext z; congr 1; funext i; refine Fin.lastCases ?_ (fun r => ?_) i
        · simp [E, (Fin.castSucc_ne_last j).symm]
        · by_cases hr : r = j
          · subst hr; simp [E]
          · simp [E, hr, Fin.castSucc_inj]
      rw [hupd]; exact hg j.castSucc (E (x, y)) hall
    · have hmean : (∑ x', ∑ y', p x' * q y' * g (E (x', y'))) =
          ∑ y', q y' * ∑ x', p x' * g (E (x', y')) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ => by ring
      rw [hmean]
      refine hmgf (Fin.last k) _ t (havg (Fin.last k) hp_nn hp_s (fun x y => g (E (x, y)))
        fun x hpx => ?_)
      obtain ⟨y₀, hy₀⟩ : ∃ y, 0 < q y := by
        by_contra hall; push Not at hall
        have h0 : ∑ y, q y = 0 := Finset.sum_eq_zero fun y _ => le_antisymm (hall y) (hw _ y)
        linarith [hws (Fin.last k)]
      have hx : ∀ j : Fin k, 0 < w j.castSucc (x j) := fun j =>
        lt_of_le_of_ne (hw _ _) fun h0 => hpx.ne' (Finset.prod_eq_zero (Finset.mem_univ j) h0.symm)
      have hall : ∀ u : Fin (k + 1), 0 < w u (E (x, y₀) u) := fun u =>
        Fin.lastCases (by simpa [E] using hy₀) (fun r => by simpa [E] using hx r) u
      have hupd : (fun y => g (E (x, y))) =
          fun y => g (Function.update (E (x, y₀)) (Fin.last k) y) := by
        funext y; congr 1; funext i; refine Fin.lastCases ?_ (fun r => ?_) i
        · simp [E]
        · simp [E, Fin.castSucc_ne_last r]
      rw [hupd]; exact hg (Fin.last k) (E (x, y₀)) hall

theorem mgf_pi_perm_uniform_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (f : (∀ i : ι, Equiv.Perm (T i)) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hlip : ∀ ψ i x y, |f ψ - f (Function.update ψ i (Equiv.swap x y * ψ i))| ≤ c) (t : ℝ) :
    (Fintype.card (∀ i, Equiv.Perm (T i)) : ℝ)⁻¹ *
      ∑ ψ, Real.exp (t * (f ψ - (Fintype.card (∀ i, Equiv.Perm (T i)) : ℝ)⁻¹ * ∑ ψ', f ψ')) ≤
      Real.exp ((∑ i : ι, (Fintype.card (T i) : ℝ)) * (c / 2) ^ 2 * t ^ 2 / 2) := by
  let eι := (Fintype.equivFin ι).symm
  let E : (∀ j : Fin (Fintype.card ι), Equiv.Perm (T (eι j))) ≃ (∀ i : ι, Equiv.Perm (T i)) :=
    (Equiv.piCongrLeft' (fun i => Equiv.Perm (T i)) (Fintype.equivFin ι)).symm
  have hE_symm : ∀ ψ j, E.symm ψ j = ψ (eι j) := fun _ _ => rfl
  let w (j : Fin (Fintype.card ι)) (_ : Equiv.Perm (T (eι j))) : ℝ :=
    (Fintype.card (Equiv.Perm (T (eι j))) : ℝ)⁻¹
  have hprod_w : ∀ ψ : ∀ j, Equiv.Perm (T (eι j)),
      (∏ j, w j (ψ j)) = (Fintype.card (∀ i, Equiv.Perm (T i)) : ℝ)⁻¹ := fun _ => by
    rw [Fintype.card_congr E.symm, Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]
  have hrew : ∀ h : (∀ j, Equiv.Perm (T (eι j))) → ℝ,
      (Fintype.card (∀ i, Equiv.Perm (T i)) : ℝ)⁻¹ * ∑ ψ, h ψ =
        ∑ ψ, (∏ j, w j (ψ j)) * h ψ := fun h => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ψ _ => by rw [hprod_w ψ]
  have hsumT : (∑ i : ι, (Fintype.card (T i) : ℝ)) =
      ∑ j : Fin (Fintype.card ι), (Fintype.card (T (eι j)) : ℝ) :=
    (Equiv.sum_comp eι (fun i => (Fintype.card (T i) : ℝ))).symm
  rw [← Equiv.sum_comp E, ← Equiv.sum_comp E, hsumT, hrew, hrew]
  refine (mgf_pi_fin_le (α := fun j => Equiv.Perm (T (eι j))) w (fun _ _ => by positivity)
    (fun j => by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)])
    (fun j h => ∀ (σ : Equiv.Perm (T (eι j))) (a b : T (eι j)),
      |h σ - h (Equiv.swap a b * σ)| ≤ c)
    (fun j => (Fintype.card (T (eι j)) : ℝ) * (c / 2) ^ 2)
    (fun _ _ _ _ hp hps _ hf σ a b => abs_weighted_sum_sub_le hp hps fun r hr => hf r hr σ a b)
    (fun j h t' hh => by simpa only [w, ← Finset.mul_sum] using mgf_perm_uniform_le h hc hh t')
    (f ∘ E) (fun j ψ _ σ a b => by
      have hupd : ∀ τ : Equiv.Perm (T (eι j)), E (Function.update ψ j τ) =
          Function.update (E ψ) (eι j) τ := fun τ => by
        apply E.symm.injective; funext r; rw [E.symm_apply_apply, hE_symm]
        by_cases hr : r = j
        · subst hr; simp
        · have hne : eι r ≠ eι j := fun h => hr (eι.injective h)
          rw [Function.update_of_ne hr, Function.update_of_ne hne, ← hE_symm (E ψ) r,
            E.symm_apply_apply]
      have h2 : Function.update (E (Function.update ψ j σ)) (eι j)
          (Equiv.swap a b * (E (Function.update ψ j σ)) (eι j)) =
          E (Function.update ψ j (Equiv.swap a b * σ)) := by
        rw [hupd, hupd, Function.update_self, Function.update_idem]
      simpa [Function.comp_def, h2] using hlip (E (Function.update ψ j σ)) (eι j) a b) t).trans_eq
    (by rw [← Finset.sum_mul])

theorem mgf_pi_bool_le {n : ℕ} (ν : Fin n → Measure Bool)
    [∀ v, IsProbabilityMeasure (ν v)] (f : (Fin n → Bool) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hlip : ∀ ξ v b, (∀ u, 0 < (ν u).real {ξ u}) → 0 < (ν v).real {b} →
      |f ξ - f (Function.update ξ v b)| ≤ c) (t : ℝ) :
    ∑ ξ : Fin n → Bool, (∏ v, (ν v).real {ξ v}) *
        Real.exp (t * (f ξ - ∑ ξ', (∏ v, (ν v).real {ξ' v}) * f ξ')) ≤
      Real.exp ((n : ℝ) * (c / 2) ^ 2 * t ^ 2 / 2) :=
  (mgf_pi_fin_le (α := fun _ : Fin n => Bool) (fun v b => (ν v).real {b})
    (fun _ _ => measureReal_nonneg) (fun _ => sum_bool_prob)
    (fun v h => ∀ b₁ b₂, 0 < (ν v).real {b₁} → 0 < (ν v).real {b₂} → |h b₁ - h b₂| ≤ c)
    (fun _ => (c / 2) ^ 2)
    (fun _ _ _ _ hp hps _ hf b₁ b₂ h1 h2 =>
      abs_weighted_sum_sub_le hp hps fun r hr => hf r hr b₁ b₂ h1 h2)
    (fun _ h t' hh => mgf_oscillation_le (fun _ => measureReal_nonneg) sum_bool_prob hc hh t')
    f (fun v ξ hξ b₁ b₂ h1 h2 => by
      have hξ1 : ∀ u, 0 < (ν u).real {Function.update ξ v b₁ u} := fun u => by
        by_cases hu : u = v <;> [subst hu; skip] <;> simp_all
      simpa [Function.update_idem] using hlip (Function.update ξ v b₁) v b₂ hξ1 h2) t).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul])

/-! #### Canonical factor slots and shared profile-conjugacy bridge -/

/-- Lift a vertex permutation `π` to a half-edge permutation preserving port indices. -/
@[expose] def liftVertexPerm {d n : ℕ} (π : Equiv.Perm (Fin n)) : RegPairing d n where
  toFun x := ⟨π x.1, x.2⟩
  invFun x := ⟨π.symm x.1, x.2⟩
  left_inv x := by cases x; simp
  right_inv x := by cases x; simp

/-- Glue spin-preserving half-edge permutations on each fiber of `τ₀` into a single `RegPairing`. -/
@[expose] def glueTypePerms {d n : ℕ} {Ω : Type*} (τ₀ : Fin n → Ω)
    (ψ : ∀ a : Ω, Equiv.Perm {x : RegHalfEdge d n // τ₀ x.1 = a}) : RegPairing d n :=
  (Equiv.sigmaFiberEquiv (fun x : RegHalfEdge d n => τ₀ x.1)).symm.trans
    ((Equiv.sigmaCongrRight ψ).trans (Equiv.sigmaFiberEquiv (fun x : RegHalfEdge d n => τ₀ x.1)))

theorem glueTypePerms_apply {d n : ℕ} {Ω : Type*} (τ₀ : Fin n → Ω)
    (ψ : ∀ a : Ω, Equiv.Perm {x : RegHalfEdge d n // τ₀ x.1 = a}) (x : RegHalfEdge d n) :
    glueTypePerms τ₀ ψ x = (ψ (τ₀ x.1) ⟨x, rfl⟩).1 := rfl

theorem glueTypePerms_preserves {d n : ℕ} {Ω : Type*} (τ₀ : Fin n → Ω)
    (ψ : ∀ a : Ω, Equiv.Perm {x : RegHalfEdge d n // τ₀ x.1 = a}) (x : RegHalfEdge d n) :
    τ₀ (glueTypePerms τ₀ ψ x).1 = τ₀ x.1 := (ψ (τ₀ x.1) ⟨x, rfl⟩).2

/-- Ambient slot type indexing matched edge half-edges (`inl`) and unmatched half-edges (`inr`). -/
abbrev FactorSlot (Ω : Type*) (S : ℕ) := (Ω × Ω × Fin S × Bool) ⊕ (Ω × Fin S)

/-- Spin label assigned to a canonical factor slot. -/
@[expose] def slotSpin {Ω : Type*} {S : ℕ} : FactorSlot Ω S → Ω
  | .inl (a, _, _, false) => a
  | .inl (_, b, _, true) => b
  | .inr (a, _) => a

/-- Canonical involution pairing the two endpoints of each matched edge slot and fixing unmatched
slots. -/
@[expose] def slotInv {Ω : Type*} {S : ℕ} : Equiv.Perm (FactorSlot Ω S) where
  toFun
    | .inl (a, b, k, bit) => .inl (a, b, k, !bit)
    | .inr (a, k) => .inr (a, k)
  invFun
    | .inl (a, b, k, bit) => .inl (a, b, k, !bit)
    | .inr (a, k) => .inr (a, k)
  left_inv x := by rcases x with ⟨a, b, k, bit⟩ | ⟨a, k⟩ <;> simp
  right_inv x := by rcases x with ⟨a, b, k, bit⟩ | ⟨a, k⟩ <;> simp

theorem slotInv_invol {Ω : Type*} {S : ℕ} (s : FactorSlot Ω S) : slotInv (slotInv s) = s := by
  rcases s with ⟨a, b, k, bit⟩ | ⟨a, k⟩ <;> simp [slotInv]

/-- Active canonical factor slots realized by an integer profile `p` within capacity `S`. -/
@[expose] noncomputable def factorSlots {Ω : Type*} [Fintype Ω] (S : ℕ) (p : IntProfile Ω) :
    Finset (FactorSlot Ω S) := by
  classical
  let ord : Ω → ℕ := fun a => (Fintype.equivFin Ω a).1
  exact Finset.univ.filter fun s =>
    match s with
    | .inl (a, b, k, _) =>
      (ord a < ord b ∧ k.1 < p.eCount a b) ∨ (a = b ∧ k.1 < p.eCount a a / 2)
    | .inr (a, k) => k.1 < p.uCount a

theorem slotInv_mem_factorSlots {Ω : Type*} [Fintype Ω] {S : ℕ} {p : IntProfile Ω}
    {s : FactorSlot Ω S} (hs : s ∈ factorSlots S p) : slotInv s ∈ factorSlots S p := by
  classical
  rw [factorSlots, Finset.mem_filter] at hs ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases s with ⟨a, b, k, bit⟩ | ⟨a, k⟩ <;> simpa [slotInv] using hs.2

private lemma equivFin_val_eq {α : Type*} {ι : Type*} {P : ι → α → Prop}
    [∀ i, Fintype {x : α // P i x}]
    (e : ∀ i, {x : α // P i x} ≃ Fin (Fintype.card {x : α // P i x}))
    {i₁ i₂ : ι} (hi : i₁ = i₂) {x₁ : {x : α // P i₁ x}} {x₂ : {x : α // P i₂ x}}
    (hx : x₁.1 = x₂.1) : (e i₁ x₁).1 = (e i₂ x₂).1 := by
  subst hi; exact congrArg Fin.val (congrArg (e i₁) (Subtype.ext hx))

private lemma equivFin_val_inj {α : Type*} {ι : Type*} {P : ι → α → Prop}
    [∀ i, Fintype {x : α // P i x}]
    (e : ∀ i, {x : α // P i x} ≃ Fin (Fintype.card {x : α // P i x}))
    {i₁ i₂ : ι} (hi : i₁ = i₂) {x₁ : {x : α // P i₁ x}} {x₂ : {x : α // P i₂ x}}
    (hk : (e i₁ x₁).1 = (e i₂ x₂).1) : x₁.1 = x₂.1 := by
  subst hi; exact congrArg Subtype.val ((e i₁).injective (Fin.ext hk))

private lemma equivFin_symm_val {α : Type*} {ι : Type*} {P : ι → α → Prop}
    [∀ i, Fintype {x : α // P i x}]
    (e : ∀ i, {x : α // P i x} ≃ Fin (Fintype.card {x : α // P i x}))
    {i₁ i₂ : ι} (hi : i₁ = i₂) (k : Fin (Fintype.card {x : α // P i₁ x}))
    (hP : P i₂ ((e i₁).symm k).1) :
    (e i₂ ⟨((e i₁).symm k).1, hP⟩).1 = k.1 := by
  subst hi; simp

/-- Every `(g, τ₀) ∈ profileFiber d n p` is realized by a type-preserving bijection from
`RegHalfEdge d n` to `factorSlots (d * n + 1) p` conjugating `slotInv` to `g`. -/
theorem exists_slot_equiv {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {g : RegPairing d n} {τ₀ : Fin n → Ω} (hg : IsPartialPairing g) :
    let S := d * n + 1
    let p := intProfileOf g τ₀
    ∃ φ : RegHalfEdge d n ≃ {s : FactorSlot Ω S // s ∈ factorSlots S p},
      (∀ x, slotSpin (φ x).1 = τ₀ x.1) ∧
      (∀ x, (φ (g x)).1 = slotInv (φ x).1) := by
  classical
  intro S p
  let ord : Ω → ℕ := fun a => (Fintype.equivFin Ω a).1
  have hord_inj : Function.Injective ord := fun a b h =>
    (Fintype.equivFin Ω).injective (Fin.ext h)
  have hle_S : ∀ t : Finset (RegHalfEdge d n), #t < S := fun t =>
    Nat.lt_succ_of_le ((Finset.card_le_univ t).trans_eq (by simp [RegHalfEdge, mul_comm]))
  let eUnm (a : Ω) := Fintype.equivFin {x : RegHalfEdge d n // g x = x ∧ τ₀ x.1 = a}
  let eOff (ab : Ω × Ω) :=
    Fintype.equivFin {x : RegHalfEdge d n // g x ≠ x ∧ τ₀ x.1 = ab.1 ∧ τ₀ (g x).1 = ab.2}
  let diagSet (a : Ω) :=
    Finset.univ.filter fun e : Sym2 (RegHalfEdge d n) =>
      e ∈ partialPairingEdges g ∧ ∀ x ∈ e, τ₀ x.1 = a
  have hdiag_card : ∀ a : Ω, #(diagSet a) = p.eCount a a / 2 := fun a => by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun x : RegHalfEdge d n => g x ≠ x ∧ τ₀ x.1 = a ∧ τ₀ (g x).1 = a)
      (f := fun x => s(x, g x)) (t := diagSet a) (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨_, hne, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_partialPairingEdges_iff.mpr ⟨x, hne, rfl⟩,
          fun y hy => by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption⟩)
    have hfib : ∀ e ∈ diagSet a,
        #((Finset.univ.filter fun x : RegHalfEdge d n =>
          g x ≠ x ∧ τ₀ x.1 = a ∧ τ₀ (g x).1 = a).filter fun x => s(x, g x) = e) = 2 := by
      intro e he; rcases Finset.mem_filter.mp he with ⟨_, he1, he2⟩
      rcases mem_partialPairingEdges_iff.mp he1 with ⟨x₀, hx₀, rfl⟩
      have hset : ((Finset.univ.filter fun x : RegHalfEdge d n =>
          g x ≠ x ∧ τ₀ x.1 = a ∧ τ₀ (g x).1 = a).filter fun x => s(x, g x) = s(x₀, g x₀)) =
          {x₀, g x₀} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff]
        have h1 := he2 x₀ (Sym2.mem_mk_left _ _); have h2 := he2 (g x₀) (Sym2.mem_mk_right _ _)
        exact ⟨fun ⟨_, h⟩ => h.elim (fun ⟨h, _⟩ => .inl h) (fun ⟨h, _⟩ => .inr h),
          fun h => h.elim (fun h => ⟨⟨h ▸ hx₀, h ▸ h1, h ▸ h2⟩, .inl ⟨h, by rw [h]⟩⟩)
            (fun h => ⟨⟨by rw [h, hg x₀]; exact hx₀.symm, h ▸ h2, by rw [h, hg x₀]; exact h1⟩,
              .inr ⟨h, by rw [h, hg x₀]⟩⟩)⟩
      rw [hset, Finset.card_pair hx₀.symm]
    have h2 : p.eCount a a = 2 * #(diagSet a) := by
      change #(Finset.univ.filter fun x : RegHalfEdge d n =>
        g x ≠ x ∧ τ₀ x.1 = a ∧ τ₀ (g x).1 = a) = _
      rw [hcard, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  let eDiag (a : Ω) := Fintype.equivFin {e : Sym2 (RegHalfEdge d n) // e ∈ diagSet a}
  let pickRep (e : Sym2 (RegHalfEdge d n)) (he : e ∈ partialPairingEdges g) : RegHalfEdge d n :=
    Classical.choose (mem_partialPairingEdges_iff.mp he)
  have hpick : ∀ e he, g (pickRep e he) ≠ pickRep e he ∧ s(pickRep e he, g (pickRep e he)) = e :=
    fun e he => Classical.choose_spec (mem_partialPairingEdges_iff.mp he)
  have hltU : ∀ a (k : Fin (Fintype.card {x : RegHalfEdge d n // g x = x ∧ τ₀ x.1 = a})),
      k.1 < p.uCount a ∧ k.1 < S := fun a k => by
    have hk : k.1 < p.uCount a := by simpa [p, intProfileOf, Fintype.card_subtype] using k.2
    exact ⟨hk, hk.trans (hle_S _)⟩
  have hltO : ∀ (ab : Ω × Ω) (k : Fin (Fintype.card {x : RegHalfEdge d n //
      g x ≠ x ∧ τ₀ x.1 = ab.1 ∧ τ₀ (g x).1 = ab.2})),
      k.1 < p.eCount ab.1 ab.2 ∧ k.1 < S := fun ab k => by
    have hk : k.1 < p.eCount ab.1 ab.2 := by simpa [p, intProfileOf, Fintype.card_subtype] using k.2
    exact ⟨hk, hk.trans (hle_S _)⟩
  have hltD : ∀ a (k : Fin (Fintype.card {e : Sym2 (RegHalfEdge d n) // e ∈ diagSet a})),
      k.1 < p.eCount a a / 2 ∧ k.1 < S := fun a k => by
    have hk : k.1 < p.eCount a a / 2 := by simpa [Fintype.card_coe, hdiag_card a] using k.2
    exact ⟨hk, (hk.trans_le (Nat.div_le_self _ _)).trans (hle_S _)⟩
  let toS : RegHalfEdge d n → FactorSlot Ω S := fun x =>
    if hx : g x = x then
      let k := eUnm (τ₀ x.1) ⟨x, hx, rfl⟩
      .inr (τ₀ x.1, ⟨k.1, (hltU _ k).2⟩)
    else if hlt : ord (τ₀ x.1) < ord (τ₀ (g x).1) then
      let k := eOff (τ₀ x.1, τ₀ (g x).1) ⟨x, hx, rfl, rfl⟩
      .inl (τ₀ x.1, τ₀ (g x).1, ⟨k.1, (hltO _ k).2⟩, false)
    else if hgt : ord (τ₀ (g x).1) < ord (τ₀ x.1) then
      let k := eOff (τ₀ (g x).1, τ₀ x.1) ⟨g x, by rwa [hg x, ne_comm], rfl, by rw [hg x]⟩
      .inl (τ₀ (g x).1, τ₀ x.1, ⟨k.1, (hltO _ k).2⟩, true)
    else
      have heq : τ₀ (g x).1 = τ₀ x.1 := hord_inj (le_antisymm (not_lt.mp hlt) (not_lt.mp hgt))
      let he : s(x, g x) ∈ partialPairingEdges g := mem_partialPairingEdges_iff.mpr ⟨x, hx, rfl⟩
      let e : {e : Sym2 (RegHalfEdge d n) // e ∈ diagSet (τ₀ x.1)} :=
        ⟨s(x, g x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he,
          fun y hy => by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> [rfl; exact heq]⟩⟩
      let k := eDiag (τ₀ x.1) e
      .inl (τ₀ x.1, τ₀ x.1, ⟨k.1, (hltD _ k).2⟩, decide (x ≠ pickRep s(x, g x) he))
  have hmem : ∀ x, toS x ∈ factorSlots S p := fun x => by
    dsimp only [toS]; split_ifs with hx hlt hgt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hltU _ _).1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨hlt, (hltO _ _).1⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨hgt, (hltO _ _).1⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr ⟨rfl, (hltD _ _).1⟩⟩
  have hspin : ∀ x, slotSpin (toS x) = τ₀ x.1 := fun x => by
    have hdiag : ∀ (a : Ω) (k : Fin S) (b : Bool), slotSpin (.inl (a, a, k, b)) = a := by
      rintro a k (_ | _) <;> rfl
    dsimp only [toS]; split_ifs with hx hlt hgt
    · rfl
    · rfl
    · rfl
    · exact hdiag _ _ _
  have hmem_pair : ∀ (x r : RegHalfEdge d n), s(r, g r) = s(x, g x) → r = x ∨ r = g x :=
    fun x r hr => Sym2.mem_iff.mp (hr ▸ Sym2.mem_mk_left r (g r))
  have hinv : ∀ x, toS (g x) = slotInv (toS x) := fun x => by
    by_cases hx : g x = x
    · rw [hx]; dsimp only [toS]; simp [hx, slotInv]
    · dsimp only [toS]
      have hgx : g (g x) ≠ g x := by rwa [hg x, ne_comm]
      by_cases hlt : ord (τ₀ x.1) < ord (τ₀ (g x).1)
      · have h1 : ¬ ord (τ₀ (g x).1) < ord (τ₀ (g (g x)).1) := by rw [hg x]; exact not_lt.mpr hlt.le
        have h2 : ord (τ₀ (g (g x)).1) < ord (τ₀ (g x).1) := by rw [hg x]; exact hlt
        simp only [hx, hgx, hlt, h1, h2, ↓reduceDIte, slotInv, Equiv.coe_fn_mk, Bool.not_false]
        have hτgg : τ₀ (g (g x)).1 = τ₀ x.1 := by rw [hg x]
        have hk : (eOff (τ₀ (g (g x)).1, τ₀ (g x).1)
            ⟨g (g x), by rwa [hg (g x), ne_comm], rfl, by rw [hg (g x)]⟩).1 =
            (eOff (τ₀ x.1, τ₀ (g x).1) ⟨x, hx, rfl, rfl⟩).1 :=
          equivFin_val_eq (i₁ := (τ₀ (g (g x)).1, τ₀ (g x).1)) (i₂ := (τ₀ x.1, τ₀ (g x).1))
            eOff (Prod.ext hτgg rfl) (hg x)
        exact congrArg Sum.inl (Prod.ext hτgg (Prod.ext rfl (Prod.ext (Fin.ext hk) rfl)))
      · by_cases hgt : ord (τ₀ (g x).1) < ord (τ₀ x.1)
        · have h1 : ord (τ₀ (g x).1) < ord (τ₀ (g (g x)).1) := by rw [hg x]; exact hgt
          simp only [hx, hgx, hlt, hgt, h1, ↓reduceDIte, slotInv, Equiv.coe_fn_mk, Bool.not_true]
          have hτgg : τ₀ (g (g x)).1 = τ₀ x.1 := by rw [hg x]
          have hk : (eOff (τ₀ (g x).1, τ₀ (g (g x)).1) ⟨g x, hgx, rfl, rfl⟩).1 =
              (eOff (τ₀ (g x).1, τ₀ x.1) ⟨g x, by rwa [hg x, ne_comm], rfl, by rw [hg x]⟩).1 :=
            equivFin_val_eq (i₁ := (τ₀ (g x).1, τ₀ (g (g x)).1)) (i₂ := (τ₀ (g x).1, τ₀ x.1))
              eOff (Prod.ext rfl hτgg) rfl
          exact congrArg Sum.inl (Prod.ext rfl (Prod.ext hτgg (Prod.ext (Fin.ext hk) rfl)))
        · have heq : τ₀ (g x).1 = τ₀ x.1 := hord_inj (le_antisymm (not_lt.mp hlt) (not_lt.mp hgt))
          have h1 : ¬ ord (τ₀ (g x).1) < ord (τ₀ (g (g x)).1) := by
            rw [hg x, heq]; exact lt_irrefl _
          have h2 : ¬ ord (τ₀ (g (g x)).1) < ord (τ₀ (g x).1) := by
            rw [hg x, heq]; exact lt_irrefl _
          simp only [hx, hgx, hlt, hgt, h1, h2, ↓reduceDIte, slotInv, Equiv.coe_fn_mk]
          have hsym : s(g x, g (g x)) = s(x, g x) := by rw [hg x, Sym2.eq_swap]
          have hrep_eq : ∀ (he1 : s(g x, g (g x)) ∈ partialPairingEdges g)
              (he2 : s(x, g x) ∈ partialPairingEdges g),
              pickRep s(g x, g (g x)) he1 = pickRep s(x, g x) he2 := fun he1 he2 => by congr 1
          refine congrArg Sum.inl (Prod.ext heq (Prod.ext heq (Prod.ext
            (Fin.ext (equivFin_val_eq eDiag heq hsym)) ?_)))
          rw [hrep_eq (mem_partialPairingEdges_iff.mpr ⟨g x, hgx, rfl⟩)
            (mem_partialPairingEdges_iff.mpr ⟨x, hx, rfl⟩)]
          rcases hmem_pair x _ (hpick s(x, g x) (mem_partialPairingEdges_iff.mpr ⟨x, hx, rfl⟩)).2
            with hr | hr <;> simp [hr, hx, Ne.symm hx]
  have hinj : Function.Injective toS := fun x₁ x₂ h12 => by
    have hτ : τ₀ x₁.1 = τ₀ x₂.1 := by rw [← hspin x₁, h12, hspin x₂]
    have hτg : τ₀ (g x₁).1 = τ₀ (g x₂).1 := by
      rw [← hspin (g x₁), hinv x₁, h12, ← hinv x₂, hspin (g x₂)]
    have hfix : (g x₁ = x₁) ↔ (g x₂ = x₂) := by
      have : ∀ x, g x = x ↔ ∃ a k, toS x = .inr (a, k) := fun x => by
        dsimp only [toS]; split_ifs with h <;> simp [h]
      rw [this x₁, this x₂, h12]
    by_cases hx₁ : g x₁ = x₁
    · have hx₂ := hfix.mp hx₁
      have hk : (eUnm (τ₀ x₁.1) ⟨x₁, hx₁, rfl⟩).1 = (eUnm (τ₀ x₂.1) ⟨x₂, hx₂, rfl⟩).1 :=
        (by simpa [toS, hx₁, hx₂] using h12 : _ ∧ _).2
      exact equivFin_val_inj eUnm hτ hk
    · have hx₂ := mt hfix.mpr hx₁
      by_cases hlt : ord (τ₀ x₁.1) < ord (τ₀ (g x₁).1)
      · have hlt₂ : ord (τ₀ x₂.1) < ord (τ₀ (g x₂).1) := by rwa [← hτ, ← hτg]
        have hk : (eOff (τ₀ x₁.1, τ₀ (g x₁).1) ⟨x₁, hx₁, rfl, rfl⟩).1 =
            (eOff (τ₀ x₂.1, τ₀ (g x₂).1) ⟨x₂, hx₂, rfl, rfl⟩).1 :=
          (by simpa [toS, hx₁, hx₂, hlt, hlt₂] using h12 : _ ∧ _ ∧ _).2.2
        exact equivFin_val_inj eOff (Prod.ext hτ hτg) hk
      · by_cases hgt : ord (τ₀ (g x₁).1) < ord (τ₀ x₁.1)
        · have hlt₂ : ¬ ord (τ₀ x₂.1) < ord (τ₀ (g x₂).1) := by rwa [← hτ, ← hτg]
          have hgt₂ : ord (τ₀ (g x₂).1) < ord (τ₀ x₂.1) := by rwa [← hτ, ← hτg]
          have hk : (eOff (τ₀ (g x₁).1, τ₀ x₁.1)
              ⟨g x₁, by rwa [hg x₁, ne_comm], rfl, by rw [hg x₁]⟩).1 =
              (eOff (τ₀ (g x₂).1, τ₀ x₂.1)
                ⟨g x₂, by rwa [hg x₂, ne_comm], rfl, by rw [hg x₂]⟩).1 :=
            (by simpa [toS, hx₁, hx₂, hlt, hlt₂, hgt, hgt₂] using h12 : _ ∧ _ ∧ _).2.2
          exact g.injective (equivFin_val_inj eOff (Prod.ext hτg hτ) hk)
        · have hlt₂ : ¬ ord (τ₀ x₂.1) < ord (τ₀ (g x₂).1) := by rwa [← hτ, ← hτg]
          have hgt₂ : ¬ ord (τ₀ (g x₂).1) < ord (τ₀ x₂.1) := by rwa [← hτ, ← hτg]
          have heq₁ : τ₀ (g x₁).1 = τ₀ x₁.1 :=
            hord_inj (le_antisymm (not_lt.mp hlt) (not_lt.mp hgt))
          have heq₂ : τ₀ (g x₂).1 = τ₀ x₂.1 := by rw [← hτ, ← hτg]; exact heq₁
          let he1 := mem_partialPairingEdges_iff.mpr ⟨x₁, hx₁, rfl⟩
          let he2 := mem_partialPairingEdges_iff.mpr ⟨x₂, hx₂, rfl⟩
          let e₁ : {e : Sym2 (RegHalfEdge d n) // e ∈ diagSet (τ₀ x₁.1)} :=
            ⟨s(x₁, g x₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1,
              fun y hy => by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> [rfl; exact heq₁]⟩⟩
          let e₂ : {e : Sym2 (RegHalfEdge d n) // e ∈ diagSet (τ₀ x₂.1)} :=
            ⟨s(x₂, g x₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2,
              fun y hy => by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> [rfl; exact heq₂]⟩⟩
          have hval : (eDiag (τ₀ x₁.1) e₁).1 = (eDiag (τ₀ x₂.1) e₂).1 ∧
              decide (x₁ ≠ pickRep s(x₁, g x₁) he1) = decide (x₂ ≠ pickRep s(x₂, g x₂) he2) := by
            have := h12; dsimp only [toS] at this
            simp only [hx₁, hx₂, hlt, hlt₂, hgt, hgt₂, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq,
              Fin.mk.injEq] at this
            exact ⟨this.2.2.1, this.2.2.2⟩
          have hs12 : s(x₁, g x₁) = s(x₂, g x₂) := equivFin_val_inj eDiag hτ hval.1
          rcases Sym2.eq_iff.mp hs12 with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rfl
          · have hrep := hval.2
            have hr_eq : pickRep s(g x₂, g (g x₂)) he1 = pickRep s(x₂, g x₂) he2 := by congr 1
            rw [hr_eq] at hrep
            rcases hmem_pair x₂ _ (hpick s(x₂, g x₂) he2).2 with hr | hr <;>
              simp [hr, hx₂, Ne.symm hx₂] at hrep
  have hsurj : ∀ s : {s : FactorSlot Ω S // s ∈ factorSlots S p}, ∃ x, toS x = s.1 := by
    rintro ⟨s, hs⟩
    rw [factorSlots, Finset.mem_filter] at hs
    rcases s with ⟨a, b, k, bit⟩ | ⟨a, k⟩
    · rcases hs.2 with ⟨hlt, hk⟩ | ⟨rfl, hk⟩
      · have hk' : k.1 < Fintype.card {x : RegHalfEdge d n //
            g x ≠ x ∧ τ₀ x.1 = a ∧ τ₀ (g x).1 = b} := by
          simpa [p, intProfileOf, Fintype.card_subtype] using hk
        let x₀ := (eOff (a, b)).symm ⟨k.1, hk'⟩
        have hto : toS x₀.1 = .inl (a, b, k, false) := by
          rcases x₀.2 with ⟨hne, ha, hb⟩
          have hlt' : ord (τ₀ x₀.1.1) < ord (τ₀ (g x₀.1).1) := by rwa [ha, hb]
          dsimp only [toS]; simp only [hne, hlt', ↓reduceDIte]
          exact congrArg Sum.inl (Prod.ext ha (Prod.ext hb (Prod.ext
            (Fin.ext (equivFin_symm_val (i₁ := (a, b)) eOff
              (Prod.ext ha.symm hb.symm) ⟨k.1, hk'⟩ _)) rfl)))
        cases bit
        · exact ⟨x₀.1, hto⟩
        · exact ⟨g x₀.1, by rw [hinv, hto]; rfl⟩
      · have hk' : k.1 < Fintype.card {e : Sym2 (RegHalfEdge d n) // e ∈ diagSet a} := by
          simpa [Fintype.card_coe, hdiag_card a] using hk
        let e₀ := (eDiag a).symm ⟨k.1, hk'⟩
        have he₀ : e₀.1 ∈ partialPairingEdges g := (Finset.mem_filter.mp e₀.2).2.1
        let x₀ := pickRep e₀.1 he₀
        have hx₀_ne : g x₀ ≠ x₀ := (hpick e₀.1 he₀).1
        have hx₀_eq : s(x₀, g x₀) = e₀.1 := (hpick e₀.1 he₀).2
        have hx₀_τ : τ₀ x₀.1 = a := (Finset.mem_filter.mp e₀.2).2.2 x₀
          (by rw [← hx₀_eq]; exact Sym2.mem_mk_left _ _)
        have hgx₀_τ : τ₀ (g x₀).1 = a := (Finset.mem_filter.mp e₀.2).2.2 (g x₀)
          (by rw [← hx₀_eq]; exact Sym2.mem_mk_right _ _)
        have hto : toS x₀ = .inl (a, a, k, false) := by
          have hnl : ¬ ord (τ₀ x₀.1) < ord (τ₀ (g x₀).1) := by rw [hx₀_τ, hgx₀_τ]; exact lt_irrefl _
          have hnl2 : ¬ ord (τ₀ (g x₀).1) < ord (τ₀ x₀.1) := by
            rw [hx₀_τ, hgx₀_τ]; exact lt_irrefl _
          dsimp only [toS]; simp only [hx₀_ne, hnl, hnl2, ↓reduceDIte]
          have hmem_e : s(x₀, g x₀) ∈ diagSet (τ₀ x₀.1) := by rw [hx₀_eq, hx₀_τ]; exact e₀.2
          have hke : (eDiag (τ₀ x₀.1) ⟨s(x₀, g x₀), hmem_e⟩).1 = k.1 := by
            have h := equivFin_symm_val (i₁ := a) eDiag hx₀_τ.symm ⟨k.1, hk'⟩
              (by rw [← hx₀_eq]; exact hmem_e)
            exact (congrArg Fin.val (congrArg (eDiag (τ₀ x₀.1)) (Subtype.ext hx₀_eq))).trans h
          have hrep : pickRep s(x₀, g x₀) (mem_partialPairingEdges_iff.mpr ⟨x₀, hx₀_ne, rfl⟩) =
              x₀ := by
            have hc : ∀ e₁ e₂ (h1 : e₁ ∈ partialPairingEdges g) (h2 : e₂ ∈ partialPairingEdges g),
                e₁ = e₂ → pickRep e₁ h1 = pickRep e₂ h2 := by rintro _ _ _ _ rfl; rfl
            exact hc _ _ (mem_partialPairingEdges_iff.mpr ⟨x₀, hx₀_ne, rfl⟩) he₀ hx₀_eq
          exact congrArg Sum.inl (Prod.ext hx₀_τ (Prod.ext hx₀_τ (Prod.ext (Fin.ext hke)
            (by simp [hrep]))))
        cases bit
        · exact ⟨x₀, hto⟩
        · exact ⟨g x₀, by rw [hinv, hto]; rfl⟩
    · have hk : k.1 < Fintype.card {x : RegHalfEdge d n // g x = x ∧ τ₀ x.1 = a} := by
        simpa [p, intProfileOf, Fintype.card_subtype] using hs.2
      let x₀ := (eUnm a).symm ⟨k.1, hk⟩
      refine ⟨x₀.1, ?_⟩
      rcases x₀.2 with ⟨hfix, ha⟩
      dsimp only [toS]; simp only [hfix, ↓reduceDIte]
      exact congrArg Sum.inr (Prod.ext ha (Fin.ext (equivFin_symm_val eUnm ha.symm ⟨k.1, hk⟩ _)))
  let f : RegHalfEdge d n → {s : FactorSlot Ω S // s ∈ factorSlots S p} := fun x => ⟨toS x, hmem x⟩
  exact ⟨Equiv.ofBijective f ⟨fun _ _ h => hinj (congrArg Subtype.val h),
    fun s => let ⟨x, hx⟩ := hsurj s; ⟨x, Subtype.ext hx⟩⟩, hspin, hinv⟩

/-- Any two partial pairings with the same profile on `τ₀` are type-preserving conjugate. -/
theorem exists_typePreserving_conj {d n : ℕ} {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    {g₀ g' : RegPairing d n} (hg₀ : IsPartialPairing g₀) (hg' : IsPartialPairing g')
    (τ₀ : Fin n → Ω) (hp : intProfileOf g' τ₀ = intProfileOf g₀ τ₀) :
    ∃ α : RegPairing d n, (∀ x, τ₀ (α x).1 = τ₀ x.1) ∧ α.permCongr g₀ = g' := by
  have := Fintype.ofFinite Ω
  obtain ⟨φ₀, hsp₀, hinv₀⟩ := exists_slot_equiv (τ₀ := τ₀) hg₀
  obtain ⟨φ', hsp', hinv'⟩ := exists_slot_equiv (τ₀ := τ₀) hg'
  let eSlot : {s : FactorSlot Ω (d * n + 1) // s ∈ factorSlots (d * n + 1) (intProfileOf g₀ τ₀)} ≃
      {s : FactorSlot Ω (d * n + 1) // s ∈ factorSlots (d * n + 1) (intProfileOf g' τ₀)} :=
    Equiv.subtypeEquivRight fun s => by rw [hp]
  let α : RegPairing d n := φ₀.trans (eSlot.trans φ'.symm)
  refine ⟨α, fun x => by rw [← hsp' (α x)]; simpa [α, eSlot] using hsp₀ x, ?_⟩
  refine Equiv.ext fun y => ?_
  apply φ'.injective; apply Subtype.ext
  have h1 : (φ' (α (g₀ (α.symm y)))).1 = (φ₀ (g₀ (α.symm y))).1 := by simp [α, eSlot]
  have h2 : (φ₀ (α.symm y)).1 = (φ' y).1 := by simp [α, eSlot]
  simpa only [Equiv.permCongr_apply] using h1.trans ((hinv₀ _).trans (by rw [h2, ← hinv']))

theorem edgeSymDiff_permCongr_invol_le {d n : ℕ} {g s : RegPairing d n}
    (hg : IsPartialPairing g) (hs : IsPartialPairing s) (S : Finset (RegHalfEdge d n))
    (hS : ∀ x, s x ≠ x → x ∈ S) :
    edgeSymDiff g (s.permCongr g) ≤ 2 * #S := by
  have hhalf : ∀ g₁ : RegPairing d n, IsPartialPairing g₁ →
      #(partialPairingEdges g₁ \ partialPairingEdges (s.permCongr g₁)) ≤ #S := fun g₁ hg₁ => by
    have hsub : partialPairingEdges g₁ \ partialPairingEdges (s.permCongr g₁) ⊆
        S.image fun x => s(x, g₁ x) := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
      rcases mem_partialPairingEdges_iff.mp he1 with ⟨z, hz, rfl⟩
      by_cases hzS : z ∈ S
      · exact Finset.mem_image_of_mem _ hzS
      · by_cases hgzS : g₁ z ∈ S
        · exact Finset.mem_image.mpr ⟨g₁ z, hgzS, by rw [hg₁ z, Sym2.eq_swap]⟩
        · exfalso; apply he2
          have hsz : s z = z := by by_contra h; exact hzS (hS z h)
          have hs_gz : s (g₁ z) = g₁ z := by by_contra h; exact hgzS (hS (g₁ z) h)
          have hsym : s.symm z = z := s.injective (by simp [hsz])
          exact mem_partialPairingEdges_iff.mpr
            ⟨z, by simp [hsym, hs_gz, hz], by simp [hsym, hs_gz]⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsymm : s.symm = s := Equiv.ext fun y => s.injective (by simp [hs y])
  have hss : s.permCongr (s.permCongr g) = g :=
    Equiv.ext fun x => by simp only [Equiv.permCongr_apply, hsymm]; rw [hs, hs]
  have h1 := hhalf g hg
  have h2 : #(partialPairingEdges (s.permCongr g) \ partialPairingEdges g) ≤ #S := by
    simpa only [hss] using hhalf (s.permCongr g) ((isPartialPairing_permCongr_iff s g).mpr hg)
  exact (edgeSymDiff_le_card_sdiff g (s.permCongr g)).trans (by omega)

theorem glueTypePerms_mul {d n : ℕ} {Ω : Type*} (τ₀ : Fin n → Ω)
    (ψ₁ ψ₂ : ∀ a : Ω, Equiv.Perm {x : RegHalfEdge d n // τ₀ x.1 = a}) :
    glueTypePerms τ₀ (fun a => ψ₁ a * ψ₂ a) = glueTypePerms τ₀ ψ₁ * glueTypePerms τ₀ ψ₂ := by
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply, glueTypePerms_apply]
  have h2 : τ₀ (ψ₂ (τ₀ x.1) ⟨x, rfl⟩).1.1 = τ₀ x.1 := (ψ₂ (τ₀ x.1) ⟨x, rfl⟩).2
  set y := ψ₂ (τ₀ x.1) ⟨x, rfl⟩
  have hstep : ∀ (b : Ω) (hb : b = τ₀ x.1) (hy : τ₀ y.1.1 = b),
      (ψ₁ (τ₀ x.1) y).1 = (ψ₁ b ⟨y.1, hy⟩).1 := by rintro _ rfl hy; rfl
  exact hstep (τ₀ y.1.1) h2 rfl

theorem glueTypePerms_update_swap {d n : ℕ} {Ω : Type*} [DecidableEq Ω] (τ₀ : Fin n → Ω)
    (ψ : ∀ a : Ω, Equiv.Perm {x : RegHalfEdge d n // τ₀ x.1 = a}) (a : Ω)
    (u v : {x : RegHalfEdge d n // τ₀ x.1 = a}) :
    glueTypePerms τ₀ (Function.update ψ a (Equiv.swap u v * ψ a)) =
      Equiv.swap u.1 v.1 * glueTypePerms τ₀ ψ := by
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply, glueTypePerms_apply]
  by_cases ha : τ₀ x.1 = a
  · subst ha; simp only [Function.update_self, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    by_cases h1 : ψ (τ₀ x.1) ⟨x, rfl⟩ = u
    · simp [h1]
    · by_cases h2 : ψ (τ₀ x.1) ⟨x, rfl⟩ = v
      · have hvu : v ≠ u := fun h => h1 (h2.trans h)
        simp [h2, hvu, show v.1 ≠ u.1 from fun h => hvu (Subtype.ext h)]
      · simp [h1, h2, show (ψ (τ₀ x.1) ⟨x, rfl⟩).1 ≠ u.1 from fun h => h1 (Subtype.ext h),
          show (ψ (τ₀ x.1) ⟨x, rfl⟩).1 ≠ v.1 from fun h => h2 (Subtype.ext h)]
  · simp only [Function.update_of_ne ha]
    have hne1 : (ψ (τ₀ x.1) ⟨x, rfl⟩).1 ≠ u.1 := fun h =>
      ha (by rw [← (ψ (τ₀ x.1) ⟨x, rfl⟩).2, h, u.2])
    have hne2 : (ψ (τ₀ x.1) ⟨x, rfl⟩).1 ≠ v.1 := fun h =>
      ha (by rw [← (ψ (τ₀ x.1) ⟨x, rfl⟩).2, h, v.2])
    simp [Equiv.swap_apply_def, hne1, hne2]

/-- Diagonal edge counts `(intProfileOf g τ).eCount a a` are always even for partial pairings. -/
theorem intProfileOf_eCount_diag_even {d n : ℕ} {Ω : Type*} [DecidableEq Ω]
    {g : RegPairing d n} (hg : IsPartialPairing g) (τ : Fin n → Ω) (a : Ω) :
    Even ((intProfileOf g τ).eCount a a) := by
  let M := Finset.univ.filter fun x : RegHalfEdge d n => g x ≠ x ∧ τ x.1 = a ∧ τ (g x).1 = a
  let E := M.image fun x => s(x, g x)
  have hcard := Finset.card_eq_sum_card_fiberwise (s := M) (t := E) (f := fun x => s(x, g x))
    fun x hx => Finset.mem_image_of_mem _ hx
  have hfib : ∀ e ∈ E, #(M.filter fun x => s(x, g x) = e) = 2 := by
    intro e he; rcases Finset.mem_image.mp he with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_filter.mp hx₀ with ⟨_, hne, h1, h2⟩
    have hset : M.filter (fun x => s(x, g x) = s(x₀, g x₀)) = {x₀, g x₀} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff, M]
      exact ⟨fun ⟨_, h⟩ => h.elim (fun ⟨h, _⟩ => .inl h) (fun ⟨h, _⟩ => .inr h),
        fun h => h.elim (fun h => ⟨⟨h ▸ hne, h ▸ h1, h ▸ h2⟩, .inl ⟨h, by rw [h]⟩⟩)
          (fun h => ⟨⟨by rw [h, hg x₀]; exact hne.symm, h ▸ h2, by rw [h, hg x₀]; exact h1⟩,
            .inr ⟨h, by rw [h, hg x₀]⟩⟩)⟩
    rw [hset, Finset.card_pair hne.symm]
  have h2 : #M = #E + #E := by
    rw [hcard, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]; omega
  exact ⟨#E, h2⟩

end SubgaussianAndSlots

end Papers.arxiv_2610_40510
