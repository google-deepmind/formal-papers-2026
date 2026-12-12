/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2607_10119.Pinning
import Mathlib.Tactic

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability.PMF
open scoped BigOperators ENNReal

variable {V C : Type*} {G : SimpleGraph V}

/-- The observed color classes, with the set of revealed colors known. -/
def colorReveal (S : Finset C) (σ : G.Coloring C) : S → Set V :=
  fun c => σ.colorClass c

/-- The vertices on which a two-color WSK update acts. -/
def kempeVertices (σ : G.Coloring C) (a b : C) : Set V :=
  {v | σ v = a ∨ σ v = b}

theorem mem_kempeVertices_iff {σ : G.Coloring C} {a b : C} {v : V} :
    v ∈ kempeVertices σ a b ↔ σ v = a ∨ σ v = b := by
  rw [kempeVertices]
  rfl

/-- The connected components of the induced two-color graph. -/
abbrev KempeComponent (σ : G.Coloring C) (a b : C) :=
  (G.induce (kempeVertices σ a b)).ConnectedComponent

/-- Two colorings agree on the data preserved by the WSK update with colors `a` and `b`. -/
def KempeAgreement (σ τ : G.Coloring C) (a b : C) : Prop :=
  (∀ v ∈ kempeVertices σ a b, v ∈ kempeVertices τ a b) ∧
    (∀ v ∉ kempeVertices σ a b, τ v = σ v)

variable [DecidableEq C]

/-- The possible outputs of a WSK update with two chosen colors. -/
abbrev WSKFiber (σ : G.Coloring C) (S : Finset C) :=
  {τ : G.Coloring C // revealOutside S τ = revealOutside S σ}

theorem colorReveal_compl_eq_iff [Fintype C] {σ τ : G.Coloring C} (S : Finset C) :
    colorReveal Sᶜ τ = colorReveal Sᶜ σ ↔ revealOutside S τ = revealOutside S σ := by
  constructor
  · intro h
    have outside (v : V) (c : C) (hc : c ∉ S) : τ v = c ↔ σ v = c := by
      let c' : (↑(Sᶜ : Finset C) : Set C) := ⟨c, Finset.mem_compl.mpr hc⟩
      exact Set.ext_iff.mp (congrFun h c') v
    funext v
    by_cases hτ : τ v ∈ S
    · by_cases hσ : σ v ∈ S
      · simp [revealOutside, hτ, hσ]
      · exact False.elim (hσ ((outside v (σ v) hσ).mpr rfl ▸ hτ))
    · have he := (outside v (τ v) hτ).mp rfl
      simp [revealOutside, he]
  · intro h
    funext c
    ext v
    change τ v = c.val ↔ σ v = c.val
    have hc : (c : C) ∉ S := Finset.mem_compl.mp c.property
    have hv := congrFun h v
    by_cases hτ : τ v ∈ S <;> by_cases hσ : σ v ∈ S
    · exact iff_of_false (fun he => hc (he ▸ hτ)) (fun he => hc (he ▸ hσ))
    all_goals simp_all [revealOutside]

theorem revealOutside_pair_eq_iff {σ τ : G.Coloring C} {a b : C} :
    revealOutside ({a, b} : Finset C) τ = revealOutside ({a, b} : Finset C) σ ↔
      KempeAgreement σ τ a b := by
  constructor
  · intro h
    constructor
    · intro v hv
      have he := congrFun h v
      by_cases hτ : v ∈ kempeVertices τ a b
      · exact hτ
      · simp_all [revealOutside, kempeVertices]
    · intro v hv
      have he := congrFun h v
      by_cases hτ : v ∈ kempeVertices τ a b <;> simp_all [revealOutside, kempeVertices]
  · rintro ⟨hin, hout⟩
    funext v
    by_cases hv : v ∈ kempeVertices σ a b
    · have hv' := hin v hv
      simp_all [revealOutside, kempeVertices]
    · simp [revealOutside, hout v hv]

/-- Apply a specified set of simultaneous Kempe swaps. -/
def kempeSwap (σ : G.Coloring C) (a b : C)
    (flip : KempeComponent σ a b → Bool) : G.Coloring C := by
  let H := G.induce (kempeVertices σ a b)
  letI (v : V) : Decidable (v ∈ kempeVertices σ a b) :=
    inferInstanceAs (Decidable (σ v = a ∨ σ v = b))
  let color (v : V) :=
    if hv : v ∈ kempeVertices σ a b then
      if flip (H.connectedComponentMk ⟨v, hv⟩) then Equiv.swap a b (σ v) else σ v
    else σ v
  have core (v : V) (hv : v ∈ kempeVertices σ a b) : color v = a ∨ color v = b := by
    simp only [color, dite_eq_left hv]
    split
    · rcases hv with ha | hb
      · exact Or.inr (by simp [ha])
      · exact Or.inl (by simp [hb])
    · exact hv
  refine SimpleGraph.Coloring.mk color ?_
  intro v w hvw
  by_cases hv : v ∈ kempeVertices σ a b
  · by_cases hw : w ∈ kempeVertices σ a b
    · have hcomp : H.connectedComponentMk ⟨v, hv⟩ = H.connectedComponentMk ⟨w, hw⟩ :=
        SimpleGraph.ConnectedComponent.sound (show H.Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable
      simp only [color, dite_eq_left hv, dite_eq_left hw, hcomp]
      split
      · exact fun h => σ.valid hvw ((Equiv.swap a b).injective h)
      · exact σ.valid hvw
    · intro h
      have he : color w = σ w := dite_eq_right hw
      apply hw
      change σ w = a ∨ σ w = b
      rw [← he, ← h]
      exact core v hv
  · by_cases hw : w ∈ kempeVertices σ a b
    · intro h
      have he : color v = σ v := dite_eq_right hv
      apply hv
      change σ v = a ∨ σ v = b
      rw [← he, h]
      exact core w hw
    · simpa only [color, dite_eq_right hv, dite_eq_right hw] using σ.valid hvw

theorem kempeSwap_apply (σ : G.Coloring C) (a b : C)
    (flip : KempeComponent σ a b → Bool) (v : V) (hv : v ∈ kempeVertices σ a b) :
    kempeSwap σ a b flip v =
      if flip ((G.induce (kempeVertices σ a b)).connectedComponentMk ⟨v, hv⟩) then
        Equiv.swap a b (σ v)
      else σ v := by
  simp [kempeSwap, SimpleGraph.Coloring.mk, hv]

theorem kempeSwap_apply_of_notMem (σ : G.Coloring C) (a b : C)
    (flip : KempeComponent σ a b → Bool) (v : V) (hv : v ∉ kempeVertices σ a b) :
    kempeSwap σ a b flip v = σ v := by
  simp [kempeSwap, SimpleGraph.Coloring.mk, hv]

private theorem swap_ne_of_mem_pair {x a b : C} (hab : a ≠ b) (hx : x = a ∨ x = b) :
    Equiv.swap a b x ≠ x := by
  rcases hx with rfl | rfl <;> simp [hab, Ne.symm hab]

private theorem eq_swap_of_ne_of_mem_pair {x y a b : C} (hne : y ≠ x)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) : Equiv.swap a b x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

theorem kempeSwap_agreement (σ : G.Coloring C) (a b : C)
    (flip : KempeComponent σ a b → Bool) : KempeAgreement σ (kempeSwap σ a b flip) a b := by
  constructor
  · intro v hv
    change kempeSwap σ a b flip v = a ∨ kempeSwap σ a b flip v = b
    rw [kempeSwap_apply σ a b flip v hv]
    split
    · rcases hv with ha | hb
      · exact Or.inr (by simp [ha])
      · exact Or.inl (by simp [hb])
    · exact hv
  · exact kempeSwap_apply_of_notMem σ a b flip

private def kempeChoices (σ : G.Coloring C) (a b : C) (τ : WSKFiber σ {a, b}) :
    KempeComponent σ a b → Bool := by
  let H := G.induce (kempeVertices σ a b)
  let changed (v : kempeVertices σ a b) := decide (τ.val v.val ≠ σ v.val)
  have hτ := (revealOutside_pair_eq_iff.mp τ.property).1
  change Quot H.Reachable → Bool
  refine Quot.lift changed ?_
  intro v w h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | @tail w z _ hadj ih =>
    rw [ih]
    have hστ := hτ w.val w.property
    have hσzτ := hτ z.val z.property
    have hw := w.property
    have hz := z.property
    have hσproper := σ.valid (show G.Adj w.val z.val from hadj)
    have hτproper := τ.val.valid (show G.Adj w.val z.val from hadj)
    change σ w.val = a ∨ σ w.val = b at hw
    change σ z.val = a ∨ σ z.val = b at hz
    change τ.val w.val = a ∨ τ.val w.val = b at hστ
    change τ.val z.val = a ∨ τ.val z.val = b at hσzτ
    rcases hw with hw | hw <;> rcases hz with hz | hz <;>
      rcases hστ with hστ | hστ <;> rcases hσzτ with hσzτ | hσzτ <;>
      simp_all [changed]

/-- Choices of Kempe-component swaps are in bijection with possible WSK completions. -/
noncomputable def kempeSwapEquiv (σ : G.Coloring C) (a b : C) (hab : a ≠ b) :
    (KempeComponent σ a b → Bool) ≃ WSKFiber σ {a, b} := by
  let applySwaps (f : KempeComponent σ a b → Bool) : WSKFiber σ {a, b} :=
    ⟨kempeSwap σ a b f, revealOutside_pair_eq_iff.mpr (kempeSwap_agreement σ a b f)⟩
  apply Equiv.ofBijective applySwaps
  constructor
  · intro f g h
    funext component
    refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) component
    have hs := congrArg (fun τ : WSKFiber σ {a, b} => τ.val v.val) h
    simp only [applySwaps, kempeSwap_apply σ a b f v.val v.property,
      kempeSwap_apply σ a b g v.val v.property] at hs
    have hne := swap_ne_of_mem_pair hab v.property
    cases hf : f ((G.induce (kempeVertices σ a b)).connectedComponentMk v) <;>
      cases hg : g ((G.induce (kempeVertices σ a b)).connectedComponentMk v)
    · rfl
    · exact (hne (by simpa [hf, hg] using hs.symm)).elim
    · exact (hne (by simpa [hf, hg] using hs)).elim
    · rfl
  · intro τ
    refine ⟨kempeChoices σ a b τ, Subtype.ext ?_⟩
    apply RelHom.ext
    intro v
    change kempeSwap σ a b (kempeChoices σ a b τ) v = τ.val v
    have hagree := revealOutside_pair_eq_iff.mp τ.property
    by_cases hv : v ∈ kempeVertices σ a b
    · rw [kempeSwap_apply σ a b (kempeChoices σ a b τ) v hv]
      change (if decide (τ.val v ≠ σ v) then Equiv.swap a b (σ v) else σ v) = τ.val v
      by_cases he : τ.val v = σ v
      · simp [he]
      · simpa [he] using eq_swap_of_ne_of_mem_pair he hv (hagree.1 v hv)
    · rw [kempeSwap_apply_of_notMem σ a b (kempeChoices σ a b τ) v hv, hagree.2 v hv]

/-- The unordered pairs of distinct colors. -/
abbrev WSKColorPair (C : Type*) :=
  {S : Finset C // S.card = 2}

omit [DecidableEq C] in
private theorem wskColorPair_nonempty [Fintype C] (hq : 2 ≤ Fintype.card C) :
    Nonempty (WSKColorPair C) := by
  classical
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  exact ⟨⟨{a, b}, Finset.card_pair hab⟩⟩

variable [Fintype V] [Fintype C]

/-- The WSK update conditional on the two chosen colors, as a uniform fiber resampling. -/
noncomputable def wskColorPairKernel (σ : G.Coloring C) (S : WSKColorPair C) :
    PMF (G.Coloring C) := by
  letI : Fintype (WSKFiber σ S.val) := Fintype.ofFinite _
  letI : Nonempty (WSKFiber σ S.val) := ⟨⟨σ, rfl⟩⟩
  exact (uniformOfFintype (WSKFiber σ S.val)).map Subtype.val

/-- One step of the Wang–Swendsen–Kotecký dynamics (Definition 1.1). -/
noncomputable def wskKernel (hq : 2 ≤ Fintype.card C) (σ : G.Coloring C) :
    PMF (G.Coloring C) := by
  letI : Fintype (WSKColorPair C) := Fintype.ofFinite _
  letI : Nonempty (WSKColorPair C) := wskColorPair_nonempty hq
  exact (uniformOfFintype (WSKColorPair C)).bind (wskColorPairKernel σ)

/-- The conditional WSK update by independent fair swaps of the Kempe components. -/
@[expose]
noncomputable def kempeFlipKernel (σ : G.Coloring C) (a b : C) : PMF (G.Coloring C) := by
  letI : Fintype (KempeComponent σ a b) := Fintype.ofFinite _
  exact (pi fun _ : KempeComponent σ a b => uniformOfFintype Bool).map (kempeSwap σ a b)

theorem wskColorPairKernel_eq_kempeFlipKernel (σ : G.Coloring C) (a b : C) (hab : a ≠ b) :
    wskColorPairKernel σ ⟨{a, b}, Finset.card_pair hab⟩ = kempeFlipKernel σ a b := by
  classical
  let : Fintype (KempeComponent σ a b) := Fintype.ofFinite _
  let : Fintype (WSKFiber σ {a, b}) := Fintype.ofFinite _
  let : Nonempty (WSKFiber σ {a, b}) := ⟨⟨σ, rfl⟩⟩
  unfold wskColorPairKernel kempeFlipKernel
  change (uniformOfFintype (WSKFiber σ {a, b})).map Subtype.val =
    (pi fun _ : KempeComponent σ a b => uniformOfFintype Bool).map (kempeSwap σ a b)
  rw [pi_uniformOfFintype, ← uniformOfFintype_map_equiv (kempeSwapEquiv σ a b hab), PMF.map_comp]
  rfl

/-- The sets of colors observed at the WSK down step. -/
abbrev WSKRevealedColors (C : Type*) [Fintype C] :=
  {S : Finset C // S.card = Fintype.card C - 2}

/-- Unobserved color pairs and the complementary observed color sets are in bijection. -/
def wskColorPairEquivRevealed (hq : 2 ≤ Fintype.card C) :
    WSKColorPair C ≃ WSKRevealedColors C where
  toFun S := ⟨S.valᶜ, by rw [Finset.card_compl, S.property]⟩
  invFun S := ⟨S.valᶜ, by rw [Finset.card_compl, S.property]; omega⟩
  left_inv S := Subtype.ext (compl_compl S.val)
  right_inv S := Subtype.ext (compl_compl S.val)

/-- The proper colorings that share the specified revealed classes. -/
abbrev ColorRevealFiber (σ : G.Coloring C) (S : Finset C) :=
  {τ : G.Coloring C // colorReveal S τ = colorReveal S σ}

/-- Resample a proper coloring from the stationary law conditional on the revealed classes. -/
noncomputable def colorRevealKernel (σ : G.Coloring C) (S : Finset C) : PMF (G.Coloring C) := by
  letI : Fintype (ColorRevealFiber σ S) := Fintype.ofFinite _
  letI : Nonempty (ColorRevealFiber σ S) := ⟨⟨σ, rfl⟩⟩
  exact (uniformOfFintype (ColorRevealFiber σ S)).map Subtype.val

theorem colorRevealKernel_compl_eq (σ : G.Coloring C) (S : WSKColorPair C) :
    colorRevealKernel σ S.valᶜ = wskColorPairKernel σ S := by
  let fiber1 := ColorRevealFiber σ S.valᶜ
  let fiber2 := WSKFiber σ S.val
  let : Fintype fiber1 := Fintype.ofFinite _
  let : Fintype fiber2 := Fintype.ofFinite _
  let : Nonempty fiber1 := ⟨⟨σ, rfl⟩⟩
  let : Nonempty fiber2 := ⟨⟨σ, rfl⟩⟩
  let equiv : fiber1 ≃ fiber2 := Equiv.subtypeEquivRight fun _ =>
    colorReveal_compl_eq_iff S.val
  change (uniformOfFintype fiber1).map Subtype.val = (uniformOfFintype fiber2).map Subtype.val
  rw [← uniformOfFintype_map_equiv equiv, PMF.map_comp]
  rfl

/-- Reveal a uniform set of all but two colors, then resample conditioned on those classes. -/
noncomputable def colorwiseDownUpKernel (hq : 2 ≤ Fintype.card C) (σ : G.Coloring C) :
    PMF (G.Coloring C) := by
  letI : Fintype (WSKRevealedColors C) := Fintype.ofFinite _
  letI : Nonempty (WSKRevealedColors C) :=
    (wskColorPair_nonempty hq).map (wskColorPairEquivRevealed hq)
  exact (uniformOfFintype (WSKRevealedColors C)).bind fun S =>
    colorRevealKernel σ S.val

/-- Lemma 3.2. The colorwise down–up update revealing all but two colors is WSK. -/
theorem colorwiseDownUpKernel_eq_wskKernel (hq : 2 ≤ Fintype.card C) (σ : G.Coloring C) :
    colorwiseDownUpKernel hq σ = wskKernel hq σ := by
  let : Fintype (WSKColorPair C) := Fintype.ofFinite _
  let : Fintype (WSKRevealedColors C) := Fintype.ofFinite _
  let : Nonempty (WSKColorPair C) := wskColorPair_nonempty hq
  let : Nonempty (WSKRevealedColors C) :=
    (wskColorPair_nonempty hq).map (wskColorPairEquivRevealed hq)
  unfold colorwiseDownUpKernel wskKernel
  rw [← uniformOfFintype_map_equiv (wskColorPairEquivRevealed hq), PMF.bind_map]
  congr
  funext S
  exact colorRevealKernel_compl_eq σ S

open Classical in
theorem wskColorPairKernel_apply (σ τ : G.Coloring C) (S : WSKColorPair C) :
    wskColorPairKernel σ S τ =
      if revealOutside S.val τ = revealOutside S.val σ then
        (Nat.card (WSKFiber σ S.val) : ℝ≥0∞)⁻¹
      else 0 := by
  let fiberFintype : Fintype (WSKFiber σ S.val) := Fintype.ofFinite _
  unfold wskColorPairKernel
  rw [PMF.map_apply]
  split
  · next he =>
    rw [tsum_eq_single ⟨τ, he⟩]
    · simp only [ite_true, uniformOfFintype_apply]
      rw [@Nat.card_eq_fintype_card _ fiberFintype]
    · intro η hne
      apply ite_eq_right
      exact fun h => hne (Subtype.ext h.symm)
  · next hne =>
    have hzero (η : WSKFiber σ S.val) : τ ≠ η.val :=
      fun h => hne (h ▸ η.property)
    simp only [hzero, ite_false, tsum_zero]

theorem wskKernel_apply (hq : 2 ≤ Fintype.card C) (σ τ : G.Coloring C) :
    wskKernel hq σ τ = ∑' S : WSKColorPair C,
      (Nat.card (WSKColorPair C) : ℝ≥0∞)⁻¹ * wskColorPairKernel σ S τ := by
  let pairFintype : Fintype (WSKColorPair C) := Fintype.ofFinite _
  unfold wskKernel
  simp only [PMF.bind_apply, uniformOfFintype_apply]
  rw [@Nat.card_eq_fintype_card _ pairFintype]

theorem wskColorPairKernel_symmetric (σ τ : G.Coloring C) (S : WSKColorPair C) :
    wskColorPairKernel σ S τ = wskColorPairKernel τ S σ := by
  classical
  simp only [wskColorPairKernel_apply, eq_comm (a := revealOutside S.val σ)]
  split
  · next he =>
    let equiv : WSKFiber σ S.val ≃ WSKFiber τ S.val := Equiv.subtypeEquivRight fun _ =>
      he ▸ Iff.rfl
    rw [Nat.card_congr equiv]
  · rfl

theorem wskKernel_symmetric (hq : 2 ≤ Fintype.card C) (σ τ : G.Coloring C) :
    wskKernel hq σ τ = wskKernel hq τ σ := by
  unfold wskKernel
  simp only [PMF.bind_apply]
  exact tsum_congr (fun S => by rw [wskColorPairKernel_symmetric σ τ S])

theorem wskKernel_detailedBalance [Nonempty (G.Coloring C)] (hq : 2 ≤ Fintype.card C)
    (σ τ : G.Coloring C) :
    uniformOfFintype (G.Coloring C) σ * wskKernel hq σ τ =
      uniformOfFintype (G.Coloring C) τ * wskKernel hq τ σ := by
  rw [uniformOfFintype_apply, uniformOfFintype_apply, wskKernel_symmetric hq σ τ]

theorem uniformOfFintype_bind_wskKernel [Nonempty (G.Coloring C)]
    (hq : 2 ≤ Fintype.card C) :
    (uniformOfFintype (G.Coloring C)).bind (wskKernel hq) =
      uniformOfFintype (G.Coloring C) := by
  ext τ
  simp only [PMF.bind_apply, uniformOfFintype_apply]
  conv_lhs => arg 1; ext σ; rw [wskKernel_symmetric hq σ τ]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- With two colors, a single WSK step returns the uniform proper-coloring law. -/
theorem wskKernel_of_card_two (hq : Fintype.card C = 2) (σ : G.Coloring C) :
    let _ : Nonempty (G.Coloring C) := ⟨σ⟩
    wskKernel (by omega) σ = uniformOfFintype (G.Coloring C) := by
  let : Nonempty (G.Coloring C) := ⟨σ⟩
  have hpair (S : WSKColorPair C) : wskColorPairKernel σ S = uniformOfFintype (G.Coloring C) := by
    have hS : S.val = Finset.univ := Finset.eq_univ_of_card S.val (S.property.trans hq.symm)
    let equiv : WSKFiber σ S.val ≃ G.Coloring C :=
      Equiv.ofBijective Subtype.val (by
        refine ⟨Subtype.val_injective, fun τ => ⟨⟨τ, ?_⟩, rfl⟩⟩
        funext v
        simp [revealOutside, hS])
    let : Fintype (WSKFiber σ S.val) := Fintype.ofFinite _
    let : Nonempty (WSKFiber σ S.val) := ⟨⟨σ, rfl⟩⟩
    change (uniformOfFintype (WSKFiber σ S.val)).map equiv = uniformOfFintype (G.Coloring C)
    exact uniformOfFintype_map_equiv equiv
  have hk : wskColorPairKernel σ = fun _ => uniformOfFintype (G.Coloring C) := funext hpair
  unfold wskKernel
  rw [hk, PMF.bind_const]

end

end Papers.arxiv_2607_10119
