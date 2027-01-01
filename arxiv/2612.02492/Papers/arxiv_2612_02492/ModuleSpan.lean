module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinping Su, "Every finite p-group is a
   Cerny group", arXiv:2612.02492 (v1), https://arxiv.org/abs/2612.02492. Original paper
   copyright (c) 2026 Xinping Su, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Translates of a set of size prime to `p` span the permutation module (Lemma 2)

Let a finite `p`-group `G` act transitively on a finite set `X`, and let `S ⊆ X` with `p ∤ |S|`.

* `eq_zero_of_sum_translates`: a vector `u ∈ 𝔽_p^X` whose coordinate dot products with all the
  indicators of the translates `gS` vanish is zero (the common annihilator `U` of the paper is
  trivial).
* `span_translates_eq_top` (Lemma 2 of `arXiv:2612.02492v1`): the indicators of the translates
  `gS` span `𝔽_p^X`.
-/

public section

namespace Papers.arxiv_2612_02492

open Pointwise

variable {p : ℕ} {G X : Type*} [Group G] [MulAction G X]

/-- The common annihilator of the indicators of the translates `gS`. -/
private def annihilator (G : Type*) [Group G] [MulAction G X] (S : Finset X) :
    Submodule (ZMod p) (X → ZMod p) where
  carrier := {v | ∀ g : G, ∑ s ∈ S, v (g • s) = 0}
  add_mem' {v w} hv hw g := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hv g, hw g, add_zero]
  zero_mem' g := by simp
  smul_mem' c v hv g := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv g, mul_zero]

/-- `G` acts on the annihilator by `(g • v) x = v (g⁻¹ • x)`. -/
@[instance_reducible]
private def annihilatorAction (S : Finset X) :
    MulAction G (annihilator (p := p) G S) where
  smul g v := ⟨fun x => (v : X → ZMod p) (g⁻¹ • x), fun g' => by
    simpa [smul_smul] using v.property (g⁻¹ * g')⟩
  one_smul v := Subtype.ext (funext fun x =>
    congrArg (v : X → ZMod p) (by rw [inv_one, one_smul]))
  mul_smul g h v := Subtype.ext (funext fun x =>
    congrArg (v : X → ZMod p) (by rw [mul_inv_rev, mul_smul]))

private theorem card_annihilator_dvd [Fact p.Prime] [Finite X] {S : Finset X} {u : X → ZMod p}
    (hu : u ∈ annihilator (p := p) G S) (hu0 : u ≠ 0) :
    p ∣ Nat.card (annihilator (p := p) G S) := by
  have hpos : 0 < Module.finrank (ZMod p) (annihilator (p := p) G S) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u, hu⟩, fun h => hu0 (congrArg Subtype.val h)⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  exact dvd_pow_self p hpos.ne'

/-- A fixed vector of the annihilator is constant by transitivity, hence zero. -/
private theorem fixed_eq_zero [Fact p.Prime] [MulAction.IsPretransitive G X] {S : Finset X}
    (hS : ¬ p ∣ S.card) (b : X → ZMod p) (hb : b ∈ annihilator (p := p) G S)
    (hfix : ∀ g : G, ∀ x, b (g⁻¹ • x) = b x) : b = 0 := by
  by_contra hb0
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hb0
  have hconst : ∀ x, b x = b x₀ := by
    intro x
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    rw [← hfix g (g • x₀), inv_smul_smul]
  have hsum := hb 1
  simp only [one_smul, hconst, Finset.sum_const, nsmul_eq_mul] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact hS ((ZMod.natCast_eq_zero_iff _ _).mp h)
  · exact hx₀ h

/-- The common annihilator of the translates `gS` is trivial when `p ∤ |S|`. -/
theorem eq_zero_of_sum_translates [Fact p.Prime] [Finite X] (hG : IsPGroup p G)
    [MulAction.IsPretransitive G X]
    (S : Finset X) (hS : ¬ p ∣ S.card) (u : X → ZMod p)
    (hu : ∀ g : G, ∑ s ∈ S, u (g • s) = 0) : u = 0 := by
  by_contra hu0
  let _ := annihilatorAction (p := p) (G := G) S
  have hdvd := card_annihilator_dvd (G := G) (S := S) (u := u) hu hu0
  have h0 : (0 : annihilator (p := p) G S) ∈ MulAction.fixedPoints G _ := by
    intro g
    exact Subtype.ext (funext fun x => rfl)
  obtain ⟨b, hb, hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hdvd h0
  have hfix : ∀ g : G, ∀ x, (b : X → ZMod p) (g⁻¹ • x) = (b : X → ZMod p) x := by
    intro g x
    exact congrFun (congrArg Subtype.val (hb g)) x
  exact hne (Subtype.ext (fixed_eq_zero hS b b.property hfix).symm)

private theorem indicator_eq_sum [DecidableEq X] (g : G) (S : Finset X) :
    (fun x : X => if x ∈ g • S then (1 : ZMod p) else 0) =
      ∑ s ∈ S, Pi.single (g • s) 1 := by
  funext x
  rw [Finset.sum_apply, ← Finset.sum_image (f := fun y => Pi.single (M := fun _ => ZMod p) y 1 x)
    (fun a _ b _ h => smul_left_cancel g h)]
  simp [Pi.single_apply, Finset.smul_finset_def, eq_comm]

/-- **Lemma 2.** Let a finite `p`-group act transitively on a finite set `X`. If `S ⊆ X` and
`p ∤ |S|`, then the indicators of the translates `gS` span `𝔽_p^X`. -/
theorem span_translates_eq_top [Fact p.Prime] [Finite X] [DecidableEq X] (hG : IsPGroup p G)
    [MulAction.IsPretransitive G X]
    (S : Finset X) (hS : ¬ p ∣ S.card) :
    Submodule.span (ZMod p)
      (Set.range fun g : G => fun x : X => if x ∈ g • S then (1 : ZMod p) else 0) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  have hu : ∀ g : G, ∑ s ∈ S, f (Pi.single (g • s) 1) = 0 := by
    intro g
    have hmem := LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨g, rfl⟩))
    beta_reduce at hmem
    rwa [indicator_eq_sum, map_sum] at hmem
  have hz := eq_zero_of_sum_translates hG S hS (fun x => f (Pi.single x 1)) hu
  apply hf
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  simpa using congrFun hz i

end Papers.arxiv_2612_02492
