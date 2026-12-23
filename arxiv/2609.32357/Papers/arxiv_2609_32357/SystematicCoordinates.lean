/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.LocallyTestableCode
public import TauCeti.InformationTheory.Coding.InformationSet
public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
import Mathlib.Logic.Equiv.Fintype

/-!
# Systematic coordinates for a finite linear code

An information set of a linear code may be moved to the message prefix
by a permutation of coordinates. The binary specialization realizes the
result with the paper's Boolean systematic encoder.
-/

namespace Papers.arxiv_2609_32357

public section

open BooleanFunction

/-- Restriction to an ordered information set of a finite linear code is a linear equivalence. -/
theorem exists_systematic_projection {F ι : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) [FiniteDimensional F C] :
    ∃ (j : Fin (Module.finrank F C) ↪ ι) (e : C ≃ₗ[F] (Fin (Module.finrank F C) → F)),
      ∀ x i, e x i = (x : ι → F) (j i) := by
  classical
  obtain ⟨s, hf, hs⟩ := TauCeti.exists_isInformationSet C
  let k := Module.finrank F C
  let : Fintype s := hf.fintype
  have hcard : Fintype.card (Fin k) = Fintype.card s := by
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank]
  let u : Fin k ≃ s := Fintype.equivOfCardEq hcard
  let e := hs.equiv.trans (LinearEquiv.piCongrLeft' F (fun _ : s => F) u.symm)
  refine ⟨⟨fun i => (u i : ι), Subtype.val_injective.comp u.injective⟩, e, ?_⟩
  intro x i
  change e x i = (x : ι → F) (u i)
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.piCongrLeft'_apply, Equiv.symm_symm,
    TauCeti.IsInformationSet.equiv_apply]

/-- After a coordinate permutation, restriction to the message prefix gives the
information-set equivalence. -/
theorem exists_systematic_permutation {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    ∃ (hk : Module.finrank F C ≤ n) (π : Equiv.Perm (Fin n))
      (e : C ≃ₗ[F] (Fin (Module.finrank F C) → F)),
        ∀ x i, e x i = (x : Fin n → F) (π (Fin.castLE hk i)) := by
  obtain ⟨j, e, he⟩ := exists_systematic_projection C
  have hk : Module.finrank F C ≤ n := by
    simpa using Fintype.card_le_of_injective j j.injective
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hk) j
    (Fin.castLE_injective hk) j.injective
  exact ⟨hk, π, e, fun x i => (he x i).trans (congrArg (x : Fin n → F) (hπ i).symm)⟩

/-- A positive-dimensional binary linear code can be presented by a Boolean systematic
encoder. Its image is exactly the original code in the permuted coordinates. -/
theorem exists_systematic_binaryCode {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin n))
    (hpos : 0 < Module.finrank (ZMod 2) C) :
    ∃ (π : Equiv.Perm (Fin n)) (B : BinaryCode n (Module.finrank (ZMod 2) C)),
      B.Systematic ∧ ∀ w, w ∈ Set.range B.encode ↔ (boolFunEquivZMod2 (Fin n) w) ∘ π.symm ∈ C := by
  obtain ⟨hk, π, e, he⟩ := exists_systematic_permutation C
  let k := Module.finrank (ZMod 2) C
  let enc : (Fin k → Bool) ≃ C := (boolFunEquivZMod2 (Fin k)).trans e.symm.toEquiv
  let encode (σ : Fin k → Bool) (i : Fin n) : Bool :=
    boolEquivZMod2.symm ((enc σ : Fin n → ZMod 2) (π i))
  have hp (σ : Fin k → Bool) (i : Fin k) : encode σ (Fin.castLE hk i) = σ i := by
    change boolEquivZMod2.symm ((enc σ : Fin n → ZMod 2) (π (Fin.castLE hk i))) = σ i
    rw [← he]
    have henc : e (enc σ) = boolFunEquivZMod2 (Fin k) σ := e.apply_symm_apply _
    rw [henc, boolFunEquivZMod2_apply, Equiv.symm_apply_apply]
  let B : BinaryCode n k := ⟨hpos, hk, encode, fun σ τ h => funext fun i => by
    rw [← hp σ i, ← hp τ i, h]⟩
  refine ⟨π, B, hp, fun w => ?_⟩
  constructor
  · rintro ⟨σ, rfl⟩
    convert (enc σ).property using 1
    funext i
    simp only [Function.comp_apply, B, encode, boolFunEquivZMod2_apply,
      Equiv.apply_symm_apply]
  · intro h
    let x : C := ⟨(boolFunEquivZMod2 (Fin n) w) ∘ π.symm, h⟩
    refine ⟨enc.symm x, ?_⟩
    funext i
    change boolEquivZMod2.symm ((enc (enc.symm x) : Fin n → ZMod 2) (π i)) = w i
    simp only [Equiv.apply_symm_apply, x, Function.comp_apply, Equiv.symm_apply_apply,
      boolFunEquivZMod2_apply]

/-- Changing bit representation and permuting coordinates preserves Hamming distance. -/
theorem hammingDist_boolFunEquivZMod2_comp {ι : Type*} [Fintype ι]
    (π : Equiv.Perm ι) (x y : ι → Bool) :
    hammingDist (boolFunEquivZMod2 ι x ∘ π) (boolFunEquivZMod2 ι y ∘ π) =
      hammingDist x y := by
  rw [Equiv.hammingDist_comp]
  exact hammingDist_comp (fun _ => boolEquivZMod2) (fun _ => boolEquivZMod2.injective)


/-- Coordinate permutation and changing bits to field elements preserve distance to a code. -/
theorem hammingDistInf_boolFunEquivZMod2_comp {ι : Type*} [Fintype ι]
    (π : Equiv.Perm ι) (w : ι → Bool) (C : Set (ι → Bool)) :
    TauCeti.hammingDistInf (boolFunEquivZMod2 ι w ∘ π)
        ((fun v => boolFunEquivZMod2 ι v ∘ π) '' C) = TauCeti.hammingDistInf w C := by
  rw [TauCeti.hammingDistInf_def, TauCeti.hammingDistInf_def, Set.image_image]
  have heq : (fun v => hammingDist (boolFunEquivZMod2 ι w ∘ π) (boolFunEquivZMod2 ι v ∘ π)) =
      hammingDist w := funext (hammingDist_boolFunEquivZMod2_comp π w)
  rw [heq]


end

end Papers.arxiv_2609_32357
