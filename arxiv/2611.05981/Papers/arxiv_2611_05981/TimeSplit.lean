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

public import Papers.arxiv_2611_05981.TimeRank

/-!
# Reading consecutive blocks of bits at computed offsets
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open FairBits

/-- A parser computes its input length and works in every extended input context. -/
structure Decoder (Γ : World) {a : Γ → ℕ} {A : Γ → Type} [∀ i, Store (A i)]
    (e : ∀ i, Block (a i) ≃ A i) : Prop where
  length : Fast Γ a
  apply : ∀ {Δ : World} (ρ : Access Δ Γ) (w : ∀ i, Block (a (ρ i))),
    Fast Δ w → Fast Δ (fun i ↦ e (ρ i) (w i))

namespace Decoder

variable {Γ : World} {a b d : Γ → ℕ} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {e : ∀ i, Block (a i) ≃ A i} {f : ∀ i, Block (b i) ≃ B i}

theorem block (ha : Fast Γ a) :
    Decoder Γ (fun i ↦ Equiv.refl (Block (a i))) :=
  ⟨ha, fun _ _ hw ↦ hw⟩

theorem bit (Γ : World) :
    Decoder Γ (fun _ ↦ Equiv.funUnique (Fin 1) Bool) := by
  refine ⟨Fast.nat _ 1, ?_⟩
  intro Δ ρ w hw
  exact hw.lookup (a := fun _ ↦ (0 : Fin 1)) (Fast.nat _ 0)

theorem split (he : Decoder Γ e) (hf : Decoder Γ f) :
    Decoder Γ (fun i ↦ splitBits (e i) (f i)) := by
  refine ⟨he.length.add hf.length, ?_⟩
  intro Δ ρ w hw
  have hl := (he.length.along ρ).array
    (fun i v ↦ w i (Fin.castAdd (b (ρ i)) v)) fun σ v hv ↦
      (hw.along σ).lookup (a := fun i ↦ Fin.castAdd (b (ρ (σ i))) (v i)) hv.index
  have hr := (hf.length.along ρ).array
    (fun i v ↦ w i (Fin.natAdd (a (ρ i)) v)) fun σ v hv ↦
      (hw.along σ).lookup (a := fun i ↦ Fin.natAdd (a (ρ (σ i))) (v i))
        ((he.length.along (ρ.comp σ)).add hv.index)
  exact (he.apply ρ _ hl).pair (hf.apply ρ _ hr)

theorem rows (he : Decoder Γ e) (hd : Fast Γ d) :
    Decoder Γ (fun i ↦ rowsBits (e i) (d i)) := by
  refine ⟨hd.mul he.length, ?_⟩
  intro Δ ρ w hw
  refine (hd.along ρ).array _ ?_
  intro Λ σ j hj
  refine he.apply (ρ.comp σ) (fun i v ↦ w (σ i) (finProdFinEquiv (j i, v))) ?_
  refine (he.length.along (ρ.comp σ)).array _ ?_
  intro Ω τ v hv
  exact (hw.along (σ.comp τ)).lookup
    (a := fun i ↦ finProdFinEquiv (j (τ i), v i))
    (hv.index.add ((he.length.along ((ρ.comp σ).comp τ)).mul (hj.index.along τ)))

end Decoder

end

end

end Papers.arxiv_2611_05981.Time
