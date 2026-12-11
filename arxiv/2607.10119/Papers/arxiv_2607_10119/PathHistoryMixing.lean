module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.Mixing
public import Papers.arxiv_2607_10119.PathStatisticHistory
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

/-!
# WSK iterates as mixtures over finite color-pair histories
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability Cslib.Probability.PMF

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
variable {G : SimpleGraph V} [Fintype (WSKColorPair C)] [Nonempty (WSKColorPair C)]

private theorem wskMarkovChain_eq_colorPair_mixture (hq : 2 ≤ Fintype.card C) (σ : G.Coloring C) :
    (wskMarkovChain G hq) σ =
      (uniformOfFintype (WSKColorPair C)).bind (wskColorPairKernel σ) := by
  ext τ
  change wskKernel hq σ τ = _
  rw [wskKernel_apply, PMF.bind_apply]
  simp only [Nat.card_eq_fintype_card, uniformOfFintype_apply]

/-- The WSK law after a fixed number of updates is the mixture of the conditional laws
over uniform independent color-pair histories. -/
theorem wskMarkovChain_pow_eq_uniformHistory (hq : 2 ≤ Fintype.card C) (σ : G.Coloring C) (t : ℕ) :
    ((wskMarkovChain G hq) ^ t) σ =
      (uniformOfFintype (Fin t → WSKColorPair C)).bind
        (fun η ↦ wskColorPairHistory σ (List.ofFn η)) := by
  let A := WSKColorPair C
  induction t with
  | zero =>
    simp only [pow_zero, MarkovChain.one_apply, List.ofFn_zero, wskColorPairHistory, List.foldl_nil,
      PMF.bind_const]
  | succ t ih =>
    let M := uniformOfFintype (Fin t → A)
    let U := uniformOfFintype A
    let K (η : Fin t → A) := wskColorPairHistory σ (List.ofFn η)
    have hpow : ((wskMarkovChain G hq) ^ (t + 1)) σ =
        M.bind (fun η ↦ U.bind (fun S ↦ (K η).bind (fun τ ↦ wskColorPairKernel τ S))) := by
      rw [MarkovChain.pow_succ_apply, ih, PMF.bind_bind]
      change M.bind (fun η ↦ (K η).bind (wskMarkovChain G hq)) = _
      congr 1
      funext η
      have hw : (⇑(wskMarkovChain G hq) : G.Coloring C → PMF (G.Coloring C)) =
          fun τ ↦ U.bind (wskColorPairKernel τ) :=
        funext (wskMarkovChain_eq_colorPair_mixture hq)
      rw [hw]
      exact PMF.bind_comm (K η) U (fun τ S ↦ wskColorPairKernel τ S)
    rw [hpow]
    let e : ((Fin t → A) × A) ≃ (Fin (t + 1) → A) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ ↦ A))
    have he (η : Fin t → A) (S : A) : List.ofFn (e (η, S)) = List.ofFn η ++ [S] := by
      change List.ofFn (Fin.snoc η S) = _
      rw [List.ofFn_succ']
      simp [List.concat_eq_append]
    rw [← uniformOfFintype_map_equiv e, ← uniformOfFintype_prod, PMF.bind_map, PMF.bind_bind]
    change M.bind (fun η ↦ U.bind (fun S ↦ (K η).bind (fun τ ↦ wskColorPairKernel τ S))) =
      M.bind _
    congr 1
    funext η
    rw [PMF.bind_map]
    congr 1
    funext S
    change ((K η).bind fun τ ↦ wskColorPairKernel τ S) =
      wskColorPairHistory σ (List.ofFn (e (η, S)))
    rw [he]
    simp only [wskColorPairHistory, List.foldl_append, List.foldl_cons, List.foldl_nil, K]

end

end Papers.arxiv_2607_10119
