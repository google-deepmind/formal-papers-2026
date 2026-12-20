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

public import Papers.arxiv_2611_05981.TimeWalk
public import Papers.arxiv_2611_05981.TimeJoin
public import Papers.arxiv_2611_05981.TimeVerify
public import Papers.arxiv_2611_05981.TimeRepair
public import Papers.arxiv_2611_05981.ConnectivityExecute

/-!
# Uniform running time of the algorithm on explicit draws and schedules
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open Connectivity LocalRepair ConnectAlgorithm Spread Augmentation

variable {Γ : World} {n k m : Γ → ℕ}
  {d a : ∀ i, FormulaDraw (n i) (k i) (m i)} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, RandomClause (n i) (k i)} {S : ∀ i, Multiset (RandomClause (n i) (k i))}
variable {limit b t : Γ → ℕ} {u : ∀ i, Schedule (n i) (t i)}

theorem Fast.candidate (hd : Fast Γ d) (ha : Fast Γ a) (hx : Fast Γ x) (hz : Fast Γ z)
    (hu : Fast Γ u) (hb : Fast Γ b) (hc : Fast Γ limit)
    (hk : Small Γ (fun i ↦ (k i + 1) ^ limit i)) :
    Fast Γ (fun i ↦ ConnectAlgorithm.candidate (ruleWith (limit i)) (b i)
      (d i) (a i) (x i) (z i) (u i)) := by
  have hs := hx.augmented hz hd ha
  let y (i : Γ) := multisetTerminal
    (Augmentation.augmented (x i) (z i) (d i) (a i))
    (x i) (z i) (b i) (List.ofFn (u i))
  have hy : Sequence Γ y := hs.terminals hx hz hb hu.ofFn
  let call (i : Γ) (j : ℕ) := ruleWith (limit i)
    (Augmentation.augmented (x i) (z i) (d i) (a i))
    (Spread.interpolate (x i) (z i) (b i) j) (y i j)
  have hf : Calls Γ call := by
    intro Δ ρ j W hj hW
    have hi := (hx.along ρ).interpolate (hz.along ρ) (hb.along ρ) hj
    exact (hs.along ρ).rule hi (hy ρ j hj) hW (hc.along ρ) (hk.along ρ)
  have hl := (hs.walk hx hx hu.ofFn).snd
  have hr := (hs.walk hz hz hu.ofFn).snd
  unfold ConnectAlgorithm.candidate
  exact hx.dim.join (x := y) (f := call) hd.formula hb hy hf hl hr

theorem Fast.execute (hd : Fast Γ d) (ha : Fast Γ a) (hx : Fast Γ x) (hz : Fast Γ z)
    (hu : Fast Γ u) (hb : Fast Γ b) (hc : Fast Γ limit)
    (hk : Small Γ (fun i ↦ (k i + 1) ^ limit i)) :
    Fast Γ (fun i ↦ Connectivity.execute (limit i) (b i) (d i) (a i) (x i) (z i) (u i)) := by
  have hp := hd.candidate ha hx hz hu hb hc hk
  have he := hd.formula.greedy hd.dim.univFin hz (hx.distance hz) hx
  have ht := ((Fast.nat Γ 2).mul hu.dim).add (((Fast.nat Γ 2).mul hb).mul hx.dim)
  unfold Connectivity.execute connect
  refine (hd.dim.eq (Fast.nat _ 0)).ite he (hp.bindOption _ ?_)
  intro Δ ρ w hw _
  have hv := (hd.formula.along ρ).verify (hx.along ρ) (hz.along ρ) hw
  exact ((hw.length.le (ht.along ρ)).and hv).ite hw.some (Fast.none _ _)

end

end

end Papers.arxiv_2611_05981.Time
