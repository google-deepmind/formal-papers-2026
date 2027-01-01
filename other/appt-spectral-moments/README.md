# Formalization of `appt-spectral-moments`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.05292v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Sharp Spectral Moments for Absolutely PPT Qutrit–Qudit States*, Hexagon `2612.05292v1` (21 December 2026), <https://hexagonmath.org/2612.05292v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/appt-spectral-moments/tree/dbaa12c30323a2c845c8b9e7432143196b185ff9> (author-contributed Lean 4 formalization licensed under [Apache-2.0](LICENSE) in this Formal Papers package).
- **Changes made in this port:** Converted from Lean 4 `v4.31.0` to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.appt_spectral_moments`, removed all `set_option` directives, split large engine/data/switching files to stay within the 1,500-line limit, formatted long lines and docstrings for `mathlibStandardSet` and `runLinter`, and excluded raw manuscripts and verification scripts from Git.

## Main Results & Section Map

All declaration names below are relative to `Papers.appt_spectral_moments.APPTAllP`.

| Paper section / result | Formalized declarations | Module |
| --- | --- | --- |
| §1–2, Boundary-spectrum definitions, matrix tests `L₁`/`L₂`, six linear cuts, candidate families | `isOrdered`, `L1`, `L2`, `cut1`–`cut6`, `firstMoment`, `ratioMoment`, `apptBound`, `renyiEntropy` | [Defs](Papers/appt_spectral_moments/Defs.lean) |
| §2, Six-stage Motzkin–Burger cone generation (`C₅` with 85 rays, `C₆` with 131 rays) | `five_cut_cone_generated`, `six_cut_cone_generated`, `rays5_length`, `rays6_length` | [ConeClip](Papers/appt_spectral_moments/ConeClip.lean), [ConeClipFast](Papers/appt_spectral_moments/ConeClipFast.lean), [ConeGen](Papers/appt_spectral_moments/ConeGen.lean) |
| §3, Order-2 excess-square master lemma & Bernstein polynomial certificate verifier | `order2_excessSq_master`, `checkBernPoly` | [BernsteinCert](Papers/appt_spectral_moments/BernsteinCert.lean), [Order2Master](Papers/appt_spectral_moments/Order2Master.lean) |
| §3, Exceptional ray `R₅` domination for all real `p ≥ 2` | `rayR5_dominated_all_p` | [Ray5](Papers/appt_spectral_moments/Ray5.lean) |
| §1 & §3, Theorem 1.1: universal all-`p` (`p ≥ 2`) ray domination, spectral moment upper bound, Rényi entropy lower bound, and attainability | `all_C6_rays_dominated_all_p`, `K6_spectrum_moment_bound_all_p`, `L1_psd_spectrum_moment_bound_all_p`, `L1_psd_renyi_entropy_lower_bound_all_p`, `firstSpec_valid_and_L1_L2_psd`, `ratioSpec_valid_and_L1_L2_psd` | [AllRaysEngine](Papers/appt_spectral_moments/AllRaysEngine.lean), [AllRays](Papers/appt_spectral_moments/AllRays.lean) |
| §4, Switching threshold `G(p)`, finite-`p` bounds, continuous & discrete switching asymptotics, adjacent-tie exclusion, and exact thresholds for `p = 2..10` | `GEnv_asymptotic`, `switching_asymptotic`, `continuous_switching_asymptotic`, `discrete_switching_asymptotic`, `ratioMoment_no_adjacent_tie_int`, `exact_switch_p2`–`exact_switch_p10` | [SwitchingBase](Papers/appt_spectral_moments/SwitchingBase.lean), [Switching](Papers/appt_spectral_moments/Switching.lean) |
| §2 & §5, Sharpness obstructions: 5-cut failure (`z*`) below/above `p = 2` and rank-deficient APPT spectrum beating both families near `p → 1⁺` | `zStar_in_C5`, `zStar_violates_cut6`, `zStar_beats_APPT_below_p2`, `zStar_beats_APPT_above_p2`, `rankDef9_L1_L2_psd`, `rankDef9_beats_two_families_near_1` | [Sharpness](Papers/appt_spectral_moments/Sharpness.lean) |

## Formalization Notes

- **Spectral domain vs. global-unitary APPT:** The Lean theorems formalize the spectral optimization problem directly from the PSD conditions `L₁ ≽ 0` and `L₂ ≽ 0` (the upper bound uses only `L₁ ≽ 0`, while both candidate families satisfy `L₁ ≽ 0` and `L₂ ≽ 0`). Hildebrand's spectral characterization of APPT states and Tran's absolute-separability criterion are cited external results outside Lean.
- **Indexing convention:** Boundary eigenvalues are indexed by `Fin 9` (`0..8`) rather than `1..9` as in the paper.
- **Integer switching table & ties:** Lean certifies exact switching dimensions for integer orders `p = 2..10` (`exact_switch_p2`–`exact_switch_p10`) and rules out adjacent multiplicity ties for all integers `p ≥ 2` (`ratioMoment_no_adjacent_tie_int`). Orders `11..20` in the paper's table and the countability argument for real-order ties are outside Lean.
- **Low-order counterexamples:** `Sharpness` formalizes the 5-cut failure witness `z*` (both below and above `p = 2`) and the genuine `3 ⊗ 3` rank-deficient APPT witness near `p = 1`; the paper's additional `3 ⊗ 4` and `3 ⊗ 5` examples are outside Lean.
