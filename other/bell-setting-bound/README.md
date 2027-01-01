# Formalization of `bell-setting-bound`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.03323v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *How Many Measurement Settings Can Quantum Nonlocality Require?*, Hexagon `2612.03323v1` (17 December 2026), <https://hexagonmath.org/2612.03323v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/bell-setting-bound/tree/ab18fec137d1681a56a7152df98a306f79330061> (author-contributed Lean 4 formalization licensed under [Apache-2.0](LICENSE) in this Formal Papers package).
- **Upstream statement definitions:** Core definitions in [`Basic.lean`](Papers/bell_setting_bound/Basic.lean) adapt the statement surface from [Left to Solve PR 218028](https://github.com/lefttosolve2/open-math-agents/pull/218028) (Copyright 2026 Guillaume Baud and the Left to Solve contributors, Apache License 2.0).
- **Changes made in this port:** Converted from Lean 4 `v4.31.0` to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.bell_setting_bound`, split the large strengthening modules into files of at most 1,500 lines, camelCased underscored definition names, added docstrings and line wrapping for `mathlibStandardSet` and `runLinter`, and excluded raw manuscripts and benchmark/audit wrapper scripts.

## Main Results & Section Map

All declaration names below are relative to `Papers.bell_setting_bound.SharpBell`.

| Paper section / result | Formalized declarations | Module |
| --- | --- | --- |
| §1–2, Setting bound `K = A^X - X(A-1)`, quantum behaviors, locality on subsets, direct-sum closure, behavior coordinates | `settingBound`, `Behavior`, `IsDensityMatrix`, `IsPOVM`, `IsQuantum`, `IsLocalOn`, `isQuantum_convexComb` | [Basic](Papers/bell_setting_bound/Basic.lean), [Coords](Papers/bell_setting_bound/Coords.lean) |
| §3–4, Local polytope facet core (`X = 2` and `X ≥ 3`) and full-span deletion saturation | `span_sat_eq_top`, `facetFamilyTwo`, `facetFamilyMulti` | [FacetCore](Papers/bell_setting_bound/FacetCore.lean), [FacetTwo](Papers/bell_setting_bound/FacetTwo.lean), [FacetMulti](Papers/bell_setting_bound/FacetMulti.lean) |
| §5, Exact rational two-qubit CHSH violation and Theorem 1 (sharp quantum Bell setting bound) | `evalBell_pQTwo`, `evalBell_pQMulti`, `exists_sharp_quantum_of_facet`, `sharp_quantum_bell_setting_bound` | [RationalCHSH](Papers/bell_setting_bound/RationalCHSH.lean), [Main](Papers/bell_setting_bound/Main.lean) |
| §6, Theorems 13 & 14: optimal mixture visibility bounds (exact for `X = 2`, dual necessity and transfer identity for `X ≥ 3`) | `settingBound_eq_two_iff`, `optVis_necessity_two`, `optVis_necessity_multi`, `isLocalOn_pQTwo_two`, `optVis_exact_two`, `optVisBalanced_exact_two` | [StrengtheningVisibility1](Papers/bell_setting_bound/StrengtheningVisibility1.lean), [StrengtheningVisibilityDualTwo](Papers/bell_setting_bound/StrengtheningVisibilityDualTwo.lean), [StrengtheningVisibilityDualMulti](Papers/bell_setting_bound/StrengtheningVisibilityDualMulti.lean), [StrengtheningVisibilityPrimal1](Papers/bell_setting_bound/StrengtheningVisibilityPrimal1.lean), [StrengtheningVisibility](Papers/bell_setting_bound/StrengtheningVisibility.lean) |
| §7, Theorem 18 & Remark 19: `d = 1` locality no-go, exact-`ℚ` two-qubit `(3, 2, 2)` and two-qutrit `(2, 3, 2)` witnesses, and commutant irreducibility | `two_le_dim_of_nonlocal`, `isQuantumDim_p322`, `not_isLocalOn_p322`, `isQuantumDim_p232`, `not_isLocalOn_p232`, `commutant_alice322_eq_scalar`, `commutant_alice232_eq_scalar` | [StrengtheningWitness322](Papers/bell_setting_bound/StrengtheningWitness322.lean), [StrengtheningWitnesses](Papers/bell_setting_bound/StrengtheningWitnesses.lean) |
| §7–8, Theorem 16, Proposition 17, Lemmas 20–21, Theorem 22: reduced-support pure-state realizations, diagonal near-tightness, commutant scalar lemmas, and rank-sum inequalities | `isQuantumDim_pureState_supportMix`, `theorem16_two_pureState`, `theorem16_multi_pureState_nonlocal`, `prop17_diag_near_tight`, `lemma20_commutant_scalar`, `lemma21_surjective_block_scalar`, `theorem22_bob_rank_sum_Xge3` | [StrengtheningDimension1](Papers/bell_setting_bound/StrengtheningDimension1.lean), [StrengtheningDimension](Papers/bell_setting_bound/StrengtheningDimension.lean) |

## Formalization Notes

- **Theorem 1 local dimensions:** `sharp_quantum_bell_setting_bound` quantifies the finite local Hilbert-space dimensions existentially through `IsQuantum`; the explicit `A^X + 2` bound follows from the Section 5 direct-sum construction.
- **Optimal visibility for `X ≥ 3` (Theorems 13, 14, 16):** Both primal sufficiency and dual necessity are formalized in Lean for `X = 2` (`optVis_exact_two`, `optVisBalanced_exact_two`, `isLocalOn_pQTwo_two`). For `X ≥ 3`, Lean proves the dual upper bounds (`optVis_necessity_multi`, `optVisBalanced_necessity_multi`) and pure-state nonlocality (`theorem16_multi_pureState_nonlocal`), while the general construction of matching local models at the optimal visibility remains in the paper (and Theorem 1 still proves deletion-locality at positive visibility for all `X ≥ 2`).
- **Low-dimensional witnesses (Theorem 18 & Remark 19):** Lean verifies quantum realizability, nonlocality, and commutant irreducibility for `p322` (dimension 2) and `p232` (dimension 3); the deletion-wise local decompositions for those two concrete witnesses are checked by exact rational arithmetic outside Lean, and dimension 3 for `(2, 3, 2)` is an upper bound.
- **Irreducibility perturbation (Lemmas 20–21 & Theorem 22):** Lean proves the algebraic commutant and rank-sum cores (`lemma20_commutant_scalar`, `lemma21_surjective_block_scalar`, `theorem22_*`); the generic perturbation argument selecting an irreducible realization for arbitrary parameters remains in the paper.
