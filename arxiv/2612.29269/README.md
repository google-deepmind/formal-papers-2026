# Formalization of arXiv:2612.29269v1

> Source version formalized: `arXiv:2612.29269v1` (see [`formalization.yaml`](formalization.yaml) for machine-readable metadata).

This package formalizes *"A simple and full proof of termination of Buchholz hydras"* by Gabriel Nivasch and Lior Shiboli (`arXiv:2612.29269v1`, 17 Dec 2026) in Lean 4 (`v4.37.0`).

## Source & Attribution

- **Title:** *A simple and full proof of termination of Buchholz hydras*
- **Author(s):** Gabriel Nivasch, Lior Shiboli
- **Copyright:** Copyright © 2026 Gabriel Nivasch and Lior Shiboli (retained under CC BY 4.0).
- **Source:** [`https://arxiv.org/abs/2612.29269`](https://arxiv.org/abs/2612.29269) (`arXiv:2612.29269v1`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** These Lean 4 modules and companion `README.md` are an AI-assisted mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Formalization License:** Apache-2.0 (see [`LICENSE`](LICENSE))

## Section Map

| Paper section / result | Lean module & declarations |
| --- | --- |
| Section 1.1: Buchholz & Okada hydra definitions | [`Defs.lean`](Papers/arxiv_2612_29269/Defs.lean): `Label`, `Tree`, `Hydra`, `ProperHydra`, `BuchholzStep`, `OkadaStep`, `LevelStep`, `SpecialStep`, `Terminating`, `NoInfiniteBattle` |
| Section 2, Lemma 5 (`lem_termin_components`) | [`Termination.lean`](Papers/arxiv_2612_29269/Termination.lean): `lem_termin_components` |
| Section 2, Lemma 6 (`lem_add_root`) | [`Termination.lean`](Papers/arxiv_2612_29269/Termination.lean): `lem_add_root` |
| Section 2, Theorem 3 (`thm_main`) | [`Termination.lean`](Papers/arxiv_2612_29269/Termination.lean): `all_hydras_terminating`, `thm_main` |
| Section 3, Lemma 7 (`lem_trunk`) | [`Okada.lean`](Papers/arxiv_2612_29269/Okada.lean): `lem_trunk` |
| Section 3, Lemma 8 (`lem_lower_to_0`) | [`Okada.lean`](Papers/arxiv_2612_29269/Okada.lean): `lem_lower_to_0` |
| Section 3, Observation 9 (`obs_sim_nonzero`) | [`Okada.lean`](Papers/arxiv_2612_29269/Okada.lean): `obs_sim_nonzero_pos`, `obs_sim_nonzero_omega` |
| Section 3, Lemma 10 (`lem_sim_zero`) | [`Okada.lean`](Papers/arxiv_2612_29269/Okada.lean): `lem_sim_zero_kp`, `lem_sim_zero_root` |
| Section 3, Lemma 4 (`lem_o_to_b`) | [`Okada.lean`](Papers/arxiv_2612_29269/Okada.lean): `lem_o_to_b` |
| Package entry point | [`Main.lean`](Papers/arxiv_2612_29269/Main.lean) |

## Formalization Notes

- Hydras are represented as finite ordered lists of rooted trees (`List Tree`); all rules ignore child order, and the termination and simulation results hold for arbitrary head choices by Hercules and arbitrary replication parameters `n : ℕ`.
- Theorem 1–2 (Kirby–Paris background) and the metamathematical remark in Lemma 4 that the reduction can be carried out in `RCA_0` are not formalized inside Lean 4's type theory; the mathematical content of Lemma 4 (`lem_o_to_b`) is proved directly.
- Non-vacuity witnesses for all three label cases of `BuchholzStep` (`0`, positive finite, and `ω`) are included at the bottom of `Defs.lean`.
