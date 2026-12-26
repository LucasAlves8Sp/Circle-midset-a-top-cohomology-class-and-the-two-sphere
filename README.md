# Circle Midsets, a Top Cohomology Class, and the Two-Sphere

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25646958.svg)](https://doi.org/10.5281/zenodo.25646958)
[![Hexagon](https://img.shields.io/badge/hexagon-2612.08155_(under_review)-9ca3af.svg)](https://hexagonmath.org/)
[![Palomar](https://img.shields.io/badge/Palomar-submitted-9ca3af.svg)](https://palomar-registry.org/)
[![Lean 4](https://img.shields.io/badge/Lean_4-main_theorem_formalized-2f6f4f.svg)](lean/)
[![CI](https://github.com/LucasAlves8Sp/Circle-midset-a-top-cohomology-class-and-the-two-sphere/actions/workflows/ci.yml/badge.svg)](https://github.com/LucasAlves8Sp/Circle-midset-a-top-cohomology-class-and-the-two-sphere/actions/workflows/ci.yml)

**Lucas Alves de Almeida** (independent researcher)

**Main result.** Let $(X,d)$ be a compact metric space with at least two points. Suppose that for every two distinct points $a,b$ the *midset* $\lbrace x\in X : d(x,a)=d(x,b)\rbrace$ is homeomorphic to a circle. Then **$X$ is homeomorphic to the two-sphere**. This answers a question of Loveland (1977). The metric is arbitrary, and connectedness is proved rather than assumed. **The theorem is formalized in Lean 4 with Mathlib**, with no added axioms, together with a separate proof of Bing's 1946 characterization of the sphere.

| | |
| --- | --- |
| Paper (PDF, 54 pages) | [`paper/circle-midsets-two-sphere.pdf`](paper/circle-midsets-two-sphere.pdf) |
| Zenodo | [doi:10.5281/zenodo.25646959](https://doi.org/10.5281/zenodo.25646959) (all versions: [10.5281/zenodo.25646958](https://doi.org/10.5281/zenodo.25646958)), published 26 December 2026 |
| Hexagon preprint | hexagon:2612.08155 [math.GN], submitted 26 December 2026, awaiting moderation |
| Palomar | submitted 26 December 2026, **not registered yet**: commit [`751bd07`](https://github.com/LucasAlves8Sp/Circle-midset-a-top-cohomology-class-and-the-two-sphere/tree/751bd07c94211bd034d8ab07859a63a1d3f06d42) (branch [`palomar`](https://github.com/LucasAlves8Sp/Circle-midset-a-top-cohomology-class-and-the-two-sphere/tree/palomar)), [verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51897786447) |
| Lean formalization | [`lean/`](lean/); main theorem `CircleMidsets.unconditional` |
| Statement to check | [`lean/Challenge.lean`](lean/Challenge.lean), 24 lines, Mathlib only |
| Dependencies | [`DEPENDENCIES.md`](DEPENDENCIES.md) |
| Review and verification | [`REVIEW_AND_VERIFICATION.md`](REVIEW_AND_VERIFICATION.md) |
| AI disclosure | [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) |

> **Status.** Preprint. No human expert has yet checked the proof. Lean confirms that the formal theorem follows from its axioms; whether it says what the paper says still needs a human reader. The work was done with extensive AI assistance.

## Abstract

The midset of two points $a,b$ of a metric space is the set of points equidistant from $a$ and $b$. We prove that a nondegenerate compact metric space in which the midset of every pair of distinct points is a simple closed curve is homeomorphic to the two-sphere, answering a question of Loveland (1977). The heart of the proof is that such a space has nonzero second Čech cohomology with coefficients in $\mathbb F_2$. To prove this we construct, without any chart or orientation, compatible nonzero local classes on one open region, and show that if the top group vanished these classes would define a mod-two index that is unchanged when two sites are exchanged while the sign of their comparison is reversed. We derive local separation bounds from the top class and construct a homeomorphism by matching finite subdivisions of Jordan regions. The Lean 4 proof constructs cohomology from ordered nerves of ball covers and proves the homeomorphism theorem directly from the metric hypotheses. We also prove Bing's characterization under the Kline hypotheses.

**Main theorems.** In A and B, $X$ is a compact metric space with at least two points, all of whose midsets are circles.

- **Theorem A.** $X$ is homeomorphic to $S^2$.
- **Theorem B.** $\check H^2(X;\mathbb F_2)\neq 0$.
- **Bing's characterization** (Corollary 11.7). A nondegenerate locally connected metric continuum that is separated by each of its simple closed curves, but by no pair of its points, is homeomorphic to $S^2$.

## How the proof works

```mermaid
flowchart LR
  H["Every midset<br/>is a circle"] --> P["X is connected and<br/>locally connected"]
  P --> T["Sweep and exchange:<br/>nonzero top class<br/>(Theorem B)"]
  T --> S["Every circle separates X;<br/>local bounds"]
  S --> M["Match subdivisions of X<br/>and the round sphere"]
  M --> A["X ≅ S²<br/>(Theorem A)"]
```

The main difficulty is that $X$ is not known in advance to have a single Euclidean chart. [`DEPENDENCIES.md`](DEPENDENCIES.md) has the detailed map, with the Lean name of each step.

## The Lean formalization

```lean
theorem CircleMidsets.unconditional {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
```

The statement uses only Mathlib definitions, so no project definition can hide an assumption. The library has about 22,700 lines in 151 modules. It uses Lean `v4.35.0-rc2` and Mathlib at the tag of the same name.

| Paper | Lean |
| --- | --- |
| Theorem A | `CircleMidsets.unconditional` |
| Theorem B | `CircleMidsets.Cech.nonvanishing` |
| Proposition 8.4: circles separate, pairs do not | `CircleMidsets.Cech.bing_premises` |
| Theorem 9.1: recognition from local separation bounds | `CircleMidsets.recognize` |
| Theorem 10.1: recognition by a minimal carrier | `CircleMidsets.Bing.sphere_iff_carrier` |
| Theorem 11.2(a): persistence on a nonseparating circle | `CircleMidsets.Bing.Mark.exposed` |
| Corollary 11.7: Bing's characterization | `CircleMidsets.bing` |
| Appendix B: cohomology of ball-cover nerves | `CircleMidsets.Cech.model` |

The [full table](REVIEW_AND_VERIFICATION.md#2-coverage-paper--lean) covers the numbered results. **Not formalized:** the Warsaw circle example and the comparison with oriented cochains in Appendix B. No formal proof uses either.

**Checks**

| Check | Result |
| --- | --- |
| Clean build, including the needed part of Mathlib from source | passed |
| Axioms | only `propext`, `Classical.choice`, `Quot.sound` |
| `lake comparator`, sandboxed | passed |
| `lake comparator --paranoid`, sandboxed | accepted by Lean's kernel, lean4lean, nanoda, con-leche and con-ron |
| Full verifier with two kernel replays of all 151 modules | passed |
| Altered statements and proofs (negative controls) | rejected, as they should be |
| GitHub Actions: build, sandboxed Comparator with every kernel, negative control, full verifier | [passed](https://github.com/LucasAlves8Sp/Circle-midset-a-top-cohomology-class-and-the-two-sphere/actions/runs/51896793084), 26 December 2026 |

Details, logs and limits are in [`REVIEW_AND_VERIFICATION.md`](REVIEW_AND_VERIFICATION.md).

## Contents

| Path | Description |
| --- | --- |
| [`paper/`](paper/) | The paper: PDF and LaTeX source |
| [`lean/`](lean/) | Lean project; start with [`lean/README.md`](lean/README.md) |
| [`DEPENDENCIES.md`](DEPENDENCIES.md) | Pinned packages, tools, reused code and theorem dependencies |
| [`REVIEW_AND_VERIFICATION.md`](REVIEW_AND_VERIFICATION.md) | Coverage of the paper, checks performed, known limits |
| [`verification/`](verification/) | Recorded output of the checks |
| [`tools/`](tools/) | Supplementary checking scripts (`nanoda.json` is a configuration file for them) |
| [`reports/`](reports/) | AI audits, in date order |
| [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) | How AI systems were used |
| [`LICENSE.md`](LICENSE.md) | CC BY 4.0 for the paper and documents; Apache-2.0 for the code |

## Building

**Lean.** Install [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake exe cache get                                            # packages and prebuilt Mathlib
lake build CircleMidsets Challenge Solution +CircleMidsets.Deps
lake comparator --config comparator.json                      # needs bubblewrap
python3 verify.py --output ../my-run                          # full verifier, about 25 minutes
```

**Paper.** In `paper/`, run `latexmk -pdf circle-midsets-two-sphere.tex`.

## Related work by the author

- [Sphere recognition from spherical midsets](https://github.com/LucasAlves8Sp/Sphere-Recognition-from-Spherical-Midsets-Manifolds-Polyhedra-and-subcontinua-of-surfaces) ([doi:10.5281/zenodo.25200290](https://doi.org/10.5281/zenodo.25200290)): manifolds, polyhedra and subcontinua of surfaces. This project reuses part of its Lean code.
- [The double midset conjecture for metric continua](https://github.com/LucasAlves8Sp/Double-midset-conjecture-for-metric-continua) ([doi:10.5281/zenodo.24447757](https://doi.org/10.5281/zenodo.24447757)): the one-dimensional analogue, where every midset has two points.

## How to cite

Lucas Alves de Almeida, *Circle midsets, a top cohomology class, and the two-sphere*, preprint, Zenodo, 2026. [doi:10.5281/zenodo.25646958](https://doi.org/10.5281/zenodo.25646958).

This DOI always resolves to the latest version. Version 1 is [10.5281/zenodo.25646959](https://doi.org/10.5281/zenodo.25646959). Also submitted to Hexagon as hexagon:2612.08155 (awaiting moderation).

```bibtex
@misc{AlvesdeAlmeida2026circlemidsets,
  author    = {Alves de Almeida, Lucas},
  title     = {Circle midsets, a top cohomology class, and the two-sphere},
  year      = {2026},
  publisher = {Zenodo},
  note      = {Preprint},
  doi       = {10.5281/zenodo.25646958},
  url       = {https://doi.org/10.5281/zenodo.25646958}
}
```
