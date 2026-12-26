# Dependencies

What is needed to build and check this project, and what each main theorem relies on.

## 1. Lean and its packages

Everything is pinned. Lake installs the packages from [`lean/lake-manifest.json`](lean/lake-manifest.json); nothing has to be downloaded by hand.

**Lean:** `leanprover/lean4:v4.35.0-rc2`, commit [`11acb17`](https://github.com/leanprover/lean4/commit/11acb17ec6b07a8f9e9173e6845197929540936b), from [`lean/lean-toolchain`](lean/lean-toolchain).

**Direct dependency:** Mathlib only, from [`lean/lakefile.toml`](lean/lakefile.toml).

| Package | Pinned commit | Needed by | Licence |
|---|---|---|---|
| [mathlib4](https://github.com/leanprover-community/mathlib4) | [`0653561`](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55) (tag `v4.35.0-rc2`) | this project | Apache-2.0 |
| [batteries](https://github.com/leanprover-community/batteries) | [`ed9b316`](https://github.com/leanprover-community/batteries/tree/ed9b316aabe389fec1ef43c3326ab48c7e59be42) | Mathlib | Apache-2.0 |
| [aesop](https://github.com/leanprover-community/aesop) | [`75d936c`](https://github.com/leanprover-community/aesop/tree/75d936c7af167cc93fac0d31237682fc2204591d) | Mathlib | Apache-2.0 |
| [quote4 (Qq)](https://github.com/leanprover-community/quote4) | [`786b7ac`](https://github.com/leanprover-community/quote4/tree/786b7acdca7eb4e9c76c5d1d5bd810e7e5c56334) | Mathlib | Apache-2.0 |
| [ProofWidgets4](https://github.com/leanprover-community/ProofWidgets4) | [`4c70ac0`](https://github.com/leanprover-community/ProofWidgets4/tree/4c70ac059693669e5756e32a7a94b57ee1e99dc5) | Mathlib | Apache-2.0 |
| [plausible](https://github.com/leanprover-community/plausible) | [`e509482`](https://github.com/leanprover-community/plausible/tree/e50948299c4dc4a4c21b1c34b6a6a4fddc19f912) | Mathlib | Apache-2.0 |
| [import-graph](https://github.com/leanprover-community/import-graph) | [`10930f8`](https://github.com/leanprover-community/import-graph/tree/10930f8138f0462dbd744a91fc03a16fae0e046f) | Mathlib | Apache-2.0 |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient) | [`95e037b`](https://github.com/leanprover-community/LeanSearchClient/tree/95e037bfdc31d3916ac615446847fb01960e2719) | Mathlib | Apache-2.0 |
| [lean4-cli](https://github.com/leanprover/lean4-cli) | [`2842b98`](https://github.com/leanprover/lean4-cli/tree/2842b9871b04862f944c032e34052cb9448ccb71) | Mathlib | MIT |

The package sources are not copied into this repository. That is the usual Lean practice, and Palomar requires that build products stay out.

```sh
cd lean
lake exe cache get     # downloads the packages and prebuilt Mathlib files
lake build
```

## 2. Reused Lean code

The folder [`lean/CircleMidsets/Vendor/`](lean/CircleMidsets/Vendor/) is adapted from the author's earlier project, [Sphere recognition from spherical midsets](https://github.com/LucasAlves8Sp/Sphere-Recognition-from-Spherical-Midsets-Manifolds-Polyhedra-and-subcontinua-of-surfaces) (Lean code under Apache-2.0). It supplies definitions, connectedness, local connectedness and classical facts about arcs. It is included here, so the other repository is not needed for the build.

## 3. Tools

| Tool | Used for | Required? |
|---|---|---|
| [elan](https://github.com/leanprover/elan), Git | installing Lean and the packages | yes |
| Python 3.11 or later, standard library only | `lean/verify.py` and `tools/` | for the checks |
| [Bubblewrap](https://github.com/containers/bubblewrap) | sandbox for `lake comparator` | for Comparator |
| `leanchecker`, `leanexport`, `lean4lean`, `nanoda_bin`, `con-ron`, `con-leche` | kernel replay and independent checkers | shipped with Lean `v4.35.0-rc2` |
| pdfLaTeX (TeX Live) | building the paper | for the paper |

Main LaTeX packages: `amsart`, `amsmath`, `amssymb`, `mathtools`, `microtype`, `lmodern`, `geometry`, `tikz`, `enumitem`, `xurl`, `array`, `hyperref`. The bibliography is inline.

## 4. What the theorems depend on

An arrow points from a result to one that uses it. Names are in the namespace `CircleMidsets`.

```mermaid
flowchart TD
  ML[Mathlib] --> V["Vendor: point-set topology<br/>from the earlier project"]
  ML --> M["Cech.model<br/>laws C1–C6 on ball-cover nerves<br/>Appendix B"]
  V --> B["Cech.nonvanishing<br/>Theorem B: nonzero top class<br/>Sections 3–7"]
  M --> B
  B --> S["Cech.separation<br/>every circle separates<br/>Section 8"]
  S --> C["Bing.criteria<br/>local separation bounds<br/>Section 9"]
  C --> R["recognize<br/>Theorem 9.1"]
  U["Bing.uniformize<br/>matching subdivisions<br/>Theorem 9.10"] --> R
  RD["Bing.round<br/>the round sphere qualifies"] --> R
  C --> A["unconditional<br/>Theorem A"]
  R --> A
  X["Bing.Mark.expose<br/>nonseparating circle<br/>Theorem 11.2(a)"] --> K["Bing.cuts_of_kline<br/>local bounds under the Kline hypotheses"]
  K --> BI["bing<br/>Bing's characterization<br/>Corollary 11.7"]
  R --> BI
```

- **Theorem A does not use Bing's theorem.** `bing` and all of Section 11 are absent from its dependency closure.
- **Bing's theorem does not use Theorem A.** It does use `recognize`, whose check of the *round* target sphere relies on the midset argument.
- **No theorem depends on itself.** The closures were computed twice, by the project's own tool ([`verification/dependency-review.txt`](verification/dependency-review.txt)) and by a separate parser of the exported kernel terms ([`verification/ai-referee/closures.log`](verification/ai-referee/closures.log)).

| Result | Project constants used | Modules |
|---|---:|---:|
| `unconditional` (Theorem A) | 1,073 | 103 |
| `bing` (Bing's characterization) | 1,408 | 139 |
| `Cech.nonvanishing` (Theorem B) | 809 | 78 |
| `Cech.model` (cohomology) | 136 | 10 |

**Axioms:** `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean, and no others.
