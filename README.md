# Fermat's Last Theorem | Elementary approach

[Read the manuscript (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Lean sources](lean/)

**Research draft, December 15, 2026.** The paper proposes an elementary argument for Fermat's Last Theorem. Independent verification is incomplete. The manuscript includes an AI authorship disclosure on its first page.

**Lean formalization paused.** I have paused work on the Lean proofs because I currently lack the AI tokens needed to complete the formalization. The [formalization status](#formalization-status) below describes what remains open, including Proposition 21.5.

## Acknowledgments

We thank OpenAI for publishing the mathematical arguments and [Lean sources](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) on which this project builds. The manuscript reworks the equal-exponent case of [*Beal's conjecture and primes of order three*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf). Its approach to heights and simultaneous comparison draws on two further OpenAI preprints from the December 14, 2026 release.

- [*Absolute spectral height inequalities on the projective line*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
- [*Simultaneous adelic comparison and arithmetic tensor geometry*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)

OpenAI's [formalization guide](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) describes a Lean proof of Fermat's Last Theorem via Beal's conjecture. That proof does not verify the separate argument in Proposition 21.5 of this independent draft.

## Formalization status

The Lean work focuses on Propositions 8.7 and 21.5. The equal-exponent argument in Proposition 21.5 remains open in this project. In particular, the local comparisons still need to be established on a common tree with the specified records retained. Checking individual declarations does not establish the manuscript's main claim.

- [Recovery87](lean/Recovery87.lean) and [OAIBridge87](lean/OAIBridge87.lean) cover parts of the four-terminal argument.
- [PrimeChange215](lean/PrimeChange215.lean) bounds the cost of changing a duplicate letter by the net cost of an indicator. The price bound for that indicator in the required backgrounds still needs a proof.
- [PrimeJoint215](lean/PrimeJoint215.lean), [PrimeFresh215](lean/PrimeFresh215.lean) and [PrimeWindow215](lean/PrimeWindow215.lean) passed an interactive trial. Standalone verification of this last batch was interrupted.
- [OAIBridge215](lean/OAIBridge215.lean) is a separate exploration of upstream results. The default verifier excludes it.

## Checking the snapshot

The default [verifier](lean/verify.mjs) selects 181 of the 182 local Lean files. To inspect the local import graph and external module names with Node.js, run this from the repository root.

```sh
node lean/verify.mjs upstream --list
```

Full checks require Lean 4.34.1, Lake and the external sources. The repository records their versions and omits the dependency trees and build products. For a fresh environment, place `lean/OAI` from [openai/math at the pinned revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) at `upstream/OAI`. Place each dependency from [dependencies.json](upstream/UPSTREAM/dependencies.json) at `upstream/vendor/<name>` at its listed `rev`. The [Git object index](upstream/UPSTREAM/GIT-BLOBS.tsv) records the upstream selection used in development.

With those sources in place, the first command below checks a single target and its imports. The second runs the default selection. An existing prepared `OAI-FLT-with-Mathlib` directory can also be used in place of `upstream`.

```sh
node lean/verify.mjs upstream PrimeWindow215.lean
node lean/verify.mjs upstream
```

The verifier prints a temporary output directory containing logs and `audit.json`. It checks the axiom reports for the declarations named by `#print axioms` in each selected file. The `--list` option only enumerates imports.
