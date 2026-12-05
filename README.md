# Perron roots of reversible Markov completions

> [!IMPORTANT]
> **Author and AI disclosure.** Yale Thomas is an amateur, not a trained mathematician. This
> repository and its paper were developed with heavy AI assistance from the Gemini, Claude and
> Codex model families across conjecture development, proofs, Lean 4 formalization,
> computational verification, review across model families and writing. The paper has not
> been peer-reviewed by human mathematicians. Lean 4 checks the registered capstones with the
> standard axioms. Read every paper-only proof and every citation with that in mind.
> Yale Thomas takes responsibility for publishing the repository, its results and its text.

Given the stationary masses, mutual flows, and weights above one at `k ≥ 1` marked
states, the Perron roots of reversible completions over unrestricted hidden graphs fill
`[L, U]`. Each value occurs on at most `2k + 1` states. When the hidden mass is positive
and the quotient is connected, irreducible completions approach `U` and attain it exactly
when the holding mass is zero and all components of the upper construction have root `U`.

## Paper and explainer

- Paper [PDF](papers/reversible-perron-completion-bounds.pdf)
  ([Markdown](papers/reversible-perron-completion-bounds.md),
  [LaTeX](papers/reversible-perron-completion-bounds.tex)).
- Explainer [PDF](papers/reversible-perron-completion-bounds-explainer.pdf)
  ([Markdown](papers/reversible-perron-completion-bounds-explainer.md),
  [LaTeX](papers/reversible-perron-completion-bounds-explainer.tex)).

## Build and check

Install Git, Bash and Elan. The `lean-toolchain` file pins the Lean version.
Building PDFs and SVGs also requires Python 3, pdfLaTeX with TikZ, and Poppler.
Run from the repository root.

```sh
lake exe cache get
./scripts/check.sh
python3 -O papers/check.py
python3 papers/build.py
python3 papers/build.py --explainer
```

The Lean check treats warnings as errors and audits the axioms of all 16 registered
capstones. The Python verifier checks the paper's examples with exact and high-precision
arithmetic. The builder treats LaTeX warnings as errors.

## Lean modules and registered results

- [`Selection/TwoPeakBounds`](Minimal/Selection/TwoPeakBounds.lean): `kPeak_local_range`,
  `twoPeak_local_range`, `twoPeak_floor_gt_onePoint`, `twoPeak_floor_eq_iff`,
  `antipodalSix_attains_floor`, `directedSix_breaks_twoPeak_floor`.
- [`Selection/PeakBounds`](Minimal/Selection/PeakBounds.lean): `peak_resolvent_sandwich`,
  `peak_lower_bound_eq_iff`, `two_state_attains`, `directed_cycle_breaks_lower_bound`, with
  `two_state_lower_witness` and `existsUnique_twoPoint_root` as supporting capstones.
- [`Selection/TwoPeakReturns`](Minimal/Selection/TwoPeakReturns.lean) is supplementary:
  `twoPeak_cycleLaw_extrema`, `twoPeak_cycleLaw_strictMono`, `sixCycle_extremizers` and
  `disjointSix_breaks_extrema` extend the six-cycle example.

The paper proves the identification of the Rayleigh maximum with the Perron root, the
irreducible range and its endpoint criterion, and the entrance-rate identity for general `k`.
The disconnected example, Schur-complement floor test, and optimization with partial data
are also paper proofs. `TwoPeakReturns.lean` provides supplementary cycle results.

## License

The Lean source, scripts, and build configuration use the MIT License. The paper, explainer,
and figures use CC BY 4.0. See [LICENSE](LICENSE).
