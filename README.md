# Halving the conjectured LCM for distinct covering systems of minimum modulus 11

**Daniel Cahill** · [Preprint](https://aixiv.online/abs/2612.11778v1) · [Statement](Challenge.lean) · [Proof](Solution.lean)

Two distinct lists of 278 congruences cover every integer with distinct moduli, minimum modulus 11 and least common multiple 1,663,200. This is half the proposed minimum of 3,326,400.

## What the proof covers

The comparison proves existence of two unequal normalized lists with these properties. It gives an upper bound and does not determine the true minimum or decide the conjectured values at 8, 9 or 10.

- `Zhang.smaller_lcm` — Two witnesses for minimum modulus 11

## Proof outline

The solution checks literal witnesses and covering trees. The universal divisibility condition identifies the LCM. The compared theorem packages the witnesses existentially and includes the strict numerical comparison.

## Sources and earlier work

- [Zhang, Definition 1 and Conjecture 1](https://arxiv.org/abs/2611.01282v1). Specifies the exact minimum modulus.
- [Earlier Lean work](https://aixiv.online/src/2612.11778v1). Port of the Lean 4.19.0 standalone proof with updated integer lemmas. The named witnesses in the original proof supply the existential theorem.
- [Earlier Lean work](https://aixiv.online/src/2612.11772v1). The earlier Klein development supplied general integer and tree lemmas. The witnesses here are for Zhang.

## Reproduction

Lean 4.37.1 with its standard library. Use the pinned toolchain and committed Lake manifest. With Lean installed, run the following from the repository root on Linux with bubblewrap available.

```sh
lake build
lake comparator --config comparator.json
```

The statement in `Challenge.lean` has deliberate proof placeholders. It imports no project code. The separate `Solution.lean` supplies complete proofs and prints their axiom dependencies. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

Local builds and Comparator checks passed with the Lean and Nanoda kernels on macOS, where the Linux sandbox was unavailable. The [Comparator configuration](comparator.json) lists the claims being compared. Local checks do not constitute Palomar registration.

## Authorship and licence

OpenAI systems contributed to the search, proof, formalization, checks and writing. OpenAI Codex (GPT-6) ported the proof to Lean 4.37.1, prepared the standalone statement and ran local checks. Daniel Cahill directed the research. No independent human peer review or priority determination is claimed.

[MIT](LICENSE), copyright 2026 Daniel Cahill. Cited works and dependencies retain their own licences.
