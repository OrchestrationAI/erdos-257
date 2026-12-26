# Erdős 257 · Growing prime-factor bounds with a small radix

[Paper and proof archive](https://doi.org/10.5281/zenodo.25645461) · [Problem statement](https://www.erdosproblems.com/257) · [Research catalogue](https://github.com/OrchestrationAI/mathematics)

For an infinite set $A$ of positive integers, the sum $\sum_{d\in A}1/(b^d-1)$ is irrational for every integer $b\ge2$ if eventually $\omega(d)\le c\sqrt{\log\log\log d}$ on $A$, where $0<c<\sqrt{2/\log 2}$. Here $\omega$ counts distinct prime factors. The unrestricted question remains open.

## Check this repository

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Proof source](Proof257.lean) · [Scope and provenance](formalization.yaml)

With Git, elan and a Linux environment supporting bubblewrap, run the following commands from a fresh clone. The toolchain and Mathlib revision are pinned.

```sh
lake exe cache get
lake build
lake comparator
```

The repository ports the published development to Lean 4.37.1. Related modules are grouped into larger source files. The deliberate `sorry` placeholders in the challenge specify the comparison targets. The solution proves those statements from the proof source. Only the restricted-support result in Corollary 2, part 1 is a comparison target.

## Published proof guide

Start with `E257.Certificate.low` in `Certificate257.lean`. The certificate separates the growing-layers theorem, this corollary and a second corollary with a mixed hypothesis.

## Reproduce the published proof

Download `Erdos_257_Lean_Certificate.zip` from [Zenodo](https://zenodo.org/records/25645461) and extract it. With Git and elan installed, enter the directory containing `lakefile.toml` and run

```sh
lake exe cache get
lake build
lake env lean Certificate257.lean
```

The published sources target Lean 4.29.0 and Mathlib v4.29.0. The archive is the reference version for the paper.

## Credits

**Author and contributor** · [C. M. Hong](https://github.com/cm-hong) ([ORCID](https://orcid.org/0009-0008-3012-2822))  
**Research programme** · [OrchestrationAI.com](https://OrchestrationAI.com), Abu Dhabi, UAE  
**Research assistance** · Orchestration AI, Orly AI, Anthropic and OpenAI
