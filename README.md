# Lichtman's Bilinear Estimate at Shift 2 in Lean 4, from GRH and Lemma A.1 of Lü–Wang–Wu, with Twin Primes under a Long Elliott–Halberstam Hypothesis

**Author:** Leonardo Arzeno ([ORCID: 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))

Version 1.1.0, December 14, 2026: the Lean 4 sources (unchanged since version 1.0.0) and the
preprint that describes them, in `paper/`.

**Zenodo:** all versions [10.5281/zenodo.25206945](https://doi.org/10.5281/zenodo.25206945).

| Version | DOI | Files |
| --- | --- | --- |
| 1.1.0 | [10.5281/zenodo.25208020](https://doi.org/10.5281/zenodo.25208020) | the preprint, PDF and LaTeX source (the files of `paper/` at commit [`cecb2299c147`](https://github.com/LeonardoArzeno/lichtman-bilinear-shift2-lean4/tree/cecb2299c1478f3652d548fcd6632acddca9aadb)), and the zip of version 1.0.0 |
| 1.0.0 | [10.5281/zenodo.25206946](https://doi.org/10.5281/zenodo.25206946) | `README.md` and a zip that is `git archive` of commit [`260adcb6bb9e`](https://github.com/LeonardoArzeno/lichtman-bilinear-shift2-lean4/tree/260adcb6bb9e37b30859e2a9d97b5730008cf850) of this repository |

| Zenodo file | Size (bytes) | md5 | Versions |
| --- | --- | --- | --- |
| `Lichtman_Bilinear_Shift2_Lean4.pdf` | 653183 | `8ab3307f341588a79b32f234e060ddd0` | 1.1.0 |
| `Lichtman_Bilinear_Shift2_Lean4.tex` | 37991 | `adc254b36e53d9d9299964fb46534751` | 1.1.0 |
| `Lean4_sources_h1_lichtman_v1.0.0.zip` | 912919 | `7a953761cea40c7ef478ae99ba3dadc5` | 1.0.0 and 1.1.0 |
| `README.md` | 7961 | `1725c5699c3b36e5159d66c579460106` | 1.0.0 |

This development continues
[The Leak Bound for the Twin-Prime Sum in Lean 4](https://doi.org/10.5281/zenodo.25150768)
(version 1.1.0), where the bilinear estimate `BilinearLichtman` (hypothesis H1) was an explicit
hypothesis. Here `BilinearLichtman` is derived in Lean from two hypotheses: the generalized Riemann
hypothesis for primitive Dirichlet characters, and Lemma A.1 of Lü–Wang–Wu. The derivation follows
Sections 6–11 of J. D. Lichtman, arXiv:2611.28392, at shift 2.

## Changes in version 1.1.0

- Added the preprint `paper/Lichtman_Bilinear_Shift2_Lean4.pdf` (10 pages) and its LaTeX source
  `paper/Lichtman_Bilinear_Shift2_Lean4.tex`. It states the theorems, follows the proof through
  Lichtman's Sections 6–11 at shift 2, and lists which steps are Lean theorems and which are
  hypotheses.
- The Lean files, `compila_tudo.sh` and `compila_tudo.log` are unchanged.

## What is proved

All statements below are Lean 4 theorems, with no `sorry`. They depend only on the axioms
`propext`, `Classical.choice` and `Quot.sound`. Every hypothesis is an explicit Lean proposition in
the statement of the theorem. None of them is an axiom.

| Lean theorem (file) | Statement | Hypotheses |
| --- | --- | --- |
| `prop81_de_GRH` (`h1_lichtman/H1GRHProp81.lean`) | `Prop81 ζ`: Lichtman's Proposition 8.1, cancellation in the Dirichlet polynomials `Σ_{D≤d≤2D} μ(d)·1[d is z-rough]·χ(d)·d^(−it)` (`z = exp((log x)^ζ)`, `χ` mod `q ≤ (log x)^B`, `\|t\| ≤ x^C`) | `GRH`, `0 < ζ < 1` |
| `maiores_de_GRH` (same file) | `MaioresArcos α β ζ eta0`: the major-arc estimate, Lichtman's Proposition 8.2 at shift 2 | `GRH`, `0 < α`, `β < 1`, `0 < ζ < 1` |
| `menores_de_lemaA1` (`h1_lichtman/H13Menores.lean`) | `MenoresReduzida α β ζ η`: the minor-arc estimate, Lichtman's Proposition 9.1 in the reduced form (9.4), at shift 2 | `LemaA1 C₁` with `C₁ ≥ 0`, `η` a dyadic partition of unity, `0 < α < β < 1/2`, `β < ζ` |
| `bilinear_de_arcos` (`h1_lichtman/H1Final.lean`) | `BilinearLichtman α β ζ` from the two arc estimates (Lichtman's Lemma 6.2 and Section 6 at shift 2) | `MaioresArcos`, `MenoresReduzida`, partition of unity, `0 < α`, `β < 1` |
| `bilinear_de_GRH_A1` (`h1_lichtman/H1GRHA1.lean`) | `BilinearLichtman α β ζ` (hypothesis H1 of the leak bound) | `GRH`, `LemaA1 C₁` with `C₁ ≥ 0`, `0 < α < β < 1/2`, `β < ζ < 1` |
| `gemeos_de_GRH_A1` (same file) | for every `M` there is a prime `p ≥ M` with `p + 2` prime | `EHLonga c`, `GRH`, `LemaA1 C₁` with `C₁ ≥ 0`, `BVMoebius`, `0 < c < 1/6` |
| `assintotica_de_GRH_A1` (same file) | `\|Σ_{n≤N} Λ(n)Λ(n+2) − 𝔖N\| ≤ ηN` for every `η > 0` and all large `N` | same as above |

The hypotheses:

- `GRH` (`h1_lichtman/H1GRHBase.lean`): for every `q ≥ 1` and every primitive Dirichlet character `χ`
  mod `q`, every zero of `L(s, χ)` other than the trivial zeros has real part `1/2`. The Lean
  statement is that of `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in the repository
  [openai/math](https://github.com/openai/math). We did not compile any proof of it; here it is a
  hypothesis.
- `LemaA1 C` (`h1_lichtman/H13LemaA1.lean`): Lemma A.1 of Lü–Wang–Wu, arXiv:2610.20242, with
  constant `C`, written with closed intervals. For `A, B₀ ≥ 2`, squarefree `S` and `g₀ ∈ SL₂(ℤ/Sℤ)`,
  it counts the primitive `(u, v)` with `u/A ∈ [a₁, b₁]`, `v/B₀ ∈ [a₂, b₂]` (intervals inside
  `[1, 16]`) whose normalized completion `g = (u c; v d) ∈ SL₂(ℤ)` has `c/u ∈ [a₃, b₃] ⊆ [0, 1]` and
  `g ≡ g₀ (mod S)`. The count differs from
  `A·B₀·(b₁ − a₁)(b₂ − a₂)(b₃ − a₃)·(6/π²)/|SL₂(ℤ/Sℤ)|` by at most `C·A·B₀·S²·min(A, B₀)^(−1/100)`.
- `EHLonga c` (`eh_longa/`): Bombieri–Vinogradov in the residue class −2 at level
  `x·exp(−(log x)^c/2)`. This is a conjecture.
- `BVMoebius` (`cota_vazamento/`): Bombieri–Vinogradov for `μ` with weight `τ₄`. This is the
  inequality of Lichtman's Lemma 5.4, which he derives from Murty–Vatwani, J. Ramanujan Math.
  Soc. 33 (2018), Proposition 3.

`GRH` and `EHLonga c` are open. Lemma A.1 of Lü–Wang–Wu and the Bombieri–Vinogradov inequality
for `μ` are published results; their proofs are not formalized here.

How the Lean propositions match the sources is a reading of the papers, not a formal statement:

- `Prop81`, `MaioresArcos`, `MenoresReduzida`, `BilinearLichtman` and `LemaA1` are our Lean
  versions of the statements of Lichtman and Lü–Wang–Wu.
- `MaioresArcos` and `MenoresReduzida` omit Lichtman's normalization `V⁻²`. Since `V ≤ 1`, his
  statements imply ours.

Both arXiv preprints are not refereed.

## The proof of `menores_de_lemaA1`

`h1_lichtman/LEIA_PRIMEIRO.md` (in Portuguese) lists the files and theorems. The route:

1. **The determinant framework of Lichtman, Sections 9–10.** The minor-arc sum is bounded through
   the trace of a power of a transfer operator on states (primitive vectors and tuples of auxiliary
   primes). Lichtman's Corollary 10.1 follows from `LemaA1` (`cor101_de_lemaA1`).
2. **The collision rank of Section 11.** The trace is bounded by an average moment of walks:
   - `traco_momento` is the bijection between walks and histories with memory;
   - `momento_medio_le` is the bound by the collision rank;
   - explicit bounds on the clean, crude and major edges.
3. **The explicit form.** `prop91_h96` is Proposition 9.1 with every error term written out.
4. **The scale estimate.** `menores_escala` gives `‖SminPrim‖ ≤ M·N·Y·(log x)^(−A)` at a fixed
   scale `Y = 2^j`, under a list `Regime` of inequalities in `L = log x`.
5. **The asymptotics.** `ev_Regime` shows that each inequality of the list holds for all large `L`.
6. **The parameters.**
   - `L = log x` and `jj = (1 − 2β)/4`;
   - `R = ⌊L^(1/2)⌋` steps, `⌊L^jj⌋` auxiliary primes per interval, `r₀ = ⌊L^((1−α)/2)⌋`;
   - clean-edge truncation `⌈Y/L^A₀⌉`, number of cells `⌈exp(min(δ,1)·L/200)⌉`;
   - `A₀ = 2A₁ + 6` with `A₁ = A + 2C + 3`.

## Contents

- `paper/`: the preprint (PDF and LaTeX source; compile with `pdflatex` twice).
- `h1_lichtman/`: 162 Lean files, 46,556 lines, 1,435 theorems, namespace `H1Lichtman`.
  - Section 6 and Lemma 9.2 of Lichtman at shift 2 (`H1Final.lean` and the files it imports).
  - Proposition 8.2 from Proposition 8.1 (`H1Maiores*.lean` and the files they import), and
    Proposition 8.1 from `GRH` (`H1GRH*.lean`).
  - Proposition 9.1 from Lemma A.1 (`H13*.lean`).
  - The corollaries `H1GRHA1.lean`.
  - Compilation records of the stages: `compila_h1_etapa11.log`, `compila_h1_etapa12.log`,
    `compila_h1_grh.log`, `compila_h13.log`.
- `eh_longa/` (5 files) and `cota_vazamento/` (30 files): identical to the files of version 1.1.0 of
  the leak bound ([10.5281/zenodo.25150768](https://doi.org/10.5281/zenodo.25150768)); the files of
  `h1_lichtman/` import them.
- `compila_tudo.sh` and `compila_tudo.log`: the compilation of all 197 files from scratch, in import
  order, with every `#print axioms` line.

## Compiling

Toolchain: Lean 4 `v4.36.0`, Mathlib commit `fc4f59e`, PaperLib
([google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)) commit `73c76b4`.

1. In a Lake project with these dependencies, build
   `+PaperLib.NumberTheory.LSeries.MoebiusDirichlet` once.
2. Run `LAKE_PROJECT=/path/to/project bash compila_tudo.sh`.
   - It computes the import order.
   - It compiles every file with `lake env lean -o`, into a fresh module directory
     (default `~/build_h1_lichtman`).
   - It writes `compila_tudo.log`.
   - With `DRY=1` it only prints the import order (each file followed by the project files it
     imports).

The `compila.sh` script in each folder compiles a single file; set the folder paths at the top of
the script first.

## Use of an AI assistant

The Lean code was written with the AI assistant Claude (Anthropic), in sessions directed by the
author. The Lean kernel checked every proof. How the hypotheses match their sources is not
formalized.

## License

`cc-by-4.0`.
