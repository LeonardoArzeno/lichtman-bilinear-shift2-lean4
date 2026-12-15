# Lichtman's Bilinear Estimate at Shift 2, Lemma A.1 of Lü–Wang–Wu and Bombieri–Vinogradov for μ in Lean 4, with Twin Primes under a Long Elliott–Halberstam Hypothesis

**Author:** Leonardo Arzeno ([ORCID: 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))

Version 2.0.0, December 15, 2026: the Lean 4 sources, now with 31 new files, and the second
version of the preprint, in `paper/`.

**Zenodo:** all versions [10.5281/zenodo.25206945](https://doi.org/10.5281/zenodo.25206945).

| Version | DOI | Files |
| --- | --- | --- |
| 2.0.0 | [10.5281/zenodo.25238439](https://doi.org/10.5281/zenodo.25238439) | the preprint version 2, PDF and LaTeX source, and a zip that is `git archive` of commit [`c00c659dea10`](https://github.com/LeonardoArzeno/lichtman-bilinear-shift2-lean4/tree/c00c659dea10ac865473190d50afb78f09834397) of this repository |
| 1.1.0 | [10.5281/zenodo.25208020](https://doi.org/10.5281/zenodo.25208020) | the preprint, PDF and LaTeX source (the files of `paper/` at commit [`cecb2299c147`](https://github.com/LeonardoArzeno/lichtman-bilinear-shift2-lean4/tree/cecb2299c1478f3652d548fcd6632acddca9aadb)), and the zip of version 1.0.0 |
| 1.0.0 | [10.5281/zenodo.25206946](https://doi.org/10.5281/zenodo.25206946) | `README.md` and a zip that is `git archive` of commit [`260adcb6bb9e`](https://github.com/LeonardoArzeno/lichtman-bilinear-shift2-lean4/tree/260adcb6bb9e37b30859e2a9d97b5730008cf850) of this repository |

| Zenodo file | Size (bytes) | md5 | Versions |
| --- | --- | --- | --- |
| `Lichtman_Bilinear_Shift2_Lean4_v2.pdf` | 679087 | `2123e1785183e587a688f650cf25022f` | 2.0.0 |
| `Lichtman_Bilinear_Shift2_Lean4_v2.tex` | 38768 | `3762f03c582af9c2010ff7ed06c774b1` | 2.0.0 |
| `Lean4_sources_h1_lichtman_v2.0.0.zip` | 2312714 | `ad5af2846bcbd5ca2dc9808ed162a85d` | 2.0.0 |
| `Lichtman_Bilinear_Shift2_Lean4.pdf` | 653183 | `8ab3307f341588a79b32f234e060ddd0` | 1.1.0 |
| `Lichtman_Bilinear_Shift2_Lean4.tex` | 37991 | `adc254b36e53d9d9299964fb46534751` | 1.1.0 |
| `Lean4_sources_h1_lichtman_v1.0.0.zip` | 912919 | `7a953761cea40c7ef478ae99ba3dadc5` | 1.0.0 and 1.1.0 |
| `README.md` | 7961 | `1725c5699c3b36e5159d66c579460106` | 1.0.0 |

This development continues
[The Leak Bound for the Twin-Prime Sum in Lean 4](https://doi.org/10.5281/zenodo.25150768)
(version 1.1.0). There the twin-prime corollaries had three explicit hypotheses: the long
Elliott–Halberstam hypothesis `EHLonga c`, the bilinear estimate `BilinearLichtman` (hypothesis H1)
and Bombieri–Vinogradov for `μ` with weight `τ₄` (`BVMoebius`, hypothesis H2). Version 1 of this
record derived H1 from the generalized Riemann hypothesis and Lemma A.1 of Lü–Wang–Wu. Version 2
proves H1 and H2 in Lean. The only hypothesis left in the twin-prime corollaries is `EHLonga c`.

## Changes in version 2.0.0

- 31 new Lean files in `h1_lichtman/`; the 162 files of version 1.0.0 are unchanged.
  - `H2*.lean` (16 files): a zero-free region of Vinogradov–Korobov type with a bound for
    `1/L(s, χ)`, and Lichtman's Proposition 8.1 without GRH, for `2/3 < ζ < 1`.
  - `HA1*.lean` (6 files): Lemma A.1 of Lü–Wang–Wu, proved.
  - `HBV*.lean` (9 files): Bombieri–Vinogradov for `μ` with weight `τ₄`, proved, and the
    twin-prime corollaries with `EHLonga c` as the only hypothesis.
- The preprint version 2: `paper/Lichtman_Bilinear_Shift2_Lean4_v2.pdf` (10 pages) and its LaTeX
  source. The files of version 1.1.0 stay in `paper/`.
- `compila_tudo.sh`: its header now gives the command that builds every PaperLib module imported by
  the files. `compila_tudo.log`: all 228 files compiled from scratch in one run.
- `h1_lichtman/LEIA_PRIMEIRO.md` (in Portuguese) is updated. New compilation records:
  `compila_h2.log`, `compila_a1.log`, `compila_bv.log`.

## What is proved

All statements below are Lean 4 theorems, with no `sorry`. They depend only on the axioms
`propext`, `Classical.choice` and `Quot.sound`. Every hypothesis is an explicit Lean proposition in
the statement of the theorem. None of them is an axiom.

| Lean theorem (file) | Statement | Hypotheses |
| --- | --- | --- |
| `regiao_vk_alta` (`h1_lichtman/H2Final.lean`) | for every `B > 0` there are `c > 0`, `H₀ ≥ 16` such that for every primitive `χ` mod `q`, every `s` with `\|Im s\| ≥ H₀`, `q ≤ (log\|Im s\|)^B` and `1 − c/((log\|Im s\|)^(2/3)(log log\|Im s\|)^(1/3)) ≤ Re s ≤ 2`: `L(s, χ) ≠ 0` and `\|1/L(s, χ)\| ≤ (log\|Im s\|)^15` | none |
| `prop81_de_entrada`, `entrada_de_VK` (`H2Entrada.lean`, `H2VK.lean`) | `Prop81 ζ`, Lichtman's Proposition 8.1 | `2/3 < ζ < 1` (and `regiao_vk_alta`) |
| `lemaA1_provado` (`h1_lichtman/HA1Involucao.lean`) | `LemaA1 Cfin`: Lemma A.1 of Lü–Wang–Wu with an explicit constant | none |
| `menores_provado` (`h1_lichtman/HA1Final.lean`) | `MenoresReduzida α β ζ η`: Lichtman's Proposition 9.1, form (9.4), at shift 2 | `0 < α < β < 1/2`, `β < ζ`, `η` a dyadic partition of unity |
| `bilinear_provado` (same file) | `BilinearLichtman α β ζ` (hypothesis H1 of the leak bound) | `0 < α < β < 1/2`, `β < ζ < 1`, `2/3 < ζ` |
| `bv_sem_peso` (`h1_lichtman/HBVSemPeso.lean`) | Bombieri–Vinogradov for `μ` without weight, residues `a(q)` arbitrary | none |
| `bvMoebius_provado` (`h1_lichtman/HBVFinal.lean`) | `BVMoebius` (hypothesis H2 of the leak bound) | none |
| `gemeos_de_EH` (`h1_lichtman/HBVGemeos.lean`) | for every `M` there is a prime `p ≥ M` with `p + 2` prime | `EHLonga c`, `0 < c < 1/6` |
| `assintotica_de_EH` (same file) | `\|Σ_{n≤N} Λ(n)Λ(n+2) − 𝔖N\| ≤ ηN` for every `η > 0` and all large `N` | `EHLonga c`, `0 < c < 1/6` |

The hypothesis:

- `EHLonga c` (`eh_longa/GemeosDaEHLonga.lean`): there are `C`, `X₀` such that for `x ≥ X₀`,
  `Σ_{q ≤ x·exp(−(log x)^c/2), q odd} sup_{2≤t≤x} |ψ(t; q, −2) − t/φ(q)| ≤ C·x/(log x)²`.
  This is open. Its level is above `x^(1−ε)` for every `ε > 0`. Friedlander and Granville proved
  that equidistribution fails for some moduli of size `x/(log x)^N`, with a varying residue (Ann.
  of Math. 129 (1989)) and with a fixed residue (Compositio Math. 81 (1992)); for large `x`,
  `x·exp(−(log x)^c/2)` is below `x/(log x)^N` for every `N`.

How the Lean propositions match the sources is a reading of the papers, not a formal statement:
`Prop81`, `MaioresArcos`, `MenoresReduzida`, `BilinearLichtman`, `LemaA1` and `BVMoebius` are our
Lean versions of the statements of Lichtman (arXiv:2611.28392), Lü–Wang–Wu (arXiv:2610.20242) and
Murty–Vatwani (J. Ramanujan Math. Soc. 33 (2018)). Both arXiv preprints are not refereed.

## The new proofs

`h1_lichtman/LEIA_PRIMEIRO.md` (in Portuguese) lists the files and theorems.

1. **Proposition 8.1 without GRH** (`H2*.lean`).
   - The contour argument of version 1 needs `1/L(s, ψ)` only on `Re s > 1` and on a rectangle of
     width `(log x)^(−ζ)` to the left of `Re s = 1` (`EntradaZf ζ`, `prop81_de_entrada`).
   - Small heights: the classical zero-free region with Siegel's theorem of PaperLib.
   - Large heights: `regiao_vk_alta`, from a Richert-type bound for general moduli (block bounds in
     three ranges: trivial, the Vinogradov–Korobov sums of PaperLib, Weyl differencing by
     residues), the 3–4–1 inequality with PaperLib's Blaschke bound, and Borel–Carathéodory on a
     disc. The Vinogradov–Korobov width contains the strip when `ζ > 2/3`.
2. **Lemma A.1** (`HA1*.lean`).
   - A twisted count of points on the modular hyperbola `xy ≡ w (mod q)` with `y ≡ y₀ (mod s)`,
     by the Fourier expansion in Kloosterman sums and Estermann's bound
     `‖S(a, b; c)‖ ≤ τ(c)·√gcd(a, b, c)·√c` of PaperLib (Lü–Wang–Wu use a fourth-moment bound).
   - For fixed `u`, the completions with `g ≡ g₀ (mod S)` are such points, with modulus
     `u·gcd(u, S)`, after a change of variables modulo `S/gcd(u, S)`.
   - The main term through `κ_S·∏_{p|S}(1 − p⁻²) = 6/π²`, and the involution
     `g ↦ (v, v−d; u, u−c)` of Lü–Wang–Wu for `B₀ < A`.
3. **Bombieri–Vinogradov for μ** (`HBV*.lean`).
   - Arbitrary residues: `n = e·m` with `e = gcd(a, q)`; orthogonality modulo `q/e`; primitive
     characters, with the coprimality to the modulus kept as a twist `s`. Writing `q = e·r·j`
     (`r` the conductor), the twist is `s = e·j`, independent of `r`.
   - Large conductors: Vaughan's identity for `μ` (PaperLib), the Type I sums by Pólya–Vinogradov
     with a factor `τ(s)`, the Type II sums by PaperLib's truncated Perron and bilinear large sieve
     argument (`TypeIIPerron`), copied with general coefficients.
   - Small conductors: `T_s(N, ψ) = Σ_{a s-smooth} ψ(a)·Σ_{m≤N/a} μ(m)ψ(m)`, Siegel–Walfisz for `μ`
     (PaperLib), and Rankin's bound `#{a ≤ N : a s-smooth} ≤ √N·4^ω(s)`.
   - The weight `τ₄`: `τ₄ ≤ τ³`, `Σ_{q≤Q} τ(q)^k/q ≤ (Σ_{q≤Q} 1/q)^(2^k)`, and Cauchy–Schwarz.

The proof of `menores_de_lemaA1` (Lichtman's Sections 9–11) is described in version 1.1.0 of the
preprint and in `paper/Lichtman_Bilinear_Shift2_Lean4.pdf`.

## Contents

- `paper/`: the preprint version 2 (`Lichtman_Bilinear_Shift2_Lean4_v2.pdf` and `.tex`) and version 1
  (`Lichtman_Bilinear_Shift2_Lean4.pdf` and `.tex`); compile with `pdflatex` twice.
- `h1_lichtman/`: 193 Lean files, 57,675 lines, 1,685 theorems, namespaces `H1Lichtman` and `BVMu`.
  - Version 1 (162 files): Section 6 and Lemma 9.2 of Lichtman at shift 2, Proposition 8.2 from
    Proposition 8.1, Proposition 8.1 from `GRH` (`H1GRH*.lean`), Proposition 9.1 from Lemma A.1
    (`H13*.lean`), the corollaries `H1GRHA1.lean`.
  - Version 2 (31 files): `H2*.lean`, `HA1*.lean`, `HBV*.lean`.
  - Compilation records of the stages: `compila_h1_etapa11.log`, `compila_h1_etapa12.log`,
    `compila_h1_grh.log`, `compila_h13.log`, `compila_h2.log`, `compila_a1.log`,
    `compila_bv.log`.
- `eh_longa/` (5 files) and `cota_vazamento/` (30 files): identical to the files of version 1.1.0 of
  the leak bound ([10.5281/zenodo.25150768](https://doi.org/10.5281/zenodo.25150768)).
- `compila_tudo.sh` and `compila_tudo.log`: the compilation of all 228 files from scratch, in import
  order, with every `#print axioms` line.

## Compiling

Toolchain: Lean 4 `v4.36.0`, Mathlib commit `fc4f59e`, PaperLib
([google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)) commit `73c76b4`.

1. In a Lake project with these dependencies, build once each PaperLib module imported by the
   files (20 modules; the command is in the header of `compila_tudo.sh`).
2. Run `LAKE_PROJECT=/path/to/project bash compila_tudo.sh`.
   - It computes the import order.
   - It compiles every file with `lake env lean -o`, into a fresh module directory
     (default `~/build_h1_lichtman`).
   - It writes `compila_tudo.log`.
   - With `DRY=1` it only prints the import order (each file followed by the project files it
     imports).

The `compila.sh` script in each folder compiles a single file; set the folder paths at the top of
the script first. Parts of the Lean code are copied from PaperLib (Apache-2.0); each such file says
so in its header.

## Use of an AI assistant

The Lean code and the preprint were written with the AI assistant Claude (Anthropic), in sessions
directed by the author. The Lean kernel checked every proof. How the Lean propositions match their
sources is not formalized.

## License

`cc-by-4.0`.
