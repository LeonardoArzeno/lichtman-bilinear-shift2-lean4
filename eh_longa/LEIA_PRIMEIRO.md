# EH longa na classe −2 em Lean: mostradores, vazamento e primos gêmeos

12/12/2026. Formalização da seção 4 de `vazamento/prova_vazamento.md` (25/11/2026). Naquela nota os
enunciados têm os nomes "Proposição A" e "Corolário B"; esses nomes não têm relação com o Lema A e
o Lema B do Paper 15.

Cinco arquivos Lean 4, 3110 linhas, 151 teoremas. Zero `sorry`, sem avisos. Todos os teoremas
dependem só dos axiomas padrão (`propext`, `Classical.choice`, `Quot.sound`). O registro da
compilação está em `log_compilacao.txt`.

## Notação

- Λ = função de von Mangoldt, μ = Möbius, φ = totiente.
- ψ(t; q, a) = soma de Λ(n) em n ≤ t, n ≡ a (mod q). No Lean: `Chebyshev.psiIntMod t q a` (PaperLib).
- ln₊ t = max(0, ln t).
- g_h(m) = soma, nas fatorações k·d = m, de h(k)·μ(d). No Lean: `gV h m`.
- somaG h N = soma em 1 ≤ n ≤ N de Λ(n)·g_h(n+2).
- somaGemeos N = soma em 1 ≤ n ≤ N de Λ(n)·Λ(n+2).
- 𝔖 = 2·Π_{p>2} (1 − 1/(p−1)²) = 1,3203… No Lean: `SS`.
- Rampa de escala Y: h(k) = ln₊(k/Y). Então g_h(m) = soma em d ∣ m, d ≤ m/Y, de μ(d)·ln(m/(dY)).

## Identidade exata (sem hipótese)

Para todo corte h: somaGemeos N = somaG (ln − h) N + somaG h N. (`gemeos_exato`)

A primeira parcela são os mostradores; a segunda é o vazamento.

## Teoremas sem hipótese

| Nome no Lean | Enunciado |
|---|---|
| `F1_tendsto` | Σ_{n ≤ u} μ(n)/n · ln(u/n) → 1 quando u → ∞ |
| `FaS_tendsto` | Σ_{d ímpar ≤ w} μ(d)/φ(d) · ln(w/d) → 𝔖 quando w → ∞ |
| `SS_eq_tprod`, `um_le_SS` | 𝔖 = Π_p (2 se p = 2; 1 − 1/(p−1)² se p ímpar), e 𝔖 ≥ 1 |
| `classe_por_partes` | soma por partes de Λ(n)·f(n) na classe −2 (mod d), com erro 2·E·f(N+1) |
| `nucleo` | mostradores em rampa = Σ_n F((n+2)/Y) + erro de distribuição + módulos pares |
| `mostradores_BV` | existe B > 0: para √(N+2)·ln(N+2)^B ≤ Y ≤ (N+2)/ln(N+2), somaG (rampa Y) N = 𝔖·N + o(N) |
| `peso_de_chi` | o corte ln k·χ(ln k/ℓ), χ de classe C², é a mistura de rampas de densidade −2χ′ − s·χ″ |
| `infinitos_de_cota_inferior` | somaGemeos N ≥ δ·N para N grande, δ > 0, dá infinitos primos gêmeos |

`mostradores_BV` usa o Bombieri–Vinogradov formal do PaperLib
(`Chebyshev.exists_bombieri_vinogradov_psiIntMod`, axiomas padrão).

## Hipótese `EHLonga c`

Existem C e X₀ tais que, para todo x ≥ X₀,

  Σ_{q ímpar ≤ x·exp(−(ln x)^c/2)} sup_{2 ≤ t ≤ x} |ψ(t; q, −2) − t/φ(q)| ≤ C·x/ln²x.

É o enunciado do Bombieri–Vinogradov formal com o nível √x/ln^B x trocado por x·exp(−(ln x)^c/2),
só na classe −2. É uma conjectura.

## Teoremas com `EHLonga c`, 0 < c < 1

Escala do corte: ℓ = (ln(N+2))^c.

| Nome no Lean | Enunciado |
|---|---|
| `mostradores_EH_longa` | para exp(ℓ/2) ≤ Y ≤ exp(ℓ): somaG (rampa Y) N = 𝔖·N + o(N), uniforme em Y |
| `mostradoresHL_suave` | os mostradores do corte suave ln k·χ(ln k/ℓ) valem 𝔖·N + o(N) |
| `gemeos_suave_sse` | vazamento do corte suave = o(N) ⟺ somaGemeos N = 𝔖·N + o(N) |

`gemeos_suave_sse` sai da identidade exata e de `mostradoresHL_suave` por desigualdade triangular.

## Teoremas com `EHLonga c` e com o vazamento ≥ −o(N)

Hipótese `VazPorBaixo`: para todo η > 0 e N grande, somaG (corte suave) N ≥ −η·N.

| Nome no Lean | Enunciado |
|---|---|
| `gemeos_de_vaz` | para todo η > 0 e N grande: somaGemeos N ≥ (𝔖 − η)·N |
| `infinitos_gemeos_suave` | para todo M existe p ≥ M com p e p + 2 primos |
| `contagem_gemeos_suave` | #{n ≤ N : n e n+2 primos} · ln²(N+2) ≥ (𝔖 − η)·N para N grande |

As versões com o corte em tenda (sem integral) estão em `GemeosDaEHLonga.lean`:
`mostradores_tenda`, `vazamento_sse_gemeos`, `infinitos_gemeos`.

## De onde vêm as hipóteses

- `EHLonga c`: nota de 25/11/2026, seção 4. O nível é o da Conjectura 1 de
  Preobrazhenskii–Preobrazhenskaya (arXiv 1405.0682), enunciada para convoluções. Murty–Vatwani
  (J. Number Theory 180, 2017, Teorema 1.1) têm a mesma ponte com nível x^θ, θ < 1 fixo.
- `VazPorBaixo` do corte suave: é a cota do vazamento, enunciada em `vazamento/prova_vazamento.md`
  (nota de trabalho não publicada; seção 3, onde aparece com o nome "Proposição A"), com N + 2 no
  lugar de x na escala. Em Lean desde 12/12/2026, na pasta `cota_vazamento`: `cota_do_vazamento`
  prova `VazPequeno` (logo `VazPorBaixo`) do corte suave a partir das hipóteses `BilinearLichtman` e
  `BVMoebius`, para 0 < c < 1/6. **Não é o Lema A do Paper 15**, que está provado e publicado.

## Relação com os artigos já publicados do autor

| Artigo | O que já está provado lá | Relação com esta pasta |
|---|---|---|
| Paper 15 v2.0, [10.5281/zenodo.24960068](https://doi.org/10.5281/zenodo.24960068) | **Lema A**, sem hipótese, em Lean (`lema_A_telegrafo`, `lema_A_explicito`): a média quadrática de a_W(x) sobre todos os pontos de partida x da volta é o(W), com taxa W^{1−1/512}(log W)^{46}. **Lema B parcial** até θ < 1/2 (`lema_B_meio`). Teoremas que separam o ponto x = 0 da média da roda. | `mostradores_BV` usa o mesmo Bombieri–Vinogradov formal de `lema_B_meio`. O Lema B inteiro é a existência de gêmeos em (z, z²); sob `EHLonga`, a cota do vazamento equivale à assintótica dos gêmeos (`gemeos_suave_sse`). |
| Paper 11, [10.5281/zenodo.24781316](https://doi.org/10.5281/zenodo.24781316) | Paridade nos pares com os dois braços R-ásperos, até R = exp((log X)^γ), γ < 1/2, condicional a Lichtman adaptado; redução em Lean (`ParidadeAsperaLichtman.lean`). | A cota do vazamento é a versão com um braço primo. Mesma arquitetura (típicos e excepcionais). |
| Haar / dc-transfer, [10.5281/zenodo.24936649](https://doi.org/10.5281/zenodo.24936649) | A redução de gêmeos em (z, z²) ao Lema A e ao Lema B. | Dá os nomes Lema A e Lema B usados acima. |

## Arquivos, na ordem de dependência

1. `SomaDeMobiusComLog.lean` (28 teoremas): soma por partes, soma na hipérbole, Σ μ(n)/n·ln(u/n) → 1.
   Usa `ArithmeticFunction.tendsto_sum_Icc_moebius_div_zero` do PaperLib.
2. `SerieSingular.lean` (34): a série g, convergência absoluta, produto de Euler, 𝔖 ≥ 1, F → 𝔖.
3. `MostradoresNucleo.lean` (35): rampa, classe −2, desigualdade central, teorema com hipótese de nível.
4. `GemeosDaEHLonga.lean` (28): `EHLonga`, caso Bombieri–Vinogradov, corte em tenda, primos gêmeos.
5. `CorteSuave.lean` (26): perfis, corte suave, contagem.

## Como compilar

No WSL, projeto `~/gemeos_paperlib` (Lean 4.36.0, Mathlib e PaperLib). Uma vez:

    lake build +PaperLib.NumberTheory.LSeries.MoebiusDirichlet

Depois, nesta ordem (cada arquivo leva de 4 a 22 segundos):

    bash compila.sh -m SomaDeMobiusComLog.lean
    bash compila.sh -m SerieSingular.lean
    bash compila.sh -m MostradoresNucleo.lean
    bash compila.sh -m GemeosDaEHLonga.lean
    bash compila.sh CorteSuave.lean

## Conferência numérica das definições

`confere_enunciados.py`, N = 10⁶, 3,7 s. Previsões escritas no cabeçalho antes de rodar.
Saída em `confere_enunciados_saida.txt`.

| Previsão | Resultado |
|---|---|
| P1: identidade exata, erro relativo < 10⁻⁹ | passou (1,2·10⁻¹⁵) |
| P2: \|somaG (rampa N^0,6) N − Σ F\| / N < 0,01 | passou (0,0014) |
| P3: somaG (rampa N^0,6) N / N entre 1,25 e 1,39 | passou (1,3553) |
| P4: \|F(w) − 𝔖\| < 0,05 para 50 ≤ w ≤ 251 | **falhou** (0,077 em w = 50) |
| P5: valores do corte em tenda fora da rampa | passou |
| Controle: trocar φ(d) por d tem de falhar | falhou como devia (1,93 contra 1,36) |

P4 era uma previsão minha sobre a velocidade da convergência, não um enunciado do Lean.
Os valores: F(50) = 1,3970; F(100) = 1,3649; F(251) = 1,3384; F(1000) = 1,3241; F(10⁴) = 1,320330;
𝔖 = 1,320324.

Corte em tenda com ℓ = (ln N)^0,5 (linhas k < 41): mostradores/N = 1,3092; vazamento/N = +0,0036;
somaGemeos/N = 1,3128.
