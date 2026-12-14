# Cota do vazamento em Lean (12/12/2026)

Pedido: "confira a parte com Λ e feche a cota do vazamento, em lean".

## Teoremas finais (arquivo `VazamentoFinal.lean`, namespace `CotaDoVazamento`)

* `vazamento_pequeno` — para constantes com 0 < c < α, 2c < β − α, β < 1, 0 < ζ < 1, e todo
  χ : ℝ → ℝ limitado com χ(s) = 0 para s ≥ 1:

      BilinearLichtman α β ζ  ∧  BVMoebius  ⟹  VazPequeno (fun N => corteSuave χ (escala c N))

  isto é, para todo η > 0, |Σ_{n ≤ N} Λ(n)·gV h_N (n+2)| ≤ η·N para N grande, com
  h_N(k) = ln k · χ(ln k / (ln(N+2))^c).
* `cota_do_vazamento` — o mesmo para todo c ∈ (0, 1/6), com α = c + δ, β = 1/2 − δ,
  δ = (1/6 − c)/2, ζ = 3/4.
* `gemeos_da_cota` — para c ∈ (0, 1/6) e χ o corte suave de `eh_longa/CorteSuave.lean`:

      EHLonga c  ∧  BilinearLichtman  ∧  BVMoebius  ⟹  ∀ M, ∃ p ≥ M, p e p + 2 primos.

* `contagem_da_cota` — com as mesmas hipóteses: #{n ≤ N : n, n+2 primos}·ln²(N+2) ≥ (𝔖 − η)·N
  para N grande.
* `gemeos_EHL_H1_H2`, `contagem_EHL_H1_H2` (arquivo `VazamentoChi.lean`, pedido de Leo em 12/12/2026:
  "construa o χ em lean e atualize o artigo") — os dois anteriores com χ = chiCorte, sem parâmetro χ:

      EHLonga c  ∧  BilinearLichtman  ∧  BVMoebius  ⟹  ∀ M, ∃ p ≥ M, p e p + 2 primos.

  chiCorte s = 1 − S(4s − 5/2), S = `Real.smoothTransition` do Mathlib (C^∞; transição em [5/8, 7/8]).
  Provado sem hipótese: chiCorte = 1 em s ≤ 1/2 (`chiCorte_um`), = 0 em s ≥ 1 (`chiCorte_zero`), C^∞
  (`chiCorte_contDiff`), derivadas de 1ª e 2ª ordem (`chiCorte_deriv1`, `chiCorte_deriv2`), χ''
  contínua (`chiCorte_cont2`), χ'(1/2) = χ'(1) = 0 (`chiCorte_d12`, `chiCorte_d1`).
* `assintotica_da_cota`, `assintotica_EHL_H1_H2` (arquivo `VazamentoAssintotica.lean`, 13/12/2026,
  ponto 3 da revisão colada por Leo) — com as mesmas hipóteses, a assintótica de Hardy–Littlewood:
  para todo η > 0 e N grande, |Σ_{1 ≤ n ≤ N} Λ(n)Λ(n+2) − 𝔖·N| ≤ η·N (`gemeos_suave_sse` aplicado a
  `cota_do_vazamento`; a segunda com χ = chiCorte).

## Hipóteses (não provadas aqui) e de onde vêm

* `BilinearLichtman α β ζ` (`VazamentoBilinear.lean`): a cota do núcleo bilinear
  Σ_q S_Y(q)² ≤ K·M·N·2^j·(ln x)^{−A} de Lichtman (arXiv 2611.28392), Lema 6.2 + Proposições 8.2 e
  9.1, com o deslocamento 2 no lugar de 1. A transferência do deslocamento 1 para 2 (seções 6, 8, 11
  de Lichtman) está no Paper 11 de Leo (Zenodo 10.5281/zenodo.24781316, seção 3).
  2611.28392 é preprint sem revisão.
* `BVMoebius` (`VazamentoTipoIBase.lean`): Bombieri–Vinogradov para μ com peso τ₄ (Lichtman,
  Lema 5.4), de Murty–Vatwani, J. Ramanujan Math. Soc. 33 (2018), Prop. 3.
* `EHLonga c` (`eh_longa/GemeosDaEHLonga.lean`): só no corolário dos gêmeos.

Ingredientes formais vindos da PaperLib (provados lá): Bombieri–Vinogradov para primos
(`Chebyshev.exists_bombieri_vinogradov_psiIntMod`), Mertens explícito
(`abs_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_le`), Σ 1/φ(k) ≤ 12(ln K + 1).

## A conferência da parte com Λ

Lichtman 2611.28392 v1 enuncia o Teorema 1.2 (versão com Λ) sem seção de prova. Aqui a parte com Λ
foi feita assim: Λ_z = Λ·R_z; identidade de Vaughan com Möbius áspero ν = μR_z
(`vaughan`, `VazamentoBase.lean`); o tipo II (`b * Λ_> * R_z`) pelo núcleo bilinear
(`tipoII_padrao`, `TII_H`); o tipo I (`a * log·R_z` e `a * Λ_≤ * R_z`) por BVMoebius, com soma parcial
para o peso ln n (`TI_S`, `abel_log`); os padrões atípicos por crivo superior + BV para primos +
Mertens (`exc_total`).

## Estrutura (30 arquivos, nesta ordem de importação)

| arquivo | conteúdo |
| --- | --- |
| VazamentoBase | aspereza, Vaughan, extração de primos médios, Bonferroni |
| VazamentoRamare | intervalos P_j, identidade de Ramaré, padrões ψ_H, típico/ativo/passivo |
| Contagens | contagens de divisores e harmônicos |
| VazamentoBilinear | S_Y, partição diádica, **BilinearLichtman**, caixa bilinear |
| VazamentoTipoII, …Global, …Final | tipo II por padrão típico (`tipoII_padrao`) |
| VazamentoTipoIBase | τ₄, **BVMoebius**, crivo do padrão |
| VazamentoTipoI, VazamentoTipoIRestos, VazamentoTipoIForma | tipo I: dois Bonferroni, termo principal por BV, restos, ψ_H → crivos, soma parcial |
| VazamentoExcepcional | crivo superior para Λ, soma alternada, Mertens nos P_j |
| VazamentoBloco | tipo I combinado (`TI_cota`), contagem dos padrões não típicos |
| VazamentoDecomp | decomposição do bloco (A, 2A], resto Λ − Λ_z |
| VazamentoExcTotal | parte excepcional somada (`exc_total`) |
| VazamentoTipoIBloco | tipo I no bloco (`TI_H`) |
| VazamentoTipoIIBloco | tipo II uniforme no padrão (`TII_H`) |
| VazamentoBlocoCota | cota explícita do bloco (`bloco_cota`) |
| VazamentoAssint | Peq (o(A) por cima) e as formas K1, K2, K3 |
| VazamentoParametros, …ParamFatos, …ParamFatos2, VazamentoNiveis | parâmetros W₀, t₀, t₁, P, R, z, B, jmax em função de A; condições de nível |
| VazamentoPecas | as 15 peças da cota comparadas às formas K |
| VazamentoBlocoInst, VazamentoBlocoK, VazamentoBlocoEps | cota do bloco ≤ ε·A para A grande (`bloco_eps`) |
| VazamentoFinal | soma diádica e os teoremas finais |
| VazamentoChi | o perfil χ construído (`chiCorte`) e os corolários sem parâmetro χ |
| VazamentoAssintotica | a assintótica Σ Λ(n)Λ(n+2) = 𝔖N + o(N) como declaração própria |

## Compilação

`compila.sh [-m] Arquivo.lean` (WSL, projeto ~/gemeos_paperlib; LEAN_PATH = eh_longa/modulos :
cota_vazamento/modulos). Registro em `compila_final.log`: os 28 módulos recompilados em ordem,
todos rc 0; 102 `#print axioms`, todos `[propext, Classical.choice, Quot.sound]`; 321 teoremas;
nenhum `sorry`. `VazamentoChi.lean` (12 teoremas) em `compila_chi.log`: rc 0, sem avisos, 10
`#print axioms`, todos `[propext, Classical.choice, Quot.sound]`. `VazamentoAssintotica.lean`
(2 teoremas) em `compila_assintotica.log` (13/12/2026): rc 0, sem avisos, 2 `#print axioms`, os
mesmos três axiomas. Total da pasta: 30 arquivos, 9 434 linhas, 335 teoremas.
