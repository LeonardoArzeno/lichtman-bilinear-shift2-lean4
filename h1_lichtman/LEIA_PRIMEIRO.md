# H1 a partir de Lichtman, seções 6–11, deslocamento 2 (13/12/2026)

Pedido de Leo (13/12/2026): "faça a etapa 1 em lean". A etapa 1 é formalizar as seções 6–11 de
Lichtman (arXiv 2611.28392) no deslocamento 2, com a Proposição 8.1 e o Lema A.1 de Lü–Wang–Wu como
hipóteses.

## Feito: sub-etapa 1.1 (seção 6 e Lema 9.2)

Teorema principal, `H1Final.lean`:

    bilinear_de_arcos : 0 < α, β < 1, ParticaoUnidade η,
        MaioresArcos α β ζ η  ∧  MenoresReduzida α β ζ η   ⟹   BilinearLichtman α β ζ

- `BilinearLichtman` é a hipótese H1 da cota do vazamento (cota_vazamento/VazamentoBilinear.lean).
- `MaioresArcos` = Proposição 8.2 de Lichtman (arcos maiores) no deslocamento 2.
- `MenoresReduzida` = Proposição 9.1 de Lichtman (arcos menores) na forma reduzida (9.4), no
  deslocamento 2.
- As duas hipóteses são enunciadas sem a normalização V⁻² de Lichtman; como V ≤ 1, os enunciados dele
  implicam estes.

Corolários, `H1Gemeos.lean`:

- `gemeos_de_arcos`: EHLonga c, BVMoebius, MaioresArcos e MenoresReduzida (0 < c < 1/6) ⟹ infinitos
  primos gêmeos.
- `assintotica_de_arcos`: com as mesmas hipóteses, Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖N + o(N).

O que a sub-etapa prova (antes era só "leitura da fonte"):

- a identidade exata S_Y = Smaj + SminPrim + Eraw − Emaj − Enp (`decomposicao`);
- o Lema 6.2 no deslocamento 2 (pares com primo comum, `cota_Eraw`);
- (6.13) com (9.3) (arcos maiores nos pares com primo comum, `cota_Emaj`);
- o Lema 9.2(i) no deslocamento 2 (`lema92i`: a, b ímpares e coprimos, b(mn+2) = a(rs+2) ⟹
  mdc(b, s) = mdc(a, n) = 1);
- o Lema 9.2(ii) (`cota_Enp`);
- os núcleos de Fourier (6.15)–(6.16), com 1_{t = 2(a−b)} = H^maj + H^min (`bruto_eq`).

## Feito: sub-etapa 1.2 (Proposição 8.2 a partir da 8.1)

Teorema principal, `H1Maiores.lean`:

    maiores_de_prop81 : 0 < α, β < 1, 0 < ζ, Prop81 ζ   ⟹   MaioresArcos α β ζ eta0

- `Prop81 ζ` (H1Prop81.lean) = Proposição 8.1 de Lichtman com peso w ≡ 1: para todos δ, B, C, A > 0,
  |Σ_{d∈(u,v]} μ(d)R_z(d)χ(d)d^{−it}| ≤ K·D·(log x)^{−A} para x^δ ≤ D ≤ 3x, (u, v] ⊆ [D, 2D],
  q ≤ (log x)^B, χ mod q, |t| ≤ x^C, com z = exp((log x)^ζ).
- `eta0` (H1Eta.lean): partição diádica suave explícita; `eta0_particao : ParticaoUnidade eta0`.

Corolários, no mesmo arquivo:

- `bilinear_de_prop81`: Prop81 ζ e MenoresReduzida α β ζ eta0 ⟹ BilinearLichtman α β ζ (H1).
- `gemeos_de_prop81`: EHLonga c, BVMoebius, Prop81 (3/4) e MenoresReduzida (α, β da cadeia, 3/4, eta0),
  0 < c < 1/6 ⟹ infinitos primos gêmeos.
- `assintotica_de_prop81`: com as mesmas hipóteses, Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖N + o(N).

Passos da prova (onde difere de Lü–Wang–Wu §5, está dito):

1. |Smaj| ≤ med(𝔐 ∩ [0,1])·sup_𝔐 |I(θ)| (H1ArcoA).
2. Células multiplicativas de razão 1 + ε em a_g, m, n; o erro das células é controlado pela contagem
   da sub-etapa 1.1 (H1Celulas, H1ArcoB–E). LWW usa uma transformada de Fourier em duas variáveis;
   aqui é uma variável.
3. Inversão de Fourier de ψ₁ e separação dos lados por AM-GM com peso λ (H1Fourier, H1Separacao,
   H1ArcoF).
4. Lado D: valor médio de Harman, do PaperLib (H1ValorMedio, H1LadoD).
5. Lado C: classes de resíduo mod q (H1LadoC, H1LadoC2); grandes valores de B = Σ_g a_g^{−it} pela
   potência B^r, r = ⌊8(log x)^{1−α}⌋ + 1, com o valor médio discreto de Harman (H1PotenciaB,
   H1GrandesValores, H1Janela, H1CotaB) — LWW extrai um primo e usa grandes valores do polinômio de
   primos; energia de N em poucos intervalos unitários por dualidade, Kusmin–Landau e o teste da
   K-ésima derivada de van der Corput, do PaperLib (H1Dualidade, H1Zeta, H1Energia); Prop. 8.1 por
   classes para M (H1Prop81, `prop81_classe`).
6. Montagem: ε = L^{−Q}, λ = L^{4Q}, θ = L^{−4Q}, Q = A + 9A₀ + 2C + 6, K = ⌈4/δ⌉ + 2, T = x³
   (H1Intervalos, H1ArcoTotal, H1Janelas, H1Janelas2, H1MaioresA–D, H1Maiores).

Arquivos da 1.2, em ordem de compilação: H1Fourier, H1Dualidade, H1Zeta, H1Energia, H1ValorMedio,
H1GrandesValores, H1Prop81, H1PotenciaB, H1Janela, H1Separacao, H1Celulas, H1Eta, H1LadoC, H1ArcoA,
H1ArcoB, H1ArcoC, H1ArcoD, H1ArcoE, H1ArcoF, H1LadoD, H1LadoC2, H1LadoC3, H1Intervalos, H1ArcoTotal,
H1CotaB, H1Janelas, H1Janelas2, H1MaioresA, H1MaioresB, H1MaioresC, H1MaioresD, H1Maiores.
Total: 32 arquivos, 7 056 linhas, 229 teoremas. Registro em `compila_h1_etapa12.log`: os 32 arquivos com rc 0 e
102 `#print axioms`, todos `[propext, Classical.choice, Quot.sound]`; sem `sorry` e sem `axiom`.

Do PaperLib (módulos compilados nesta sub-etapa): `dirichletPoly_mean_value_bound`,
`dirichletPoly_discrete_mean_value_bound` (Harman), `norm_sum_Ioc_stdExp_le_kusminLandau`,
`norm_sum_Ioc_floor_stdExp_le_kth_deriv`.

## Feito: `Prop81` a partir da GRH (pedido de 13/12/2026: "use a GRH da openai para provar a Prop81")

Teorema principal, `H1GRHProp81.lean`:

    prop81_de_GRH : 0 < ζ < 1, GRH   ⟹   Prop81 ζ

- `GRH` (H1GRHBase.lean) = enunciado de `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`
  (openai/math, família 384, arquivo de comparação `lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean`):
  para χ primitivo, todo zero não trivial de L(s, χ) tem Re s = 1/2.

Corolários, no mesmo arquivo (GRH no lugar de Prop81 nos teoremas da 1.2):

- `maiores_de_GRH`: 0 < α, β < 1, 0 < ζ < 1, GRH ⟹ MaioresArcos α β ζ eta0.
- `bilinear_de_GRH`: GRH e MenoresReduzida α β ζ eta0 ⟹ BilinearLichtman α β ζ (H1).
- `gemeos_de_GRH`: EHLonga c, BVMoebius, GRH e MenoresReduzida (α, β da cadeia, 3/4, eta0),
  0 < c < 1/6 ⟹ infinitos primos gêmeos.
- `assintotica_de_GRH`: com as mesmas hipóteses, Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖N + o(N).

Passos da prova:

1. GRH ⟹ L(s, χ*) ≠ 0 em Re s > 1/2 (H1GRHBase). |L(s, χ)| ≤ q|s|(1 + 1/σ) em Re s > 0 por soma
   parcial; (s − 1)ζ(s) por continuação (H1GRHCresc).
2. Logaritmo holomorfo numa bola, Borel–Carathéodory e três círculos (H1GRHLog) ⟹
   |1/L(σ+iy, χ*)| ≤ exp(M1f(η)·M3f(η, q(|y|+3))^{log 8/log(1/η)}) para σ ≥ 1 − η
   (H1GRHInversa, `inv_L_GRH`).
3. Fator dos primos ≤ z: E_z(w) = ∏_{p≤z}(1 − χ(p)p^{−w})^{−1}, com |E_z| ≤ (1 + log z)^{26} quando
   η·log z ≤ 1 (H1GRHEuler); L(μR_zχ, w) = E_z(w)·L(χμ, w) pelos produtos de Euler (H1GRHEuler2).
4. Peso trapezoidal em [u + 1/2, v + 1/2] com rampas de largura h; transformada de Mellin explícita;
   |ŵ(σ+iy)| ≤ 16V^{σ+1}/(h(1+y²)); inversão de Mellin; 2π·Σ a(n)w(n) = ∫ L(a, 2+iy)ŵ(2+iy)dy
   (H1GRHMellin).
5. Cauchy no retângulo [1 − η, 2] × [−T, T], cotas das bordas e da cauda:
   |Σ a(n)w(n)| ≤ 8M·V^{2−η}/h + 32M·V³/(hT), M = máximo de |E_z·1/L| no retângulo
   (H1GRHRet, `soma_suave_le`).
6. Montagem (H1GRHProp81): χ → χ* nos z-ásperos (q ≤ z); η = (log x)^{−ζ}, de modo que η·log z = 1;
   z = exp((log x)^ζ), T = x³, h = D(log x)^{−A}. M é uma potência fixa de log x e
   D^{−η} ≤ exp(−δ(log x)^{1−ζ}); constante K = 5.

Arquivos, em ordem de compilação: H1GRHBase, H1GRHCresc, H1GRHLog, H1GRHInversa, H1GRHEuler,
H1GRHEuler2, H1GRHMellin, H1GRHRet, H1GRHProp81. Total: 9 arquivos, 3 373 linhas, 132 teoremas.
Registro em `compila_h1_grh.log`: os 9 arquivos com rc 0 e 35 `#print axioms`, todos
`[propext, Classical.choice, Quot.sound]`; sem `sorry` e sem `axiom`.

Do Mathlib: `mellinInv_mellin_eq`, `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`,
`Complex.borelCaratheodory`, Hadamard três retas (`Complex.HadamardThreeLines`),
`EulerProduct.eulerProduct_hasProd`.

## Arquivos da sub-etapa 1.1 (ordem de compilação)

| arquivo | conteúdo |
| --- | --- |
| H1Divisores | τ² ≤ τ₄ ≤ 4·#triplas pequenas; (6.12): Σ_q τ(aq − 2)² ≤ 4(Q(1+ln D)³ + 2D(1+ln D)²); τ(pu) ≤ 2τ(u) |
| H1Nucleos | e(t); ∫₀¹ e(θk)dθ = [k = 0]; arcos maiores 𝔐 com medida ≤ 16L^{3A₀}/Y; ψ₁; H^maj, H^min |
| H1Familia | a_f injetiva, ímpar, ≥ 3; contagens de f; pares com primo comum ≤ Σ_{p∈𝒫₀}(T/p)² |
| H1Contagem | janelas; reagrupamento por k = mn; (9.3) ≤ 19K(1+ln K)³; versões com p \| s, p \| n ≤ (95/2)K(1+ln K)³/√p |
| H1Decomposicao | estrutura `Dados`; `decomposicao`; `lema92i`; `SY_eq` |
| H1Cotas | `cota_Eraw`, `cota_Emaj`, `cota_Enp` |
| H1Assintotica | exp((ln x)^α) ≫ potências de ln x; exp(2(ln x)^β) ≪ x^{1/4} (β < 1) |
| H1Reducao | definições `MaioresArcos`, `MenoresReduzida`; η ≤ 1; a_f ≤ exp(2(ln x)^β); contas de fechamento |
| H1Final | `bilinear_de_arcos` |
| H1Gemeos | `gemeos_de_arcos`, `assintotica_de_arcos` |

Compilação: `bash compila.sh -m Arquivo.lean` no WSL (projeto ~/gemeos_paperlib, Lean v4.36.0;
LEAN_PATH = eh_longa/modulos : cota_vazamento/modulos : h1_lichtman/modulos). Registro em
`compila_h1_etapa11.log`: os 10 arquivos com rc 0 e 46 `#print axioms`, todos
`[propext, Classical.choice, Quot.sound]`. Sem `sorry` e sem `axiom`. Total: 10 arquivos, 3 306 linhas,
105 teoremas.

## Hipóteses que restam e de onde vêm

- `Prop81 ζ` (no lugar de `MaioresArcos`): Proposição 8.1 de Lichtman. Para 0 < ζ < 1 ela segue de
  `GRH` (`prop81_de_GRH`). `GRH`: provada em Lean no repositório openai/math (família 384, commit de
  12/12/2026, Lean v4.34.1), segundo lean/docs/384.md; aqui entra como hipótese nomeada, com o enunciado
  do arquivo de comparação deles; não compilamos aquela prova (a nossa toolchain é Lean 4.36.0).
  Sem a GRH: Lichtman atribui a Prop. 8.1 a Lü–Wang–Wu (arXiv 2610.20242, Proposição 2.2 e (2.11)),
  com ζ no lugar de 0,24 e D ≤ 3x no lugar de D ≤ 2x; a de LWW adapta o Lema 3.9(ii) de
  Matomäki–Shao–Tao–Teräväinen (Forum Math. Pi, 2023), e o cancelamento vem da região livre de zeros
  de Vinogradov–Korobov.
- `MenoresReduzida`: Proposição 9.1 de Lichtman (seções 9–11). Ela usa o Lema A.1 de Lü–Wang–Wu e o
  arcabouço de determinantes do preprint da OpenAI "The Poisson–Dirichlet law for prime predecessors".
- Lichtman 2611.28392 e Lü–Wang–Wu 2610.20242 são preprints sem revisão por pares.

## Sub-etapa 1.3 em andamento (pedido de 13/12/2026: "faça a etapa 1.3 em lean")

Plano em PLANO.md ("Sub-etapa 1.3 — plano"). Alvo: `MenoresAspera` (MenoresReduzida com b
suportada em z-ásperos), pela Proposição 4.2 de Lü–Wang–Wu (§§4.2–4.7); hipótese externa: Lema A.1
de LWW.

Feito (1.3.1, ferramentas), `H13Determinante.lean`, rc 0, axiomas padrão:

- `gram_le`: Σ_{|h|≤A} |Σ_{|k|≤B} u_k e(ξhk)|² ≤ G(A, B, ξ)·Σ_k |u_k|², G = Σ_{|j|≤2B} B(2A+1, ξj).
- `bilinear_det_le`: |Σ_{k,ℓ ∈ [−A,A]×[−B,B]} x(k)y(ℓ)e(ξ·det(k, ℓ))| ≤ G(A, B, ξ)·‖x‖₂·‖y‖₂.
- `gramZ_le`: |ξ − c/d| ≤ 1/d², mdc(c, d) = 1 ⟹ G(A, B, ξ) ≤ (2A+1) + 2(2B/d+1)(3(2A+1) + d(1+log d))
  (lema de Vinogradov do PaperLib).

`H13Operadores.lean`, rc 0, axiomas padrão (sem teorema espectral, só Cauchy–Schwarz):

- `log_convexo`: m_k ≥ 0 e m_{k+1}² ≤ m_k m_{k+2} ⟹ m_1^R ≤ m_0^{R−1} m_R.
- `holder_adjunto` (LWW (4.65)): ‖T*f‖² ≤ (‖f‖²)^{(R−1)/R}·(Re⟨f, (TT*)^R f⟩)^{1/R}.
- `cota_traco` (LWW (4.64)): ‖D(Σ x_i u_i)‖² ≤ (Σ ‖D u_i‖²)(Σ |x_i|²).

`H13Schur.lean`, rc 0, axiomas padrão:

- `schur_ponderado` (LWW (4.39)): somas de linha ≤ R·w_S e de coluna ≤ C·w_T (pesos w > 0, R ≥ 0)
  ⟹ Σ_s m_S(s)|(Af)(s)|² ≤ R·C·Σ_t m_T(t)|f(t)|².

`H13Limpa.lean`, rc 0, axiomas padrão (a aresta limpa, LWW (4.45)–(4.46)):

- `denominador_grande`: φ a distância > δ das frações de denominador ≤ Q, |ξ| ≤ Ξ,
  1/(N+1) + Ξ/Y ≤ δ ⟹ φ + ξ/Y tem aproximação reduzida c/d com Q < d ≤ N, |· − c/d| ≤ 1/d².
- `aresta_limpa`: |Σ_{k,ℓ∈R} x(k)y(ℓ)ψ₁(det(k,ℓ)/Y)e(φ det(k,ℓ))| ≤
  (Ĉ·G_bom + (4B+1)(2A+1)·C_ψ·2/Ξ)·‖x‖₂‖y‖₂, G_bom = (2A+1) + 2(2B/(Q+1)+1)(3(2A+1) + N(1+log N)).
  Com Q = L^{A₀}, N ≈ Y/L^{A₀}, Ξ ≈ L^{A₀}, AB ≍ Y: ganho L^{−A₀}log Y + Y^{−0,1}log Y.

`H13Vetores.lean`, rc 0, axiomas padrão:

- `decomp_cramer` (LWW (4.40)): det(z, w) = 1 ⟹ z′ = det(z, z′)·w + det(z′, w)·z.
- `reticulado_D`: D sem fator quadrado, det(z*, w*) = 1, todo primo p | D divide det(z*, z) ⟹
  z = h z* + k w* com D | k.
- `conta_congruencia` (LWW (4.49)): p ∤ b₀ ⟹ #{(h, ℓ) ∈ [−A,A]×[−B,B] : p | a₀h + b₀ℓ} ≤
  (2A+1)((2B+1)/p + 1).

`H13Reticulado.lean`, rc 0, axiomas padrão (a redução de LWW (4.42)–(4.44), sem Minkowski):

- `existe_minimo`: o reticulado {(ℓ/Y, h + ℓα)} tem vetor mais curto k₀ (norma do máximo λ ≤ Y^{−1/2},
  por Dirichlet).
- `curto_grande`: ‖kα‖ > Y^{−0,7} para 1 ≤ k ≤ Y^{0,2} ⟹ λ ≥ Y^{−0,8}.
- `minimo_primitivo`, `completa_base`, `base_reduzida`: k₀ primitivo; existe k₂′ com det(k₀, k₂′) = 1 e
  norma ≤ 3/(2Yλ).
- `coordenadas_caixa`: ponto de norma ≤ c ⟹ coordenadas |det(k, k₂′)| ≤ 3c/λ, |det(k₀, k)| ≤ 2cYλ
  (caixa A′ ≍ 1/λ, B′ ≍ Yλ, A′B′ ≍ Y).

Feito (1.3.2, a ponte (9.12) e o Lema 9.3), pedido "continue a etapa 1.3" (13/12/2026). Uso tuplas
ordenadas de primos no lugar do produto c: o estado é ((x, y), t), t i : Fin (nA+1) → 𝒫_i injetiva com
∏t | x; o peso κ_J de (9.9) vira V^{−(nA+1)} e o fator (J!)^k de (9.11) some.

`H13Tuplas.lean`, rc 0, axiomas padrão:

- `massa_succ`, `massa_le`: massa S w n = Σ_{tuplas injetivas} ∏ w; 0 ≤ massa ≤ (Σ_S w)^n.
- `um_menos_massa_le`: 0 ≤ w ≤ m em S, Σ_S w ≤ 1 ⟹ 1 − massa ≤ n(1 − Σ_S w) + n²m.
- `um_menos_prod_le`, `soma_pi_massa`, `insertNth_injective_iff`.

`H13Estados.lean`, rc 0, axiomas padrão: as definições de (9.7)–(9.10) — `DadosOp` (Dados + nA, M, N),
V_i, V, w_i(p) = 1/(pV_i), `Tup`, `estados Dd` (caixa B = [Dd·Y·M, 16·Dd·Y·M] × [N, 2N], primitivos),
`fv` (f(v, t) = ν(x/c)b(y)), `termoT`/`nucleo` (o núcleo de T: média sobre as (nA+1)^k posições do primo
que sai; (Dd/d)V⁻¹η(a/Y)η(b/Y)H^min(det(v,v')/d; a, b)), `Pair Dd` = Σ_{s,s'} f(s)T(s,s')f(s'); e os
fatos de tuplas (`prodTup_ins`, `ins_mem_Tup`, `compat_ins`).

`H13Ponte.lean`, rc 0, axiomas padrão:

- `Pair_eq`: Pair Dd = Σ sobre configurações (d, b, a, P, P') de [disponível, Dd ≤ d < 2Dd, (b·d·m, s) e
  (a·d·r, n) na caixa e primitivos]·(Dd/d)/V·pp·H^min (bijeção pares de estados ↔ configurações).

`H13Diadico.lean`, rc 0, axiomas padrão:

- `condEst_auto`: no suporte (a ∈ [Y, 4Y], 2^e ≤ d < 2^{e+1}, m e y na caixa) a condição de caixa (9.7)
  vale sozinha.
- `somaDiadica_eq`: Σ_{e<E} V²V^{−(nA+1)}2^{−e}·Pair(2^e) = Σ_c [disp, primitivos]·pp·H^min/(V^{nA}d).

`H13Massa.lean`, rc 0, axiomas padrão:

- `cop_m_s`, `cop_r_n`: no suporte de pp·H^min com (a,b) = 1, (b,s) = 1, (a,n) = 1, vale (m, s) = (r, n) = 1
  (p | (m, s) ⟹ p > z e p | t, |t| < 9Y ≤ z ⟹ t = 0 ⟹ b | s; o argumento de Lichtman antes de (9.7)).
- `ponte_912` (identidade (9.12)): somaDiadica E = SminAux = Σ_{(9.4)} pp·H^min·Maux(a·b·n·s), com
  Maux(N) = Σ das tuplas ordenadas de nA primos distintos de cada 𝒫_i, todos ∤ N, de ∏ w_i(p).

`H13Lema93.lean`, rc 0, axiomas padrão:

- `Maux_le` ((9.14)): 0 ≤ Maux(N) ≤ 1, 1 − Maux(N) ≤ k(nA·ω(N)·m + nA²·m) se w_i(p) ≤ m.
- `soma_abs_le` ((9.2)–(9.3)): Σ_{(9.4)} ‖pp‖‖H^min‖ ≤ ⌊4Y⌋²·Bb²·(W + Wmaj), W = 4(((K+2)/Y)(1+ln Dd)³ +
  2Dd(1+ln Dd)²), Wmaj = (16L^{3A₀}/Y)·19K(1+ln K)³.
- `lema93` (Lema 9.3): ‖SminPrim − somaDiadica E‖ ≤ k(nA·Ω·m + nA²·m)·⌊4Y⌋²·Bb²·(W + Wmaj), com
  d < 2^E para toda tupla auxiliar, w_i(p) ≤ m, ω(a·b·n·s) ≤ Ω, V_i > 0.

`H13Lema95.lean`, rc 0, axiomas padrão (pedido "continue a etapa 1.3", 13/12/2026), o Lema 9.5 em forma
abstrata (matriz hermitiana A nos estados, vetor π s = (x, y), caixa X₁ ≤ x ≤ 16X₁ com v primitivo):

- `caminho`: se A(s,t) ≠ 0 ⟹ |det(π s, π t)| ≤ K₀, então (A^n)(s,t) ≠ 0 ⟹ |σ(π s) − σ(π t)| ≤ n·K₀/X₁²
  (σ = y/x); `det_de_sig`: |det| ≤ (16X₁)²·|Δσ|.
- `conta_det`: v primitivo ⟹ #{w na caixa : |det(v, w)| ≤ K} ≤ 17(2K+1).
- `holder_auto`: T autoadjunto ⟹ ‖⟨f, Tf⟩‖ ≤ ‖f‖^{2−1/R}·‖T^R f‖^{1/R} (a partir de `holder_adjunto`).
- `lema95` ((9.23)): ‖⟨f, Af⟩‖ ≤ ‖f‖^{2−1/R}·(F²·17(2K+1)·T_R)^{1/(2R)}, K = ⌈512·R·K₀⌉,
  T_R = Σ_v ‖A^R u_v‖², para f(s) = F(π s) com ‖F‖ ≤ F.

`H13Hermitiano.lean`, rc 0, axiomas padrão:

- `Hmin_neg_swap`: H^min(−t; b, a) = conj H^min(t; a, b); `Tmat_herm`, `Amat_herm`: T e A = GTG são
  hermitianas (G = indicador de um predicado `bom`; os testes (9.15)–(9.16) entram depois).
- `nucleo_suporte`: T(s, s') ≠ 0 ⟹ |det(v, v')| < 18·D·Y; `caixa_estados`: D·Y·M ≤ x ≤ 16·D·Y·M.
- `lema95_estados`: (9.23) para A = GTG nos estados de escala D, com K₀ = 18·D·Y.

`H13Fibras.lean`, rc 0, axiomas padrão:

- `prodTup_unico`, `fv_constante`: se f(v, c) ≠ 0 então x/c é z-áspero e o produto ativo é único,
  logo f(v, c) = f(v) (Lichtman após (9.8)).
- `lema95_f`: (9.23) para o vetor f verdadeiro: ‖⟨f, Af⟩‖ ≤ ‖f‖^{2−1/R}(Bb²·17(2K+1)·T_R)^{1/(2R)},
  K = ⌈512·R·18·D·Y⌉.

Pedido "pode continuar" (13/12/2026), quatro arquivos, todos rc 0, axiomas padrão:

`H13Norma.lean`:

- `inner_fE_T`, `inner_fE_A`: ⟨f, Tf⟩ = `Pair` (o pareamento da ponte (9.12)) e ⟨f, Af⟩ = `PairA`.
- `identidade_919`: (9.19) na forma de núcleo, Pair − PairA = Σ(1−G)f·T·f + ΣGf·T·(1−G)f.
- `norma_f_921` ((9.21)): κ·‖f‖² ≤ 16·Bb²·D·Y·M·(N+1), κ = V^{−(nA+1)} (via `massa_Tup_le`:
  Σ_t 1/(V^n·∏t) = ∏_i massa ≤ 1).
- `cota_fAf`: (9.23) com (9.21): κ·|⟨f, Af⟩| ≤ (16Bb²DYM(N+1))^{1−1/(2R)}·(Bb²·17(2K+1)·κT_R)^{1/(2R)}.

`H13Montagem9.lean` (a seção 9 montada):

- `cota_somaDiadica`, `prop91_de_94_96`: ‖SminPrim‖ ≤ (erro do Lema 9.3) + Σ_{e<E} (V²/2^e)·(ε(e) +
  (16Bb²·2^e·Y·M(N+1))^{1−1/(2R)}·(Bb²·17(2K_e+1)·δ(e))^{1/(2R)}), com as hipóteses próprias, por escala
  D = 2^e: κ·|⟨f,Tf⟩ − ⟨f,Af⟩| ≤ ε(e) (forma explícita do Lema 9.4) e κ·T_R ≤ δ(e) (forma explícita da
  Prop. 9.6). O §9 inteiro está em Lean; o que resta são essas duas desigualdades (§10 e §11).

`H13BomEstado.lean` (§9.3):

- `rV` (r_v = x₀/x, y·x₀ ≡ 1 mod x); `teste1` ((9.15)), `teste2` ((9.16)), `bomR`, `bomL` (o predicado
  de bom estado que entra em A = GTG).
- `cob`, `cob_ge`: {r ∈ [0,1] : ‖n·r‖ ≤ δ} coberto por n+1 intervalos de comprimento 2δ/n.
- `domina_ruim`: [estado ruim] ≤ maj1 + maj2 (somas ponderadas de indicadores de intervalos de r; a
  segunda com o fator e^{λ/4} de Markov e os pesos de T_f). É (9.17) na forma que a contagem por
  intervalos (Cor. 10.1, intervalo I₃ em r) usa.
- `len1_le`, `len2_le`: comprimentos ponderados.

`H13Teste917.lean`:

- `soma_geom_espacada`, `soma_lam_erase`, `card_prodsZ_le`: #Z ≤ e^{2λ_{i*}/7} (índices de J com folga ≥ 3).
- `cota_917` ((9.17)): len1 + len2 ≤ 4(nA+1)^k·Y^{−1/2} + 2^k·400(nA+1)^{2k}·e^{−(5/28)(ln x)^α}.

Pedido "continue a etapa 1.3" (13/12/2026, depois de "pode continuar"): o Lema 9.4 (§10), seis
arquivos, todos rc 0, axiomas padrão:

`H13Cor101.lean`:

- `x0V` (x₀ com y·x₀ ≡ 1 mod x; `x0V_inv`), `contaCor` (vetores primitivos na caixa com r_v num
  intervalo e p | x·u₁ + x₀·u₂ para p ∈ ps — a reta prescrita ℓ_p(v₀) = F_p·u_p) e `Cor101 C θ`: a
  Corolário 10.1 de Lichtman como proposição (main term A·B₀·|I₁||I₂||I₃|·(6/π²)·∏ 1/(p+1), erro
  C·A·B₀·(∏p)⁵·min(A,B₀)^{−θ}). Vem do Lema A.1 de Lü–Wang–Wu somado sobre as classes mod S.
- `intW`, `intW_de_tau`, `tau_de_intW`: a janela de r em que 1/16 ≤ w₁ + r·w₂ ≤ 16.
- `soma_sobreposicao`: Σ_{w₁} |[a,b] ∩ [0,1] ∩ janela(w₁, w₂)| ≤ 33(b − a).

`H13Conta.lean`: `cntF` (contagem ponderada Σ q·g(ρ)), `CotaIntervalo` (cota K·(b−a) + E por
intervalo) ⟹ `cntF_cob`, `cntF_maj1`, `cntF_maj2` (cota K·len + E·num para as majorantes de (9.17)).

`H13Relativo.lean`: coordenadas relativas `w1R`, `w2R` (x' = x·w₁ + x₀·w₂, y' = y·w₁ + y₀·w₂,
w₂ = −det(v,v')); `rel_inj`, `gcd_w` (v' primitivo ⟹ mdc(w₁,w₂) = 1), `tau_rel` (x'/x = w₁ + r_v·w₂);
`soma_termoT_le`: Σ_{s'} ‖T_l(s,s')‖ ≤ [D ≤ d]/V·Σ_{g compatível} Σ_k ‖H^min(k; a_g, b)‖·#{w₁ admissíveis}.

`H13Lema94.lean`: `prod_ps_inv_le` (∏_{p | c·a_g} 1/(p+1) ≤ 1/(c·a_g)), `soma_inv_aProd`
(Σ_g 1/a_g = V), `soma_estados`, `pair_menos_pairA_le` ((9.19) + T hermitiana: ‖Pair − PairA‖ ≤
2Bb²·Σ_{s ruim} Σ_{s'} ‖T‖), `soma_Hmin_le` (Σ_k ‖H^min‖ ≤ 1 + #K·16L^{3A₀}/Y), `cota_alvo` (a cota
por intervalo a partir de `Cor101` e da sobreposição), `conta_ruins` (via `domina_ruim`).

`H13Lema94Final.lean`: `lema94` — **o Lema 9.4 em forma explícita**: com `Cor101 C θ` (C ≥ 0),
κ·‖Pair D − PairA bomL D‖ ≤ 2Bb²·Hs·(33·15·(6/π²)·D·Y·M·N·εb +
(2⌈18DY⌉+17)·C·DYM·N·Sb⁵·min(DYM,N)^{−θ}·Nb·κ·#Tup·#𝒜/V), onde εb ≥ len1 + len2 (ver `cota_917`),
Nb ≥ num1 + num2, Sb ≥ c·a_g, Hs ≥ Σ_k ‖H^min‖. Prova pela forma discreta da média de uma aresta:
para cada (t, l, g, k) e cada w₁, a Cor. 10.1 é aplicada à caixa (x/A ∈ [1,16], y/N ∈ [1,2], r_v num
intervalo de `maj1`/`maj2` cortado pela janela de w₁), com as retas horizontais para p | c e pela
direção (w₁, w₂) para p | a_g.

`H13Prop91.lean`: `prop91_de_cor101_96` — **Prop. 9.1 explícita** a partir de `Cor101` e da forma
explícita da Prop. 9.6 (h96, com G = indicador de `bomL`).

Registro `compila_h13.log`: os 25 arquivos H13* com rc 0 e 88 `#print axioms`, todos `[propext,
Classical.choice, Quot.sound]`; sem `sorry`. Total: 7 430 linhas, 265 teoremas.

## Feito depois (13–14/12/2026, pedidos "continue a etapa 1.3" / "continue até terminar")

Todos rc 0, axiomas padrão, sem `sorry` (registro em `compila_h13.log`):

- `H13LemaA1.lean`: `LemaA1 C` (o Lema A.1 de Lü–Wang–Wu como proposição) e
  `cor101_de_lemaA1 : LemaA1 C → 0 ≤ C → Cor101 C (1/100)` (classes de SL₂(Z/SZ), CRT).
  `H13Prop91A1.lean`: `prop91_de_lemaA1_96` (Prop. 9.1 explícita só com `LemaA1` e h96).
- §11, posto de colisão em forma abstrata: `H13Colisao` (fórmula de produto para "todos distintos",
  florestas, #{posto = r} ≤ 3n^{2r}), `H13Processo` (expansão em histórias, `schur_opK`),
  `H13ColisaoAbs`, `H13ColisaoBaixo`, `H13ColisaoAlto`, `H13ColisaoFinal` (`cota_colisao`).
- `H13Memoria.lean`: o processo com memória (pares (primo, reta) pendentes; `transM`, `ini`, `fim`,
  pesos `bwMedio`, `bwVerd`; `linP_iff`: mesma reta mod p ⟺ p | det).
- `H13Instancia.lean`: o momento com nascimentos distintos `momento bw D B N v₀` e
  `momento_medio_le` (cota pelo posto de colisão, com as hipóteses hK, hKc, hAr das arestas).
- `H13Cruas.lean` (14/12): as cotas cruas — `linha_transM`, `coluna_transM`, `linha_prescrita`
  (= hAr com Rr = Rcru B) e `norma_crua` (= hKc com ρc² = Rcru B·Ccru B).
- A hipótese hK (norma assinada da aresta média), 14/12:
  - aresta limpa: `H13Parseval`, `H13LimpaFina`, `H13Bloco`, `H13MatrizPosicao`, `H13Conversao`,
    `H13LimpaEstados`, `H13ArestaLimpa` (`norma_limpa`);
  - ligadas: `H13Ligadas` (ligada = crua − maior; `hK_de_partes`), `H13ContaReta`, `H13SomasAbst`,
    `H13TransK`, `H13Maior` (`norma_maior`);
  - parte crua com o teste 2: `H13Fase` (`no_maximo_dois`, `fase_alvo`), `H13CruaNucleo`
    (`nucleo_cru`: no máximo dois valores de U = d_l·Z·T_f por primo que volta, U determina (l, a)),
    `H13CruaLinha` (`linha_brutoI`), `H13NormaAssinada` (`coluna_brutoS`, `norma_bruto` e
    `hK_explicita`: ‖E‖² ≤ 3(rhoLimpa + rhoBruto + rhoMaior), que é a hipótese hK de `momento_medio_le`).
  Registro: 51 arquivos em `compila_h13.log`.
- A bijeção passeios ↔ histórias com memória (item (c)), 14/12: `H13Passeio` (`TR_hist`: T_R como soma
  de passeios), `H13Vidas` (vidas dos primos; escolha canônica "guardar ⟺ volta"), `H13Registros`
  (endereços e distinção), `H13Genuino` (histórias de peso não nulo são genuínas), `H13Bijecao`
  (`momento_verd_eq` e `traco_momento`: V^{−(nA+1)}·T_R = Σ_{v₀} Re momento(bwVerd, 2R, v₀), com a
  memória limitada por B ≥ 2R·|J|). Registro: 56 arquivos.
- 14/12, depois: `H13BijecaoGeral` (`momento_geral_eq`: o momento com qualquer peso de nascimento é
  V^{−(nA+1)} vezes uma soma de passeios) e `H13CruaRefinada` (correção da parte crua: `norma_bruto2`,
  `hK_explicita2`; a cota de `hK_explicita` tinha o fator (1+B)^k do tamanho da memória multiplicando o
  ganho, o que a tornava inútil na assintótica; agora cada lado com ganho é pareado com um lado O(1),
  como em Lichtman (11.13)). Registro: 59 arquivos.

## Feito: sub-etapa 1.3 fechada (14/12/2026, pedidos "continue" e "precisamos acelerar")

Teorema principal, `H13Menores.lean`:

    menores_de_lemaA1 : 0 < α < β < 1/2, β < ζ, ParticaoUnidade η, 0 ≤ C₁, LemaA1 C₁
                        ⟹   MenoresReduzida α β ζ η

Corolários, `H1GRHA1.lean`:

- `bilinear_de_GRH_A1`: 0 < α < β < 1/2, β < ζ < 1, GRH, LemaA1 C₁ ⟹ BilinearLichtman α β ζ (H1).
- `gemeos_de_GRH_A1`: 0 < c < 1/6, EHLonga c, GRH, LemaA1 C₁, BVMoebius ⟹ para todo M existe primo
  p ≥ M com p + 2 primo.
- `assintotica_de_GRH_A1`: com as mesmas hipóteses, Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖N + o(N).

Caminho da prova, depois de `momento_medio_le` e `traco_momento`:

- h96 explícita: `H13H96Reducao`, `H13CotaPi`, `H13NascMemoria`, `H13SomaCHPi`, `H13CaminhosMemoria`,
  `H13LinhaMemoria`, `H13H96Pi`, `H13CotasDados`, `H13H96Final` (`h96_final`, com o truncamento livre
  Nt na aresta limpa).
- `H13Prop91H96` (`prop91_h96`): a Prop. 9.1 explícita só com `LemaA1` e as condições dos dados.
- Cotas em L = ln x: `H13Vi` (1/3 ≤ V_i ≤ 1, Mertens explícito), `H13Suporte` (SminPrim = 0 fora de
  e^{L^α}/4 < Y ≤ e^{2L^β}), `H13MomSimples`, `H13NormasL`, `H13CblocoY`, `H13MomL`, `H13TermoR`,
  `H13Num`, `H13Lado`, `H13Tau`, `H13EpsGamma`, `H13Escala1`, `H13Partes`.
- `H13Regime` (as escolhas dos parâmetros como funções de L e a estrutura `Regime` das desigualdades
  em L) e `H13Escala` (`menores_escala`: numa escala fixa, ‖SminPrim‖ ≤ M·N·Y·L^{−A}).
- `H13AssintFerr`, `H13RegimeA`–`H13RegimeE` (cada desigualdade do regime para L grande) e
  `H13Menores` (`ev_Regime`, `menores_de_lemaA1`).
- Escolhas: δ' = min(δ, 1), jj = (1 − 2β)/4, γ₀ = β/2 + 3/4, A₁ = A + 2C + 3,
  k = ⌈(4A₁ + 9)/jj⌉ + 1, A₀ = 2A₁ + 6, c₂ = 6A₀ + k + 1, K = 1; nA = ⌊L^{jj}⌋, R = ⌊L^{1/2}⌋,
  r₀ = ⌊L^{(1−α)/2}⌋, B = 2Rk, Nt = ⌈Y/L^{A₀}⌉, Ξ = L^{A₀}, número de células ⌈e^{δ'L/200}⌉.

Nome trocado em 14/12/2026: o lema `intInd_cont` existia com o mesmo nome em `H13Parseval` e em
`H1ArcoA`; em `H1ArcoA` ele passou a se chamar `intInd_contA`, para que as duas cadeias possam ser
importadas juntas (em `H1GRHA1`). A matemática não mudou.

## Hipóteses de `gemeos_de_GRH_A1`

- `GRH`: hipótese de Riemann generalizada (enunciado de `H1GRHBase.lean`).
- `LemaA1 C₁`: Lema A.1 de Lü–Wang–Wu (arXiv 2610.20242, Apêndice A), enunciado em `H13LemaA1.lean`.
- `EHLonga c`: a EH longa no resíduo −2 (eh_longa).
- `BVMoebius`: Bombieri–Vinogradov para μ com peso τ₄ (cota_vazamento).

## Compilação completa

`../compila_tudo.sh` calcula a ordem de importação dos 197 arquivos (eh_longa, cota_vazamento,
h1_lichtman) e compila tudo do zero num diretório novo; o registro é `../compila_tudo.log`.

## Etapa 2 (14/12/2026): a GRH sai da cadeia

Pedido: "contine com a etapa 2" (rota de Vinogradov–Korobov). Registro: `compila_h2.log`.

* Teorema final: `gemeos_de_A1` (H2Final): para 0 < c < 1/6, `EHLonga c`, `LemaA1 C₁` (C₁ ≥ 0) e
  `BVMoebius` implicam que para todo M há primo p ≥ M com p + 2 primo; `assintotica_de_A1` dá
  Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖N + o(N); `bilinear_de_A1` dá H1 só a partir do Lema A.1 (2/3 < ζ < 1).
* Caminho: a Prop. 8.1 sai da entrada analítica `EntradaZf` (H2Ret, H2Soma, H2Entrada); a entrada sai
  das alturas pequenas (região clássica com Siegel, PaperLib: H2Pequenas, H2PequenasL) e das alturas
  grandes (`RegiaoVKAlta`: H2Grandes, H2VK); `RegiaoVKAlta` é provada em H2Richert, H2Blocos,
  H2ZeroFreeQ, H2Bolas, H2RegiaoQ, H2Disco, H2InversaQ, H2Final a partir das somas de caracteres de
  Vinogradov–Korobov e da maquinaria de Blaschke da PaperLib (google-deepmind/formal-papers 73c76b4).
* Módulos da PaperLib usados (compilar uma vez com `lake build +...`): MoebiusAsymptotics.SiegelWalfisz,
  LSeries.ZetaReciprocalBound, LFunctions.RichertStripBound, LFunctions.PostnikovBounds,
  LFunctions.PostnikovLargeN, LFunctions.DirichletBlaschke, LFunctions.KorobovZeroFree.
* Código copiado da PaperLib (Apache-2.0), com a origem no cabeçalho: H2Richert (seções 2–4 de
  RichertStripBound), H2ZeroFreeQ, H2Bolas e H2RegiaoQ (adaptações de DirichletZeroFree).
* Hipóteses que restam: `EHLonga c` (conjectura), `LemaA1 C₁` (Lü–Wang–Wu, preprint), `BVMoebius`
  (Murty–Vatwani).

## Lema A.1 de Lü–Wang–Wu provado (14/12/2026)

Pedido: "podemos tentar formalizar o lema A.1?" — "o Lema A.1 de Lü–Wang–Wu"; "continue até
terminar". Registro: `compila_a1.log`.

* Teorema: `lemaA1_provado : LemaA1 Cfin` (HA1Involucao), com o enunciado de `H13LemaA1.lean`.
* Corolários (HA1Final), todos sem a hipótese `LemaA1`:
  - `cor101_provado` (Corolário 10.1 de Lichtman) e `menores_provado` (Proposição 9.1, forma (9.4));
  - `bilinear_provado`: H1 (`BilinearLichtman α β ζ`) para 0 < α < β < 1/2, β < ζ < 1, 2/3 < ζ;
  - `gemeos_de_EH_BV`: `EHLonga c` e `BVMoebius` (0 < c < 1/6) implicam infinitos primos gêmeos;
  - `assintotica_de_EH_BV`: Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖N + o(N) sob as mesmas hipóteses.
* Caminho:
  - HA1Hiperbole: contagem torcida na hipérbole x·y ≡ w (mod q) com y ≡ y₀ (mod s), pela expansão
    em somas de Kloosterman e pela cota de Estermann da PaperLib;
  - HA1Mudanca: para u fixo, a fibra de `contaA1` é essa contagem com módulo u·mdc(u, S);
  - HA1Principal: κ_S·∏(1 − p⁻²) = 6/π², nUnid = u·ρ_S(u), a soma de ρ_S(u) na progressão;
  - HA1Caso1: o caso A ≤ B₀;
  - HA1Involucao: a involução g ↦ g̃ dá o caso B₀ < A.
* Módulos da PaperLib usados (compilar uma vez com `lake build +...`):
  NumberTheory.Farey.ModularHyperbola (que traz Kloosterman.CompositeBound) e
  NumberTheory.ArithmeticFunction.HyperbolaMethod.
* Código copiado da PaperLib (Apache-2.0), com a origem no cabeçalho: a expansão de Fourier e a soma
  com √mdc (HA1Hiperbole), `tsum_inv_desloc_le` (HA1Principal).
* `conta_classe` de HA1Principal foi renomeado `conta_classe_mod`: o nome colidia com o de H13Vetores.
* Números: 6 arquivos HA1*, 3039 linhas, 84 teoremas, todos rc 0, axiomas padrão, sem sorry.
* Hipóteses que restam na cadeia dos gêmeos: `EHLonga c` (conjectura) e `BVMoebius` (Murty–Vatwani).

## BVMoebius provado: Bombieri–Vinogradov para μ com peso τ₄ (15/12/2026)

Pedido: "BVMoebius é teorema de Murty–Vatwani (Prop. 3), mas não está formalizado aqui. faça".
Registro: `compila_bv.log`. Namespace `BVMu` (os corolários ficam em `H1Lichtman`).

* Teorema: `bvMoebius_provado : CotaDoVazamento.BVMoebius` (HBVFinal), com o enunciado de
  `cota_vazamento/VazamentoTipoIBase.lean`: resíduos a(q) quaisquer (não só coprimos), cortes
  t(q) ≤ Y, peso τ₄(q), Q ≤ √Y/(ln Y)^B.
* Corolários (HBVGemeos), só com a hipótese `EHLonga c` (0 < c < 1/6):
  - `gemeos_de_EH`: infinitos primos gêmeos;
  - `assintotica_de_EH`: Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖N + o(N).
* Caminho:
  - HBVBase: Ts s χ y = Σ_{n≤y, (n,s)=1} μ(n)χ(n); a coprimalidade por Möbius; Pólya–Vinogradov com
    o fator τ(s); o desdobramento Ts = Σ_{a s-liso} χ(a)·M_χ(y/a); Rankin #{a ≤ N s-liso} ≤ √N·4^{ω(s)};
  - HBVTipoII: o Tipo II de Vaughan por Perron + grande crivo, com coeficientes gerais α, β
    (cópia adaptada de PaperLib Sieve/TypeIIPerron);
  - HBVGrande: identidade de Vaughan para μ (PaperLib MoebiusAsymptotics/ExpSum), o Tipo I com τ(s),
    o teorema dos condutores grandes;
  - HBVPequeno: Siegel–Walfisz para μ (PaperLib) + desdobramento + Rankin para condutores
    d ≤ (log x)^{2A+20};
  - HBVReducao: resíduo qualquer a ↦ e = mdc(a, q), ortogonalidade módulo q/e, caráter primitivo;
  - HBVSoma: a soma em q reindexada por q = e·r·j (e = mdc, r = condutor);
  - HBVSemPeso: `bv_sem_peso` (BV para μ sem peso, resíduo qualquer);
  - HBVFinal: o peso τ₄ por Cauchy–Schwarz (τ₄ ≤ τ³, Σ τ^k/q ≤ H^{2^k}).
* Módulo da PaperLib compilado nesta etapa: NumberTheory.MoebiusAsymptotics.ExpSum (22 s).
* Opções locais: `maxHeartbeats 1000000` em dois teoremas de HBVGrande (a cópia do teorema da PaperLib
  com o contexto maior) e `maxRecDepth 8000` num lema aritmético de HBVFinal (o linter estourava).
* Números: 9 arquivos HBV*, 3633 linhas, 91 teoremas e lemas, todos rc 0, axiomas padrão, sem sorry.
* Hipótese que resta na cadeia dos gêmeos: `EHLonga c` (conjectura).
