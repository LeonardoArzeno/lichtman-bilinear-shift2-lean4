/-
# Prop. 9.1 de Lichtman (forma explícita) a partir da Corolário 10.1 e da Prop. 9.6   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3". Junta `prop91_de_94_96` (H13Montagem9: a seção 9 montada)
  com `lema94` (H13Lema94Final: o Lema 9.4 a partir da Corolário 10.1). O que resta como hipótese é a
  Corolário 10.1 (`Cor101`) e a forma explícita da Proposição 9.6 (h96), com G = indicador de `bomL`.

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas no enunciado)
  * `prop91_de_cor101_96` : ‖SminPrim‖ ≤ (erro explícito do Lema 9.3)
        + Σ_{e<E} (V²/2^e)·(ε₉₄(e) + (16Bb²·2^e·Y·M(N+1))^{1−1/(2R)}·(Bb²·17(2K_e+1)·δ(e))^{1/(2R)}),
    com ε₉₄(e) = 2Bb²·Hs·(33·15·(6/π²)·2^e·Y·M·N·εb
                         + (2⌈18·2^e·Y⌉+17)·C·2^e·Y·M·N·Sb⁵·min(2^e·Y·M, N)^{−θ}·Nb·κ·#Tup·#𝒜/V).

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` : a Corolário 10.1 de Lichtman (hipótese própria; H13Cor101).
  * h96 : para cada e < E, κ·T_R(2^e) ≤ δ(e) com A = G·T·G, G = indicador de `bomL`
          (forma explícita da Prop. 9.6 de Lichtman, §11; hipótese própria).
  * as condições de tamanho do `lema93` e do `lema94`, e as cotas uniformes εb, Nb, Sb, Hs.

DE ONDE VÊM AS HIPÓTESES
  * `Cor101`: Lema A.1 de Lü–Wang–Wu (Apêndice A) somado sobre as classes mod S.
  * h96: Lichtman §11 (vidas dos primos, arestas sujas, posto de colisão).
  * Hs: `soma_Hmin_le` dá Hs = 1 + (2⌈9Y⌉+1)·16L^{3A₀}/Y; εb: `cota_917`.
-/
import H13Lema94Final
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-- **Prop. 9.1 de Lichtman** (forma explícita) a partir da Corolário 10.1 e da forma explícita da
Prop. 9.6 (hipóteses próprias `hC`, `h96`). -/
theorem prop91_de_cor101_96 {Bb : ℝ} {K Pp : ℕ} (H : O.toDados.Hip Bb K Pp) (HC : O.HipCaixa)
    (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.wP i p ≤ m) {Ω : ℝ} (hΩ0 : 0 ≤ Ω)
    (hΩ : ∀ f ∈ Afam O.α O.x O.J, ∀ g ∈ Afam O.α O.x O.J, ∀ P ∈ O.caixa, ∀ P' ∈ O.caixa,
      ((aProd f * aProd g * P.2 * P'.2).primeFactors.card : ℝ) ≤ Ω)
    {E : ℕ} (hE : ∀ dt ∈ O.Tup O.nA, prodTup dt < 2 ^ E) (Q₀ : ℕ) (hQ₀ : K ^ 3 ≤ Q₀ ^ 4)
    {C θ : ℝ} (hC : Cor101 C θ) (hC0 : 0 ≤ C)
    (hA2 : 2 ≤ O.Y * O.M) (hN2 : 2 ≤ O.N)
    (hδ₁ : O.Y ^ (-(7 / 10 : ℝ)) < 1)
    (hδ₂ : ∀ I ∈ O.J.powerset, I.Nonempty → 100 * Real.exp (-lam O.α O.x (I.sup id)) < 1)
    {εb Nb Sb Hs : ℝ} (hεb0 : 0 ≤ εb) (hNb0 : 0 ≤ Nb) (hSb0 : 0 ≤ Sb) (hHs0 : 0 ≤ Hs)
    (hεb : ∀ t ∈ O.Tup (O.nA + 1), O.len1 t + O.len2 t ≤ εb)
    (hNb : ∀ t ∈ O.Tup (O.nA + 1), O.num1 t + O.num2 t ≤ Nb)
    (hSb : ∀ t ∈ O.Tup (O.nA + 1), ∀ g ∈ Afam O.α O.x O.J, (prodTup t : ℝ) * aProd g ≤ Sb)
    (hHs : ∀ g ∈ Afam O.α O.x O.J, ∀ b' : ℕ,
      ∑ k ∈ Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉, ‖Hmin O.L O.A₀ O.Y k (aProd g) b'‖ ≤ Hs)
    {R : ℕ} (hR : 1 ≤ R) (δ : ℕ → ℝ)
    (h96 : ∀ e < E, (O.V ^ (O.nA + 1))⁻¹ *
      TRsoma (O.piV ((2 : ℝ) ^ e)) (O.Amat O.bomL ((2 : ℝ) ^ e)) R ≤ δ e) :
    ‖O.SminPrim‖
      ≤ O.J.card * (O.nA * Ω * m + (O.nA : ℝ) ^ 2 * m) * ((⌊4 * O.Y⌋₊ : ℝ) ^ 2 *
          (Bb ^ 2 * (4 * (((K : ℝ) + 2) / O.Y * (1 + Real.log Q₀) ^ 3 +
            2 * Q₀ * (1 + Real.log Q₀) ^ 2))
          + Bb ^ 2 * (16 * O.L ^ (3 * O.A₀) / O.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))))
        + ∑ e ∈ Finset.range E, O.V ^ 2 / 2 ^ e *
          (2 * Bb ^ 2 * (Hs * (33 * 15 * (6 / Real.pi ^ 2) * ((2 : ℝ) ^ e * O.Y * O.M * O.N) * εb
            + ((2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 : ℤ) : ℝ) *
              (C * ((2 : ℝ) ^ e * O.Y * O.M) * O.N * Sb ^ 5 *
                (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-θ)) * Nb *
              ((O.V ^ (O.nA + 1))⁻¹ * (O.Tup (O.nA + 1)).card *
                ((Afam O.α O.x O.J).card / O.V))))
          + (16 * Bb ^ 2 * ((2 : ℝ) ^ e * O.Y * O.M) * (O.N + 1)) ^ (1 - 1 / (2 * (R : ℝ))) *
          (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
            δ e) ^ (1 / (2 * (R : ℝ)))) := by
  refine prop91_de_94_96 H HC HS hV hm0 hm hΩ0 hΩ hE Q₀ hQ₀ O.bomL hR _ δ ?_ h96
  intro e _
  have h2e : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have hYM : 0 ≤ O.Y * O.M := by linarith
  have hA2' : 2 ≤ (2 : ℝ) ^ e * O.Y * O.M := by
    have : O.Y * O.M ≤ (2 : ℝ) ^ e * (O.Y * O.M) := le_mul_of_one_le_left hYM h2e
    nlinarith
  exact lema94 hC hC0 H HS hV (by positivity) hA2' hN2 hδ₁ hδ₂ hεb0 hNb0 hSb0 hHs0 hεb hNb
    hSb hHs

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.prop91_de_cor101_96
