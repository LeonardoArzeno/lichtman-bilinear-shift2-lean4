/-
# Prop. 9.1 de Lichtman (forma explícita) a partir do Lema A.1 de Lü–Wang–Wu e da Prop. 9.6
#   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3". Junta `prop91_de_cor101_96` (H13Prop91) com
  `cor101_de_lemaA1` (H13LemaA1): a hipótese própria `Cor101` sai, e entra o Lema A.1 de Lü–Wang–Wu
  com o enunciado do artigo deles.

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas no enunciado)
  * `prop91_de_lemaA1_96` : o enunciado de `prop91_de_cor101_96` com θ = 1/100, sob `LemaA1 C`
    (C ≥ 0) no lugar de `Cor101 C θ`.

HIPÓTESES (não provadas aqui)
  * `LemaA1 C` : o Lema A.1 de Lü–Wang–Wu (H13LemaA1).
  * h96 : para cada e < E, κ·T_R(2^e) ≤ δ(e) com A = G·T·G, G = indicador de `bomL`
          (forma explícita da Prop. 9.6 de Lichtman, §11; hipótese própria).
  * as condições de tamanho do `lema93` e do `lema94`, e as cotas uniformes εb, Nb, Sb, Hs.

DE ONDE VÊM AS HIPÓTESES
  * `LemaA1`: Lü–Wang–Wu, arXiv 2610.20242, Apêndice A (somas de Kloosterman).
  * h96: Lichtman §11 (vidas dos primos, arestas sujas, posto de colisão).
  * Hs: `soma_Hmin_le` dá Hs = 1 + (2⌈9Y⌉+1)·16L^{3A₀}/Y; εb: `cota_917`.
-/
import H13Prop91
import H13LemaA1
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-- **Prop. 9.1 de Lichtman** (forma explícita) a partir do Lema A.1 de Lü–Wang–Wu e da forma
explícita da Prop. 9.6 (hipótese própria `h96`). -/
theorem prop91_de_lemaA1_96 {Bb : ℝ} {K Pp : ℕ} (H : O.toDados.Hip Bb K Pp) (HC : O.HipCaixa)
    (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.wP i p ≤ m) {Ω : ℝ} (hΩ0 : 0 ≤ Ω)
    (hΩ : ∀ f ∈ Afam O.α O.x O.J, ∀ g ∈ Afam O.α O.x O.J, ∀ P ∈ O.caixa, ∀ P' ∈ O.caixa,
      ((aProd f * aProd g * P.2 * P'.2).primeFactors.card : ℝ) ≤ Ω)
    {E : ℕ} (hE : ∀ dt ∈ O.Tup O.nA, prodTup dt < 2 ^ E) (Q₀ : ℕ) (hQ₀ : K ^ 3 ≤ Q₀ ^ 4)
    {C : ℝ} (hA1 : LemaA1 C) (hC0 : 0 ≤ C)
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
                (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ))) * Nb *
              ((O.V ^ (O.nA + 1))⁻¹ * (O.Tup (O.nA + 1)).card *
                ((Afam O.α O.x O.J).card / O.V))))
          + (16 * Bb ^ 2 * ((2 : ℝ) ^ e * O.Y * O.M) * (O.N + 1)) ^ (1 - 1 / (2 * (R : ℝ))) *
          (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
            δ e) ^ (1 / (2 * (R : ℝ)))) :=
  prop91_de_cor101_96 H HC HS hV hm0 hm hΩ0 hΩ hE Q₀ hQ₀ (cor101_de_lemaA1 hA1 hC0) hC0 hA2 hN2
    hδ₁ hδ₂ hεb0 hNb0 hSb0 hHs0 hεb hNb hSb hHs hR δ h96

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.prop91_de_lemaA1_96
