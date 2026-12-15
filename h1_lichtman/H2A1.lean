/-
# Etapa 2: H1 e os gêmeos a partir da entrada analítica e do Lema A.1 de Lü–Wang–Wu   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2". Repete os corolários de H1GRHA1 com a entrada analítica
  `EntradaZf` (H2Entrada) no lugar da GRH.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `bilinear_de_entrada_A1`   : se 0 < α < β < 1/2, β < ζ < 1, vale `EntradaZf ζ` e vale o Lema A.1
        de LWW com constante C₁ ≥ 0, então `BilinearLichtman α β ζ` (H1).
  * `gemeos_de_entrada_A1`     : se 0 < c < 1/6, vale a EH longa com expoente c (`EHLonga c`),
        `EntradaZf (3/4)`, o Lema A.1 de LWW e BV para μ (`BVMoebius`), então para todo M existe primo
        p ≥ M com p + 2 primo.
  * `assintotica_de_entrada_A1`: sob as mesmas hipóteses, Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖·N + o(N).

HIPÓTESES (não provadas aqui)
  * `EntradaZf ζ` (H2Entrada), `LemaA1 C₁` (H13LemaA1), `EHLonga c` (eh_longa),
    `BVMoebius` (cota_vazamento).

DE ONDE VÊM AS HIPÓTESES
  * `EntradaZf`: ver H2Entrada (região de Vinogradov–Korobov com a cota de 1/L para alturas
    grandes; região clássica com o teorema de Siegel para alturas pequenas).
    Lema A.1: Lü–Wang–Wu, Apêndice A; EH longa: teorema dos mostradores sob a EH longa;
    BV para μ: Bombieri–Vinogradov para a função de Möbius (cota do vazamento).
-/
import H1GRHA1
import H2Entrada
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open MostradoresEHLonga CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- **H1 a partir da entrada analítica e do Lema A.1 de Lü–Wang–Wu** (0 < α < β < 1/2, β < ζ < 1). -/
theorem bilinear_de_entrada_A1 {α β ζ : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1 / 2)
    (hβζ : β < ζ) (hζ1 : ζ < 1) (hE : EntradaZf ζ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) :
    BilinearLichtman α β ζ :=
  bilinear_de_entrada hα (by linarith) (by linarith) hζ1 hE
    (menores_de_lemaA1 hα hαβ hβ hβζ eta0_particao hC₁ hA1)

/-- **Gêmeos a partir da EH longa, da entrada analítica, do Lema A.1 de Lü–Wang–Wu e de BV
para μ.** -/
theorem gemeos_de_entrada_A1 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hE : EntradaZf (3 / 4)) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) (hBV : BVMoebius) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  gemeos_de_entrada hc hc6 hEH hE (menores_gemeos hc hc6 hC₁ hA1) hBV

/-- **A assintótica de Hardy–Littlewood para Λ(n)Λ(n+2)** sob as mesmas hipóteses. -/
theorem assintotica_de_entrada_A1 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hE : EntradaZf (3 / 4)) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) (hBV : BVMoebius)
    (η' : ℝ) (hη' : 0 < η') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2) - SS * N| ≤ η' * N :=
  assintotica_de_entrada hc hc6 hEH hE (menores_gemeos hc hc6 hC₁ hA1) hBV η' hη'

end H1Lichtman

#print axioms H1Lichtman.bilinear_de_entrada_A1
#print axioms H1Lichtman.gemeos_de_entrada_A1
#print axioms H1Lichtman.assintotica_de_entrada_A1
