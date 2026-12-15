/-
# Lema A.1 de Lü–Wang–Wu provado: a cadeia sem ele   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "podemos tentar formalizar o lema A.1?" — "o Lema A.1 de Lü–Wang–Wu";
  "continue até terminar". Com `lemaA1_provado` (HA1Involucao), a hipótese `LemaA1` sai das
  cadeias de H13LemaA1, H13Menores e H2Final.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cor101_provado`       : `Cor101 Cfin (1/100)` (Corolário 10.1 de Lichtman, forma de H13Cor101).
  * `menores_provado`      : para 0 < α < β < 1/2, β < ζ e uma partição da unidade η,
                             `MenoresReduzida α β ζ η` (Proposição 9.1 de Lichtman, forma (9.4)).
  * `bilinear_provado`     : para 0 < α < β < 1/2, β < ζ < 1, 2/3 < ζ, `BilinearLichtman α β ζ`
                             (H1: a estimativa bilinear de Lichtman no deslocamento 2).
  * `gemeos_de_EH_BV`      : se 0 < c < 1/6, vale `EHLonga c` e vale `BVMoebius`, então para todo M
                             existe primo p ≥ M com p + 2 primo.
  * `assintotica_de_EH_BV` : sob as mesmas hipóteses, Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖·N + o(N).

HIPÓTESES (não provadas aqui)
  * `EHLonga c` (eh_longa) e `BVMoebius` (cota_vazamento), nos enunciados dos dois últimos
    teoremas.

DE ONDE VÊM AS HIPÓTESES
  * EH longa: conjectura (teorema dos mostradores sob a EH longa). BV para μ: Bombieri–Vinogradov
    para a função de Möbius com peso τ₄ (Lichtman, Lema 5.4, de Murty–Vatwani; prova não
    formalizada aqui).
  * O Lema A.1 de Lü–Wang–Wu está provado em HA1Hiperbole, HA1Mudanca, HA1Principal, HA1Caso1 e
    HA1Involucao, com a cota de Estermann para somas de Kloosterman e outros lemas da PaperLib
    (google-deepmind/formal-papers, commit 73c76b4), compilados aqui.
-/
import H2Final
import HA1Involucao
import Mathlib.Tactic

open Complex Filter Topology Metric
open scoped Real

namespace H1Lichtman

/-- A Corolário 10.1 de Lichtman, sem hipóteses. -/
theorem cor101_provado : Cor101 Cfin (1 / 100) := cor101_de_lemaA1 lemaA1_provado Cfin_pos.le

/-- A Proposição 9.1 reduzida (arcos menores, (9.4)) sem hipóteses. -/
theorem menores_provado {α β ζ : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1 / 2) (hζ : β < ζ)
    {η : ℝ → ℝ} (hη : CotaDoVazamento.ParticaoUnidade η) : MenoresReduzida α β ζ η :=
  menores_de_lemaA1 hα hαβ hβ hζ hη Cfin_pos.le lemaA1_provado

section CadeiaFinal

open MostradoresEHLonga CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- **H1: a estimativa bilinear de Lichtman no deslocamento 2, sem hipóteses**
(0 < α < β < 1/2, β < ζ < 1, 2/3 < ζ). -/
theorem bilinear_provado {α β ζ : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1 / 2)
    (hβζ : β < ζ) (hζ : 2 / 3 < ζ) (hζ1 : ζ < 1) : BilinearLichtman α β ζ :=
  bilinear_de_A1 hα hαβ hβ hβζ hζ hζ1 Cfin_pos.le lemaA1_provado

/-- **Gêmeos a partir da EH longa e de BV para μ** (0 < c < 1/6). -/
theorem gemeos_de_EH_BV {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hBV : BVMoebius) : ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  gemeos_de_A1 hc hc6 hEH Cfin_pos.le lemaA1_provado hBV

/-- **A assintótica de Hardy–Littlewood para Λ(n)Λ(n+2)** sob as mesmas hipóteses. -/
theorem assintotica_de_EH_BV {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hBV : BVMoebius) (η' : ℝ) (hη' : 0 < η') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2) - SS * N| ≤ η' * N :=
  assintotica_de_A1 hc hc6 hEH Cfin_pos.le lemaA1_provado hBV η' hη'

end CadeiaFinal

end H1Lichtman

#print axioms H1Lichtman.cor101_provado
#print axioms H1Lichtman.menores_provado
#print axioms H1Lichtman.bilinear_provado
#print axioms H1Lichtman.gemeos_de_EH_BV
#print axioms H1Lichtman.assintotica_de_EH_BV
