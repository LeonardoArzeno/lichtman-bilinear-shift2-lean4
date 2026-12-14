/-
# H1 e os gêmeos sob GRH e o Lema A.1 de Lü–Wang–Wu   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Encadeia `menores_de_lemaA1` (H13Menores,
  fecho da sub-etapa 1.3) com os corolários de H1GRHProp81, que tinham `MenoresReduzida` como hipótese.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `bilinear_de_GRH_A1` : se 0 < α < β < 1/2, β < ζ < 1, vale GRH e vale o Lema A.1 de LWW com
        constante C₁ ≥ 0, então `BilinearLichtman α β ζ` (H1).
  * `menores_gemeos` : (0 < c < 1/6, Lema A.1) a `MenoresReduzida` usada no corolário dos gêmeos.
  * `gemeos_de_GRH_A1` : se 0 < c < 1/6, vale a EH longa com expoente c (`EHLonga c`), GRH, o Lema A.1
        de LWW e BV para μ (`BVMoebius`), então para todo M existe primo p ≥ M com p + 2 primo.
  * `assintotica_de_GRH_A1` : sob as mesmas hipóteses, Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖·N + o(N).

HIPÓTESES (não provadas aqui)
  * `GRH` (H1GRH*), `LemaA1 C₁` (H13LemaA1), `EHLonga c` (eh_longa), `BVMoebius` (cota_vazamento).

DE ONDE VÊM AS HIPÓTESES
  * GRH: hipótese de Riemann generalizada (Prop. 8.1 de Lichtman via `prop81_de_GRH`);
    Lema A.1: Lü–Wang–Wu, Apêndice A; EH longa: teorema dos mostradores sob a EH longa;
    BV para μ: Bombieri–Vinogradov para a função de Möbius (cota do vazamento).
-/
import H13Menores
import H1GRHProp81
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open MostradoresEHLonga CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- **H1 a partir de GRH e do Lema A.1 de Lü–Wang–Wu** (0 < α < β < 1/2, β < ζ < 1). -/
theorem bilinear_de_GRH_A1 {α β ζ : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1 / 2) (hβζ : β < ζ)
    (hζ1 : ζ < 1) (hG : GRH) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) : BilinearLichtman α β ζ :=
  bilinear_de_GRH hα (by linarith) (by linarith) hζ1 hG
    (menores_de_lemaA1 hα hαβ hβ hβζ eta0_particao hC₁ hA1)

theorem menores_gemeos {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) :
    MenoresReduzida (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4) eta0 :=
  menores_de_lemaA1 (by linarith) (by linarith) (by linarith) (by linarith) eta0_particao hC₁ hA1

/-- **Gêmeos a partir da EH longa, de GRH, do Lema A.1 de Lü–Wang–Wu e de BV para μ**. -/
theorem gemeos_de_GRH_A1 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c) (hG : GRH)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) (hBV : BVMoebius) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  gemeos_de_GRH hc hc6 hEH hG (menores_gemeos hc hc6 hC₁ hA1) hBV

/-- **A assintótica de Hardy–Littlewood para Λ(n)Λ(n+2)** sob as mesmas hipóteses. -/
theorem assintotica_de_GRH_A1 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c) (hG : GRH)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) (hBV : BVMoebius) (η' : ℝ) (hη' : 0 < η') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2) - SS * N| ≤ η' * N :=
  assintotica_de_GRH hc hc6 hEH hG (menores_gemeos hc hc6 hC₁ hA1) hBV η' hη'

end H1Lichtman

#print axioms H1Lichtman.bilinear_de_GRH_A1
#print axioms H1Lichtman.gemeos_de_GRH_A1
#print axioms H1Lichtman.assintotica_de_GRH_A1
