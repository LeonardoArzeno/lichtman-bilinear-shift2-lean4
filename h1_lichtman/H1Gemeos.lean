/-
# Gêmeos com H1 trocada pelas Proposições 8.2 e 9.1 de Lichtman   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean". Este arquivo liga a sub-etapa 1.1 (H1Final) à cadeia
  publicada (cota_vazamento, v1.1.0): a hipótese `BilinearLichtman` sai de `MaioresArcos` e
  `MenoresReduzida`.

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO COM AS HIPÓTESES `EHLonga c`, `BVMoebius` E (para algum η partição diádica da
unidade) `MaioresArcos α β (3/4) η` e `MenoresReduzida α β (3/4) η`, com α = c + δ, β = 1/2 − δ,
δ = (1/6 − c)/2, 0 < c < 1/6:
  * `gemeos_de_arcos`      : para todo M existe p ≥ M com p e p + 2 primos.
  * `assintotica_de_arcos` : para todo η' > 0 e N grande, |Σ_{1≤n≤N} Λ(n)Λ(n+2) − 𝔖N| ≤ η'N.

HIPÓTESES (não provadas aqui)
  * `EHLonga c` (eh_longa), `BVMoebius` (cota_vazamento), `MaioresArcos`, `MenoresReduzida` (H1Reducao).

DE ONDE VÊM AS HIPÓTESES
  * `EHLonga c`: conjectura (nível da Conjectura 1 de Preobrazhenskii–Preobrazhenskaya).
  * `BVMoebius`: Lichtman Lema 5.4, de Murty–Vatwani (J. Ramanujan Math. Soc. 33 (2018), Prop. 3).
  * `MaioresArcos`, `MenoresReduzida`: Proposições 8.2 e 9.1 de Lichtman (arXiv 2611.28392), no
    deslocamento 2 (ver H1Reducao.lean).
-/
import H1Final
import VazamentoAssintotica
import Mathlib.Tactic

open MostradoresEHLonga CotaDoVazamento

namespace H1Lichtman

local notation "Λ" => ArithmeticFunction.vonMangoldt

theorem gemeos_de_arcos {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (harcos : ∃ η : ℝ → ℝ, ParticaoUnidade η ∧
      MaioresArcos (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4) η ∧
      MenoresReduzida (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4) η)
    (hBV : BVMoebius) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime := by
  obtain ⟨η, hη, hM, hm⟩ := harcos
  have hα : 0 < c + (1 / 6 - c) / 2 := by linarith
  have hβ : 1 / 2 - (1 / 6 - c) / 2 < 1 := by linarith
  exact gemeos_EHL_H1_H2 hc hc6 hEH (bilinear_de_arcos hα hβ hη hM hm) hBV

theorem assintotica_de_arcos {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (harcos : ∃ η : ℝ → ℝ, ParticaoUnidade η ∧
      MaioresArcos (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4) η ∧
      MenoresReduzida (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4) η)
    (hBV : BVMoebius) (η' : ℝ) (hη' : 0 < η') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2) - SS * N| ≤ η' * N := by
  obtain ⟨η, hη, hM, hm⟩ := harcos
  have hα : 0 < c + (1 / 6 - c) / 2 := by linarith
  have hβ : 1 / 2 - (1 / 6 - c) / 2 < 1 := by linarith
  exact assintotica_EHL_H1_H2 hc hc6 hEH (bilinear_de_arcos hα hβ hη hM hm) hBV η' hη'

end H1Lichtman

#print axioms H1Lichtman.gemeos_de_arcos
#print axioms H1Lichtman.assintotica_de_arcos
