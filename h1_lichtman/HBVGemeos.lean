/-
# A cadeia dos gêmeos só com a EH longa   (15/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 15/12/2026: "BVMoebius é teorema de Murty–Vatwani (Prop. 3), mas não está formalizado
  aqui. faça". Com `bvMoebius_provado` (HBVFinal), a hipótese BVMoebius sai das cadeias de
  HA1Final.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `gemeos_de_EH`      : se 0 < c < 1/6 e vale `EHLonga c`, então para todo M existe primo
                          p ≥ M com p + 2 primo.
  * `assintotica_de_EH` : sob as mesmas hipóteses, Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖·N + o(N).

HIPÓTESES (não provadas aqui)
  * `EHLonga c` (eh_longa), no enunciado dos dois teoremas.

DE ONDE VÊM AS HIPÓTESES
  * EH longa: conjectura (teorema dos mostradores sob a EH longa, eh_longa).
  * H1 (a estimativa bilinear de Lichtman no deslocamento 2) está provada em HA1Final
    (`bilinear_provado`); BV para μ com peso τ₄ está provado em HBVFinal (`bvMoebius_provado`),
    com Siegel–Walfisz para μ, o grande crivo, a identidade de Vaughan para μ, Pólya–Vinogradov e
    a cota de divisores da PaperLib (google-deepmind/formal-papers, commit 73c76b4).
-/
import HBVFinal
import HA1Final
import Mathlib.Tactic

namespace H1Lichtman

section CadeiaSemBV

open MostradoresEHLonga CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- **Gêmeos a partir só da EH longa** (0 < c < 1/6): BVMoebius e H1 estão provados. -/
theorem gemeos_de_EH {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  gemeos_de_EH_BV hc hc6 hEH BVMu.bvMoebius_provado

/-- **A assintótica de Hardy–Littlewood para Λ(n)Λ(n+2) a partir só da EH longa.** -/
theorem assintotica_de_EH {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (η' : ℝ) (hη' : 0 < η') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2) - SS * N| ≤ η' * N :=
  assintotica_de_EH_BV hc hc6 hEH BVMu.bvMoebius_provado η' hη'

end CadeiaSemBV

end H1Lichtman

#print axioms H1Lichtman.gemeos_de_EH
#print axioms H1Lichtman.assintotica_de_EH
