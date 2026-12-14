/-
# A assintótica dos gêmeos como declaração própria   (13/12/2026)

PEDIDO A QUE RESPONDE
  Revisão do preprint 10.5281/zenodo.25138967 colada por Leo em 13/12/2026, ponto 3: a Observação
  1.4(a) do artigo diz que a assintótica sai de `gemeos_suave_sse` com `cota_do_vazamento`, mas essa
  combinação não era uma declaração nos arquivos. Aqui ela é.

DEFINIÇÕES
  GemeosHL (eh_longa/GemeosDaEHLonga.lean): para todo η > 0 existe N₀ tal que, para N ≥ N₀,
        |Σ_{1 ≤ n ≤ N} Λ(n)Λ(n+2) − 𝔖·N| ≤ η·N.

O QUE ESTÁ PROVADO COM AS HIPÓTESES `EHLonga c`, `BilinearLichtman`, `BVMoebius` (0 < c < 1/6)
  * `assintotica_da_cota`   : GemeosHL, para todo perfil χ com as hipóteses de `gemeos_da_cota`.
  * `assintotica_EHL_H1_H2` : para todo η > 0 e N grande, |Σ_{1 ≤ n ≤ N} Λ(n)Λ(n+2) − 𝔖·N| ≤ η·N.
        É `assintotica_da_cota` com χ = chiCorte: o enunciado não tem parâmetro χ.

HIPÓTESES (não provadas aqui)
  * `EHLonga c` (eh_longa/GemeosDaEHLonga.lean), `BilinearLichtman` (VazamentoBilinear.lean),
    `BVMoebius` (VazamentoTipoIBase.lean), com os parâmetros de `cota_do_vazamento`.

DE ONDE VÊM AS HIPÓTESES
  * EHLonga c: conjectura; nível da Conjectura 1 de Preobrazhenskii–Preobrazhenskaya (arXiv 1405.0682).
  * BilinearLichtman: Lichtman (arXiv 2611.28392), Lema 6.2 + Proposições 8.2 e 9.1, com o
    deslocamento 2 (transferência no Paper 11 de Leo, Zenodo 10.5281/zenodo.24781316, seção 3).
    2611.28392 é preprint sem revisão.
  * BVMoebius: Lichtman, Lema 5.4, de Murty–Vatwani, J. Ramanujan Math. Soc. 33 (2018), Prop. 3.
-/
import VazamentoChi
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- **Assintótica de Hardy–Littlewood para os gêmeos**, para todo perfil χ admissível. -/
theorem assintotica_da_cota {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hbilL : BilinearLichtman (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4))
    (hBV : BVMoebius)
    {χ χ' χ'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hcont : Continuous χ'') (hesq : ∀ s, s ≤ 1 / 2 → χ s = 1) (hdir : ∀ s, 1 ≤ s → χ s = 0)
    (hd12 : χ' (1 / 2) = 0) (hd1 : χ' 1 = 0) :
    GemeosHL := by
  obtain ⟨Mχ, hχ⟩ := chi_limitada h1 hesq hdir
  exact (gemeos_suave_sse hc (by linarith) hEH h1 h2 hcont hesq hdir hd12 hd1).mp
    (cota_do_vazamento hc hc6 hbilL hBV hχ hdir)

/-- **Assintótica de Hardy–Littlewood para os gêmeos**, sem parâmetro χ (χ = chiCorte). -/
theorem assintotica_EHL_H1_H2 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hbilL : BilinearLichtman (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4))
    (hBV : BVMoebius) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2) - SS * N| ≤ η * N := by
  have h := assintotica_da_cota hc hc6 hEH hbilL hBV chiCorte_deriv1 chiCorte_deriv2
    chiCorte_cont2 (fun _ hs => chiCorte_um hs) (fun _ hs => chiCorte_zero hs) chiCorte_d12
    chiCorte_d1
  exact h η hη

end CotaDoVazamento

#print axioms CotaDoVazamento.assintotica_da_cota
#print axioms CotaDoVazamento.assintotica_EHL_H1_H2
