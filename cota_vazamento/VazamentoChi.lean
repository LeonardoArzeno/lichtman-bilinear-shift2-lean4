/-
# O perfil χ do corte suave, construído   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "construa o χ em lean e atualize o artigo".

DEFINIÇÕES
  chiCorte s = 1 − S(4s − 5/2), com S = `Real.smoothTransition` do Mathlib (C^∞, S = 0 em
  (−∞, 0], S = 1 em [1, ∞)). A transição de chiCorte fica em [5/8, 7/8].
  χ' = deriv chiCorte,  χ'' = deriv (deriv chiCorte).

O QUE ESTÁ PROVADO (sem hipótese)
  * `chiCorte_um`       : s ≤ 1/2 ⟹ chiCorte s = 1.
  * `chiCorte_zero`     : 1 ≤ s ⟹ chiCorte s = 0.
  * `chiCorte_contDiff` : chiCorte é C^∞.
  * `chiCorte_deriv1`   : HasDerivAt chiCorte (χ' s) s, para todo s.
  * `chiCorte_deriv2`   : HasDerivAt χ' (χ'' s) s, para todo s.
  * `chiCorte_cont2`    : χ'' é contínua.
  * `chiCorte_d12`, `chiCorte_d1` : χ'(1/2) = 0 e χ'(1) = 0.
  Com isso chiCorte cumpre as hipóteses sobre χ de `gemeos_da_cota` e `contagem_da_cota`.

O QUE ESTÁ PROVADO COM AS HIPÓTESES `EHLonga c`, `BilinearLichtman`, `BVMoebius` (0 < c < 1/6)
  * `gemeos_EHL_H1_H2`   : para todo M existe p ≥ M com p e p + 2 primos.
  * `contagem_EHL_H1_H2` : para todo η > 0 e N grande, #{n ≤ N : n, n + 2 primos}·ln²(N+2) ≥ (𝔖 − η)·N.
  São `gemeos_da_cota` e `contagem_da_cota` com χ = chiCorte: o enunciado não tem parâmetro χ.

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
import VazamentoFinal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

open Filter Topology MostradoresEHLonga
open scoped ContDiff

namespace CotaDoVazamento

/-- O perfil do corte: `χ₀(s) = 1 − S(4s − 5/2)`, `S = Real.smoothTransition`. -/
noncomputable def chiCorte (s : ℝ) : ℝ := 1 - Real.smoothTransition (4 * s - 5 / 2)

theorem chiCorte_um {s : ℝ} (hs : s ≤ 1 / 2) : chiCorte s = 1 := by
  unfold chiCorte
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem chiCorte_zero {s : ℝ} (hs : 1 ≤ s) : chiCorte s = 0 := by
  unfold chiCorte
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem chiCorte_contDiff : ContDiff ℝ ∞ chiCorte := by
  have hlin : ContDiff ℝ ∞ (fun s : ℝ => 4 * s - 5 / 2) := by fun_prop
  have hst : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (4 * s - 5 / 2)) :=
    Real.smoothTransition.contDiff.comp hlin
  exact contDiff_const.sub hst

theorem chiCorte_contDiff1 : ContDiff ℝ ∞ (deriv chiCorte) :=
  (contDiff_infty_iff_deriv.mp chiCorte_contDiff).2

theorem chiCorte_contDiff2 : ContDiff ℝ ∞ (deriv (deriv chiCorte)) :=
  (contDiff_infty_iff_deriv.mp chiCorte_contDiff1).2

theorem chiCorte_deriv1 (s : ℝ) : HasDerivAt chiCorte (deriv chiCorte s) s :=
  ((contDiff_infty_iff_deriv.mp chiCorte_contDiff).1 s).hasDerivAt

theorem chiCorte_deriv2 (s : ℝ) : HasDerivAt (deriv chiCorte) (deriv (deriv chiCorte) s) s :=
  ((contDiff_infty_iff_deriv.mp chiCorte_contDiff1).1 s).hasDerivAt

theorem chiCorte_cont2 : Continuous (deriv (deriv chiCorte)) :=
  chiCorte_contDiff2.continuous

theorem chiCorte_d12 : deriv chiCorte (1 / 2) = 0 := by
  have h : chiCorte =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds (show (1 / 2 : ℝ) < 5 / 8 by norm_num)] with s hs
    have hs' : s < 5 / 8 := hs
    unfold chiCorte
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  rw [h.deriv_eq]
  simp

theorem chiCorte_d1 : deriv chiCorte 1 = 0 := by
  have h : chiCorte =ᶠ[𝓝 (1 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (show (7 / 8 : ℝ) < 1 by norm_num)] with s hs
    have hs' : 7 / 8 < s := hs
    unfold chiCorte
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  rw [h.deriv_eq]
  simp

/-- **EH longa + núcleo bilinear de Lichtman (deslocamento 2) + BV para μ ⟹ infinitos primos
gêmeos**, sem parâmetro χ. -/
theorem gemeos_EHL_H1_H2 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hbilL : BilinearLichtman (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4))
    (hBV : BVMoebius) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  gemeos_da_cota hc hc6 hEH hbilL hBV chiCorte_deriv1 chiCorte_deriv2 chiCorte_cont2
    (fun _ hs => chiCorte_um hs) (fun _ hs => chiCorte_zero hs) chiCorte_d12 chiCorte_d1

/-- **A mesma cadeia dá a contagem com a constante de Hardy–Littlewood**, sem parâmetro χ. -/
theorem contagem_EHL_H1_H2 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hbilL : BilinearLichtman (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4))
    (hBV : BVMoebius) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (SS - η) * N ≤ (contaGemeos N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 :=
  contagem_da_cota hc hc6 hEH hbilL hBV chiCorte_deriv1 chiCorte_deriv2 chiCorte_cont2
    (fun _ hs => chiCorte_um hs) (fun _ hs => chiCorte_zero hs) chiCorte_d12 chiCorte_d1 η hη

end CotaDoVazamento

#print axioms CotaDoVazamento.chiCorte_um
#print axioms CotaDoVazamento.chiCorte_zero
#print axioms CotaDoVazamento.chiCorte_contDiff
#print axioms CotaDoVazamento.chiCorte_deriv1
#print axioms CotaDoVazamento.chiCorte_deriv2
#print axioms CotaDoVazamento.chiCorte_cont2
#print axioms CotaDoVazamento.chiCorte_d12
#print axioms CotaDoVazamento.chiCorte_d1
#print axioms CotaDoVazamento.gemeos_EHL_H1_H2
#print axioms CotaDoVazamento.contagem_EHL_H1_H2
