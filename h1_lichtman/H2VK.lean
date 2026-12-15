/-
# Etapa 2: a cadeia dos gêmeos com a região de Vinogradov–Korobov no lugar da GRH   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). Junta as alturas pequenas
  (H2PequenasL, região clássica com Siegel, provada na PaperLib) e as alturas grandes (H2Grandes,
  `RegiaoVKAlta`) para obter a entrada analítica `EntradaZf ζ` (H2Entrada), e encadeia com H2A1.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `altura_retangulo`     : x ≥ 1, |t| ≤ x^C, |y − t| ≤ x³ ⟹ |y| ≤ 2x^{max(C, 3)}.
  * `entrada_de_VK`        : 2/3 < ζ < 1 e `RegiaoVKAlta` ⟹ `EntradaZf ζ`.
  * `bilinear_de_VK_A1`    : se 0 < α < β < 1/2, β < ζ < 1, 2/3 < ζ, vale `RegiaoVKAlta` e vale o
        Lema A.1 de LWW com constante C₁ ≥ 0, então `BilinearLichtman α β ζ` (H1).
  * `gemeos_de_VK_A1`      : se 0 < c < 1/6, vale a EH longa com expoente c (`EHLonga c`),
        `RegiaoVKAlta`, o Lema A.1 de LWW e BV para μ (`BVMoebius`), então para todo M existe primo
        p ≥ M com p + 2 primo.
  * `assintotica_de_VK_A1` : sob as mesmas hipóteses, Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖·N + o(N).

HIPÓTESES (não provadas aqui)
  * `RegiaoVKAlta` (H2Grandes), `LemaA1 C₁` (H13LemaA1), `EHLonga c` (eh_longa),
    `BVMoebius` (cota_vazamento).

DE ONDE VÊM AS HIPÓTESES
  * `RegiaoVKAlta`: região livre de zeros de Vinogradov–Korobov para L(s, χ), com a cota de 1/L,
    em alturas grandes e módulo pequeno (ver H2Grandes); sub-etapa 2.3.
    Lema A.1: Lü–Wang–Wu, Apêndice A; EH longa: teorema dos mostradores sob a EH longa;
    BV para μ: Bombieri–Vinogradov para a função de Möbius (cota do vazamento).
-/
import H2Grandes
import H2A1
import Mathlib.Tactic

open Complex Filter
open scoped Real

namespace H1Lichtman

open MostradoresEHLonga CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- A altura de um ponto do retângulo: `|Im s| ≤ 2 x^{max C 3}`. -/
theorem altura_retangulo {x C t y : ℝ} (hx : 1 ≤ x) (ht : |t| ≤ x ^ C) (hy : |y - t| ≤ x ^ 3) :
    |y| ≤ 2 * x ^ (max C 3) := by
  have h1 : x ^ C ≤ x ^ (max C 3) := Real.rpow_le_rpow_of_exponent_le hx (le_max_left C 3)
  have h2 : x ^ 3 ≤ x ^ (max C 3) := by
    have h := Real.rpow_le_rpow_of_exponent_le hx (le_max_right C 3)
    have e : x ^ (3 : ℝ) = x ^ 3 := by exact_mod_cast Real.rpow_natCast x 3
    rw [e] at h
    exact h
  have h3 : |y| ≤ |t| + |y - t| := by
    have := abs_add_le t (y - t)
    rwa [show t + (y - t) = y by ring] at this
  linarith

/-- **A entrada analítica a partir da região de Vinogradov–Korobov** (2/3 < ζ < 1): as alturas
pequenas vêm da região clássica com Siegel (PaperLib), as grandes de `RegiaoVKAlta`. -/
theorem entrada_de_VK {ζ : ℝ} (hζ : 2 / 3 < ζ) (hζ1 : ζ < 1) (hV : RegiaoVKAlta) :
    EntradaZf ζ := by
  intro B C hB hC
  have hζ0 : 0 < ζ := by linarith
  obtain ⟨c₁, C₁, hc₁, hC₁, hpeq⟩ := pequenas hB hζ0 hζ1
  have hC3 : (0 : ℝ) ≤ max C 3 := le_trans (by norm_num) (le_max_right C 3)
  obtain ⟨A', hA', hgr⟩ := alturas_grandes hB hC3 hζ hζ1 hc₁ hV
  have e1 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  have e2 : ∀ᶠ x : ℝ in atTop, max C₁ 2 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (hpeq.and (hgr.and (e1.and e2)))
  refine ⟨A' + 2, x₀, by linarith, fun x hx q _ ψ hψ hqB t ht => ?_⟩
  obtain ⟨hP, hG, hx1, hLb⟩ := hx₀ x hx
  have hL2 : 2 ≤ Real.log x := le_trans (le_max_right _ _) hLb
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hC₁L : C₁ ≤ Real.log x := le_trans (le_max_left _ _) hLb
  -- as cotas de potências de log x
  have hpow1 : C₁ * Real.log x ≤ (Real.log x) ^ (A' + 2) := by
    have h1 : C₁ * Real.log x ≤ Real.log x * Real.log x :=
      mul_le_mul_of_nonneg_right hC₁L hL0.le
    have h2 : Real.log x * Real.log x = (Real.log x) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; ring
    have h3 : (Real.log x) ^ (2 : ℝ) ≤ (Real.log x) ^ (A' + 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc C₁ * Real.log x ≤ Real.log x * Real.log x := h1
      _ = (Real.log x) ^ (2 : ℝ) := h2
      _ ≤ (Real.log x) ^ (A' + 2) := h3
  have hpow2 : (Real.log x) ^ A' ≤ (Real.log x) ^ (A' + 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  -- a afirmação ponto a ponto
  have hpt : ∀ s : ℂ, 1 - (Real.log x) ^ (-ζ) ≤ s.re → s.re ≤ 2 → |s.im - t| ≤ x ^ 3 →
      ((q ≠ 1 ∨ s ≠ 1) → ψ.LFunction s ≠ 0) ∧ ‖Zf ψ s‖ ≤ (Real.log x) ^ (A' + 2) := by
    intro s hs1 hs2 hst
    have him := altura_retangulo hx1 ht hst
    by_cases hlow : |s.im| ≤ Real.exp (c₁ * (Real.log x) ^ ζ)
    · obtain ⟨hne, hbd⟩ := hP q ψ hψ hqB s hs1 hs2 hlow
      exact ⟨hne, hbd.trans hpow1⟩
    · push Not at hlow
      obtain ⟨hne, hbd⟩ := hG q ψ hψ hqB s hs1 hs2 hlow.le him
      exact ⟨fun _ => hne, hbd.trans hpow2⟩
  have ha2 : 1 - (Real.log x) ^ (-ζ) ≤ 2 := by
    have := Real.rpow_nonneg hL0.le (-ζ)
    linarith
  have hre_pos : 0 < 1 - (Real.log x) ^ (-ζ) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (show 1 < Real.log x by linarith) (by linarith : -ζ < 0)
    linarith
  have hmem : ∀ s ∈ Set.uIcc (1 - (Real.log x) ^ (-ζ)) 2 ×ℂ Set.uIcc (t - x ^ 3) (t + x ^ 3),
      1 - (Real.log x) ^ (-ζ) ≤ s.re ∧ s.re ≤ 2 ∧ |s.im - t| ≤ x ^ 3 := by
    intro s hs
    rw [Complex.mem_reProdIm, Set.uIcc_of_le ha2] at hs
    have hx3 : 0 ≤ x ^ 3 := by positivity
    rw [Set.uIcc_of_le (by linarith : t - x ^ 3 ≤ t + x ^ 3)] at hs
    refine ⟨hs.1.1, hs.1.2, abs_sub_le_iff.mpr ⟨by linarith [hs.2.2], by linarith [hs.2.1]⟩⟩
  refine ⟨?_, fun s hs1 hs2 hst => (hpt s hs1 hs2 hst).2⟩
  refine differentiableOn_Zf_de hψ (fun s hs => ?_) (fun s hs h => ?_)
  · obtain ⟨h1, _, _⟩ := hmem s hs
    linarith
  · obtain ⟨h1, h2, h3⟩ := hmem s hs
    exact (hpt s h1 h2 h3).1 h

/-! ## A cadeia com a região de Vinogradov–Korobov no lugar da GRH -/

/-- **H1 a partir da região de Vinogradov–Korobov e do Lema A.1 de Lü–Wang–Wu**
(0 < α < β < 1/2, β < ζ < 1, 2/3 < ζ). -/
theorem bilinear_de_VK_A1 {α β ζ : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1 / 2)
    (hβζ : β < ζ) (hζ : 2 / 3 < ζ) (hζ1 : ζ < 1) (hV : RegiaoVKAlta) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hA1 : LemaA1 C₁) : BilinearLichtman α β ζ :=
  bilinear_de_entrada_A1 hα hαβ hβ hβζ hζ1 (entrada_de_VK hζ hζ1 hV) hC₁ hA1

/-- **Gêmeos a partir da EH longa, da região de Vinogradov–Korobov, do Lema A.1 de Lü–Wang–Wu e
de BV para μ.** -/
theorem gemeos_de_VK_A1 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hV : RegiaoVKAlta) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) (hBV : BVMoebius) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  gemeos_de_entrada_A1 hc hc6 hEH (entrada_de_VK (by norm_num) (by norm_num) hV) hC₁ hA1 hBV

/-- **A assintótica de Hardy–Littlewood para Λ(n)Λ(n+2)** sob as mesmas hipóteses. -/
theorem assintotica_de_VK_A1 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hV : RegiaoVKAlta) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) (hBV : BVMoebius)
    (η' : ℝ) (hη' : 0 < η') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2) - SS * N| ≤ η' * N :=
  assintotica_de_entrada_A1 hc hc6 hEH (entrada_de_VK (by norm_num) (by norm_num) hV) hC₁ hA1
    hBV η' hη'

end H1Lichtman

#print axioms H1Lichtman.entrada_de_VK
#print axioms H1Lichtman.bilinear_de_VK_A1
#print axioms H1Lichtman.gemeos_de_VK_A1
#print axioms H1Lichtman.assintotica_de_VK_A1
