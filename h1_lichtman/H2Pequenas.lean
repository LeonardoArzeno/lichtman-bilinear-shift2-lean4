/-
# Etapa 2: 1/L(s, ψ) na região clássica com Siegel (alturas pequenas)   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). Para a entrada analítica
  `EntradaZf` (H2Entrada), as alturas pequenas do retângulo do contorno saem da região livre de zeros
  clássica com o teorema de Siegel, provados na PaperLib; este arquivo os escreve com `Zf`.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `differentiableOn_Zf_de` : χ primitivo, U ⊆ {Re s > 0} e L(s, χ) ≠ 0 em U (fora de s = 1 quando
                               q = 1) ⟹ Zf χ holomorfa em U.
  * `Zf_um_um`               : Zf do caráter mod 1 vale 0 em s = 1.
  * `zeta_regiao`            : há cz ∈ (0, 1/4] e Cz > 0 tais que, para 1 − cz/(log(|Im s| + 3) + 2)
                               ≤ Re s ≤ 2: ζ(s) ≠ 0 (s ≠ 1) e |Zf(s)| ≤ Cz·(log(|Im s| + 3) + 2),
                               para o caráter mod 1.
  * `siegel_regiao`          : para cada ε > 0 há c₀, C₀ > 0 tais que, para ψ primitivo mod q ≠ 1 e
                               1 − min(c₀/(log(q(|Im s| + 4)) + 2), c₀ q^{−ε}) ≤ Re s ≤ 2:
                               L(s, ψ) ≠ 0 e |Zf ψ(s)| ≤ C₀·max(log(q(|Im s| + 4)) + 2, q^ε).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas. As regiões vêm de teoremas da PaperLib (google-deepmind/formal-papers),
    compilados aqui: `RiemannZeta.exists_riemannZeta₁_zeroFree_inv_norm_le` (região clássica de ζ,
    com a regularização em s = 1) e `ArithmeticFunction.exists_norm_inv_LFunction_zeroFree_siegel`
    (região clássica com o teorema de Siegel, módulo geral).
-/
import H2Entrada
import PaperLib.NumberTheory.MoebiusAsymptotics.SiegelWalfisz
import PaperLib.NumberTheory.LSeries.ZetaReciprocalBound
import Mathlib.Tactic

open Complex Filter
open scoped Real

namespace H1Lichtman

/-- `Zf χ` é holomorfa em todo `U ⊆ {Re s > 0}` onde `L(·, χ)` não se anula (fora de `s = 1`
quando `q = 1`). -/
theorem differentiableOn_Zf_de {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {U : Set ℂ} (hU : ∀ s ∈ U, 0 < s.re)
    (hne : ∀ s ∈ U, (q ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0) :
    DifferentiableOn ℂ (Zf χ) U := by
  by_cases hq : q = 1
  · subst hq
    have hG1 : ∀ s ∈ U, G1 s ≠ 0 := by
      intro s hs
      by_cases hs1 : s = 1
      · rw [hs1, G1_one]; exact one_ne_zero
      · rw [G1_eq (hU s hs) hs1]
        refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
        have := hne s hs (Or.inr hs1)
        rwa [DirichletCharacter.LFunction_modOne_eq] at this
    have hG1d : DifferentiableOn ℂ G1 U :=
      differentiableOn_G1.mono fun s hs => show 0 < s.re from hU s hs
    have hnum : DifferentiableOn ℂ (fun s : ℂ => s - 1) U := by fun_prop
    have hd : DifferentiableOn ℂ (fun s => (s - 1) / G1 s) U :=
      fun s hs => (hnum s hs).div (hG1d s hs) (hG1 s hs)
    refine hd.congr fun s _ => ?_
    unfold Zf
    exact if_pos rfl
  · have h1 := ne_one_de_primitivo hχ hq
    have hd : DifferentiableOn ℂ (fun s => (χ.LFunction s)⁻¹) U :=
      (DirichletCharacter.differentiable_LFunction h1).differentiableOn.inv
        fun s hs => hne s hs (Or.inl hq)
    refine hd.congr fun s _ => ?_
    unfold Zf
    exact if_neg hq

theorem Zf_um_um : Zf (1 : DirichletCharacter ℂ 1) 1 = 0 := by
  unfold Zf
  rw [if_pos rfl, sub_self, zero_div]

/-- **Caso q = 1 na região clássica** (PaperLib, `exists_riemannZeta₁_zeroFree_inv_norm_le`). -/
theorem zeta_regiao :
    ∃ cz Cz : ℝ, 0 < cz ∧ cz ≤ 1 / 4 ∧ 0 < Cz ∧ ∀ s : ℂ,
      1 - cz / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 →
        (s ≠ 1 → (1 : DirichletCharacter ℂ 1).LFunction s ≠ 0) ∧
        ‖Zf (1 : DirichletCharacter ℂ 1) s‖ ≤ Cz * (Real.log (|s.im| + 3) + 2) := by
  obtain ⟨c, C, hc, hc4, hC, hb⟩ := RiemannZeta.exists_riemannZeta₁_zeroFree_inv_norm_le
  refine ⟨c, C, hc, hc4, hC, fun s hs1 hs2 => ?_⟩
  obtain ⟨hz1, hbd, heq⟩ := hb s hs1 hs2
  have hL0 : 0 ≤ Real.log (|s.im| + 3) + 2 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |s.im| + 3 by linarith [abs_nonneg s.im])
    linarith
  have hre : 0 < s.re := by
    have hq : c / (Real.log (|s.im| + 3) + 2) ≤ 1 / 8 := by
      have h2 : 2 ≤ Real.log (|s.im| + 3) + 2 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ |s.im| + 3 by linarith [abs_nonneg s.im])
        linarith
      calc c / (Real.log (|s.im| + 3) + 2) ≤ c / 2 := div_le_div_of_nonneg_left hc.le two_pos h2
        _ ≤ 1 / 8 := by linarith
    linarith
  by_cases hs : s = 1
  · subst hs
    refine ⟨fun h => absurd rfl h, ?_⟩
    rw [Zf_um_um, norm_zero]
    exact mul_nonneg hC.le hL0
  · have hinv := heq hs
    have hne0 := div_ne_zero (sub_ne_zero.mpr hs) hz1
    have hζ : riemannZeta s ≠ 0 := by
      intro h0
      rw [h0, inv_zero] at hinv
      exact hne0 hinv
    refine ⟨fun _ => by rw [DirichletCharacter.LFunction_modOne_eq]; exact hζ, ?_⟩
    rw [Zf_eq_inv _ (Or.inr ⟨hs, hre⟩), DirichletCharacter.LFunction_modOne_eq, ← hinv]
    exact hbd

/-- **Caso q ≥ 2 na região clássica com Siegel** (PaperLib,
`exists_norm_inv_LFunction_zeroFree_siegel`), escrito com `Zf`. -/
theorem siegel_regiao {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
      ψ.IsPrimitive → q ≠ 1 → ∀ s : ℂ,
        1 - min (c₀ / (Real.log ((q : ℝ) * (|s.im| + 4)) + 2)) (c₀ * (q : ℝ) ^ (-ε)) ≤ s.re →
        s.re ≤ 2 →
          ψ.LFunction s ≠ 0 ∧
          ‖Zf ψ s‖ ≤ C₀ * max (Real.log ((q : ℝ) * (|s.im| + 4)) + 2) ((q : ℝ) ^ ε) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hb⟩ := ArithmeticFunction.exists_norm_inv_LFunction_zeroFree_siegel hε
  refine ⟨c₀, C₀, hc₀, hC₀, fun q _ ψ hψ hq s hs1 hs2 => ?_⟩
  obtain ⟨hne, hbd⟩ := hb q ψ (ne_one_de_primitivo hψ hq) s hs1 hs2
  refine ⟨hne, ?_⟩
  rw [Zf_eq_inv ψ (Or.inl hq)]
  exact hbd

end H1Lichtman

#print axioms H1Lichtman.differentiableOn_Zf_de
#print axioms H1Lichtman.zeta_regiao
#print axioms H1Lichtman.siegel_regiao
