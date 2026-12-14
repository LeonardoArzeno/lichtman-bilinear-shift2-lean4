/-
# ε e Γ: as normas de aresta a partir de cotas em L   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Montagem assintótica: as hipóteses
  ρ2 ≤ ε e ρc2 ≤ Γ de `cotaMomT_L` (H13MomL) a partir de cotas das três peças.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `Cbloco_div_le'` : com 1 + ln N ≤ ℓ, Y^{−1/5} ≤ yb, N/Y ≤ ν e 1/(Q+1) ≤ q,
        Cbloco(c,Y,Q,N,Ξ)/Y ≤ Ĉ((7(6c+1) + 8cℓ)·yb + 2(72c²+12c)·q + 2νℓ) + (48c²+14c+1)Cψ(2/Ξ).
  * `rho2T_le_eps` : (λ_i ≥ 100, L ≥ 1, A₀ ≥ 0, Y ≥ 1) se Cbloco/Y ≤ CB, 36^k·21·CB² ≤ ε/9,
        E₁ = 2B/(nA+1)^k + (1+B)^k e^{−Λ/4} ≤ 1, 1536·64^k·E₁ ≤ ε/9,
        (16L^{3A₀}/Y)·k·CntR ≤ Mc e 64·16^k·336L^{3A₀}(1+3B)^{2k}·Mc ≤ ε/9, então ρ2 ≤ ε.
  * `rhoc2T_le_Gamma` : ρ2 ≤ ε ≤ 1 ≤ Γ e Rcru·Ccru ≤ Γ ⟹ ρc2 ≤ Γ.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * as cotas em L: o arquivo do regime.
-/
import H13Tau
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-- **Cbloco/Y em termos de cotas simples**: com `1 + ln N ≤ ℓ`, `Y^{−1/5} ≤ yb`, `N/Y ≤ ν` e
`1/(Q+1) ≤ q`: `Cbloco(c,Y,Q,N,Ξ)/Y ≤ Ĉ((7(6c+1) + 8cℓ)yb + 2(72c²+12c)q + 2νℓ) + (48c²+14c+1)Cψ(2/Ξ)`. -/
theorem Cbloco_div_le' {c Y : ℝ} (hc : 0 ≤ c) (hY : 1 ≤ Y) {Q N : ℕ} (hN : 1 ≤ N) {Ξ : ℝ}
    (hΞ : 0 < Ξ) {ℓ yb ν q : ℝ} (hℓ : 1 + Real.log N ≤ ℓ) (hy : Y ^ (-(0.2 : ℝ)) ≤ yb)
    (hν : (N : ℝ) / Y ≤ ν) (hq : 1 / ((Q : ℝ) + 1) ≤ q) :
    Cbloco c Y Q N Ξ / Y ≤
      Chat * ((7 * (6 * c + 1) + 8 * c * ℓ) * yb + 2 * (72 * c ^ 2 + 12 * c) * q + 2 * ν * ℓ) +
      (48 * c ^ 2 + 14 * c + 1) * Cpsi * (2 / Ξ) := by
  refine (Cbloco_div_le hc hY hN hΞ).trans ?_
  have hY0 : 0 < Y := by linarith
  have hlN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hs0 : 0 ≤ Y ^ (-(0.2 : ℝ)) := Real.rpow_nonneg hY0.le _
  have hNY0 : 0 ≤ (N : ℝ) / Y := by positivity
  have hCh := Chat_nonneg
  have e1 : 2 * (72 * c ^ 2 + 12 * c) / ((Q : ℝ) + 1) = 2 * (72 * c ^ 2 + 12 * c) * (1 / ((Q : ℝ) + 1)) := by
    ring
  rw [e1]
  have hc1 : 0 ≤ 72 * c ^ 2 + 12 * c := by positivity
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hcl : 0 ≤ c * ℓ := mul_nonneg hc hℓ0
  gcongr
  all_goals (first | linarith | nlinarith [hcl])

namespace DadosOp

variable {O : DadosOp}

/-- **ρ2 ≤ ε** a partir das três peças. -/
theorem rho2T_le_eps (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) (hL : 1 ≤ O.L) (hA : 0 ≤ O.A₀)
    (hY : 1 ≤ O.Y) {Nt B : ℕ} {Ξ Λ Pmin : ℝ} (hΞ : 0 < Ξ) (hP : 0 < Pmin) {ε CB Mc : ℝ}
    (hCb : Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ Nt Ξ / O.Y ≤ CB)
    (hL1 : 36 ^ O.J.card * (21 * CB ^ 2) ≤ ε / 9)
    (hE1 : 2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4) ≤ 1)
    (hB1 : 1536 * 64 ^ O.J.card *
      (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)) ≤ ε / 9)
    (hMc : (16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin) ≤ Mc)
    (hM1 : 64 * 16 ^ O.J.card * (336 * O.L ^ (3 * O.A₀)) * (1 + 3 * (B : ℝ)) ^ (2 * O.J.card) * Mc ≤ ε / 9)
    (hε0 : 0 ≤ ε) :
    O.rho2T Nt B Ξ Λ Pmin ≤ ε := by
  have hY0 : 0 < O.Y := by linarith
  have hCb0 : 0 ≤ Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ Nt Ξ / O.Y :=
    div_nonneg (Cbloco_nonneg (by norm_num) hY0.le _ _ hΞ) hY0.le
  have r1 : O.rhoLimpa Nt Ξ ≤ ε / 9 := by
    refine (rhoLimpa_le hl hY Nt Ξ).trans (le_trans ?_ hL1)
    have : (Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ Nt Ξ / O.Y) ^ 2 ≤ CB ^ 2 := pow_le_pow_left₀ hCb0 hCb 2
    gcongr
  have r2 : O.rhoBruto2 B Λ ≤ ε / 9 := (rhoBruto2_le hl B Λ hE1).trans hB1
  have r3 : O.rhoMaior B Pmin ≤ ε / 9 := by
    refine (rhoMaior_le hl hL hA hY B hP).trans (le_trans ?_ hM1)
    have h0 : 0 ≤ 64 * 16 ^ O.J.card * (336 * O.L ^ (3 * O.A₀)) * (1 + 3 * (B : ℝ)) ^ (2 * O.J.card) := by
      have : 0 ≤ O.L ^ (3 * O.A₀) := Real.rpow_nonneg (by linarith) _
      positivity
    exact mul_le_mul_of_nonneg_left hMc h0
  unfold rho2T
  apply max_le hε0
  linarith

/-- **ρc2 ≤ Γ**. -/
theorem rhoc2T_le_Gamma {Nt B : ℕ} {Ξ Λ Pmin ε Γ : ℝ} (hε : O.rho2T Nt B Ξ Λ Pmin ≤ ε) (hε1 : ε ≤ 1)
    (hΓ1 : 1 ≤ Γ) (hRC : O.Rcru B * O.Ccru B ≤ Γ) : O.rhoc2T Nt B Ξ Λ Pmin ≤ Γ := by
  unfold rhoc2T
  exact max_le (by linarith) hRC

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.Cbloco_div_le'
#print axioms H1Lichtman.DadosOp.rho2T_le_eps
#print axioms H1Lichtman.DadosOp.rhoc2T_le_Gamma
