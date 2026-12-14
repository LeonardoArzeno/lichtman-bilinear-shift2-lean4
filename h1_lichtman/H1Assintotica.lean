/-
# Assíntotas para o fechamento da seção 6 de Lichtman   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean". Este arquivo: as comparações de tamanho usadas para
  fechar as cotas de erro (H1Cotas): exp((ln x)^α) vence toda potência de ln x, e exp(2(ln x)^β)
  fica abaixo de x^{1/4} quando β < 1.

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (sem hipótese além das escritas)
  * `pot_le_exp`      : α, b > 0 ⟹ c·L^d ≤ exp(b·L^α) para L grande.
  * `rpow_le_eps_mul` : β < 1, ε > 0 ⟹ L^β ≤ ε·L para L grande.
  * `pot_le_raiz_Pp`  : α > 0 ⟹ c·(ln x)^d ≤ √⌊exp((ln x)^α)⌋ para x grande.
  * `pot_exp_le_quarta` : β < 1 ⟹ c·(ln x)^d·exp(2(ln x)^β) ≤ x^{1/4} para x grande.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses.
-/
import H1Cotas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter

namespace H1Lichtman

theorem pot_le_exp {α b : ℝ} (hα : 0 < α) (hb : 0 < b) (c d : ℝ) :
    ∀ᶠ L : ℝ in atTop, c * L ^ d ≤ Real.exp (b * L ^ α) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d / α) b hb).comp
    (tendsto_rpow_atTop hα)
  have hpos : (0 : ℝ) < 1 / (|c| + 1) := by positivity
  have h2 := h1.eventually (eventually_le_nhds hpos)
  filter_upwards [h2, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  simp only [Function.comp] at hL
  have hL0 : 0 ≤ L := by linarith
  have e0 : α * (d / α) = d := by field_simp
  have e1 : (L ^ α) ^ (d / α) = L ^ d := by rw [← Real.rpow_mul hL0, e0]
  rw [e1] at hL
  have hexp := Real.exp_pos (b * L ^ α)
  have h3 : L ^ d ≤ 1 / (|c| + 1) * Real.exp (b * L ^ α) := by
    have h4 := mul_le_mul_of_nonneg_right hL hexp.le
    rw [mul_assoc, ← Real.exp_add, show -b * L ^ α + b * L ^ α = 0 by ring, Real.exp_zero,
      mul_one] at h4
    exact h4
  have hLd : 0 ≤ L ^ d := Real.rpow_nonneg hL0 d
  have hc1 : 0 < |c| + 1 := by positivity
  calc c * L ^ d ≤ (|c| + 1) * L ^ d := by
        have := le_abs_self c
        nlinarith
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * Real.exp (b * L ^ α)) := mul_le_mul_of_nonneg_left h3 hc1.le
    _ = Real.exp (b * L ^ α) := by field_simp

theorem rpow_le_eps_mul {β ε : ℝ} (hβ : β < 1) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, L ^ β ≤ ε * L := by
  have h1 := (tendsto_rpow_neg_atTop (show 0 < 1 - β by linarith)).eventually
    (eventually_le_nhds hε)
  filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with L hL hL0
  have e : L ^ β = L ^ (-(1 - β)) * L := by
    rw [← Real.rpow_add_one hL0.ne']; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hL hL0.le

theorem tendsto_log_nat : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop

/-- `c·(ln x)^d ≤ √⌊exp((ln x)^α)⌋` para x grande. -/
theorem pot_le_raiz_Pp {α : ℝ} (hα : 0 < α) (c d : ℝ) :
    ∀ᶠ x : ℝ in atTop, c * (Real.log x) ^ d ≤ Real.sqrt (⌊Real.exp ((Real.log x) ^ α)⌋₊ : ℝ) := by
  have h1 := tendsto_log_nat.eventually (pot_le_exp hα (show (0 : ℝ) < 1 / 2 by norm_num)
    (c * Real.sqrt 2) d)
  have h2 := tendsto_log_nat.eventually ((tendsto_rpow_atTop hα).eventually_ge_atTop 1)
  filter_upwards [h1, h2] with x hx1 hx2
  set L := Real.log x
  set t := L ^ α
  have ht1 : 1 ≤ t := hx2
  have hexp2 : 2 ≤ Real.exp t := by
    have := Real.add_one_le_exp t; linarith
  -- ⌊e^t⌋ ≥ e^t / 2
  have hfl : Real.exp t / 2 ≤ (⌊Real.exp t⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp t)
    linarith
  have hsq : Real.sqrt (Real.exp t / 2) ≤ Real.sqrt (⌊Real.exp t⌋₊ : ℝ) := Real.sqrt_le_sqrt hfl
  have hval : Real.sqrt (Real.exp t / 2) = Real.exp (1 / 2 * t) / Real.sqrt 2 := by
    rw [Real.sqrt_div (Real.exp_pos t).le]
    congr 1
    have e : Real.exp t = (Real.exp (1 / 2 * t)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [e, Real.sqrt_sq (Real.exp_pos _).le]
  have hs2 : 0 < Real.sqrt 2 := by positivity
  rw [hval] at hsq
  calc c * L ^ d = (c * Real.sqrt 2 * L ^ d) / Real.sqrt 2 := by field_simp
    _ ≤ Real.exp (1 / 2 * t) / Real.sqrt 2 := div_le_div_of_nonneg_right hx1 hs2.le
    _ ≤ _ := hsq

/-- `c·(ln x)^d·exp(2(ln x)^β) ≤ x^{1/4}` para x grande, se β < 1. -/
theorem pot_exp_le_quarta {β : ℝ} (hβ : β < 1) (c d : ℝ) :
    ∀ᶠ x : ℝ in atTop, c * (Real.log x) ^ d * Real.exp (2 * (Real.log x) ^ β)
      ≤ x ^ (1 / 4 : ℝ) := by
  have h1 := tendsto_log_nat.eventually (pot_le_exp (α := 1) one_pos (show (0 : ℝ) < 1 / 8 by norm_num) c d)
  have h2 := tendsto_log_nat.eventually (rpow_le_eps_mul hβ (show (0 : ℝ) < 1 / 16 by norm_num))
  filter_upwards [h1, h2, eventually_gt_atTop (0 : ℝ)] with x hx1 hx2 hx0
  set L := Real.log x
  rw [Real.rpow_one] at hx1
  have hcL : c * L ^ d ≤ Real.exp (1 / 8 * L) := hx1
  have hq : x ^ (1 / 4 : ℝ) = Real.exp (1 / 8 * L) * Real.exp (1 / 8 * L) := by
    rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]; congr 1; ring
  have he : Real.exp (2 * L ^ β) ≤ Real.exp (1 / 8 * L) := by
    apply Real.exp_le_exp.mpr; linarith
  rw [hq]
  by_cases hneg : c * L ^ d ≤ 0
  · have : c * L ^ d * Real.exp (2 * L ^ β) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
    have : 0 ≤ Real.exp (1 / 8 * L) * Real.exp (1 / 8 * L) := by positivity
    linarith
  · push Not at hneg
    exact mul_le_mul hcL he (Real.exp_pos _).le (Real.exp_pos _).le

end H1Lichtman

#print axioms H1Lichtman.pot_le_exp
#print axioms H1Lichtman.rpow_le_eps_mul
#print axioms H1Lichtman.pot_le_raiz_Pp
#print axioms H1Lichtman.pot_exp_le_quarta
