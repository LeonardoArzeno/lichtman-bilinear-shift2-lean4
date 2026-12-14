/-
# A contagem de grandes valores de B, de forma explícita   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). A contagem `cotaB` dos intervalos onde B é grande
  é limitada por 30(1 + Λ²)(1 + Λ)·16^r·r^{rk}·θ^{−2r} quando Y^r ≥ 2T + 3 e log((4Y)^r) ≤ Λ.

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas no enunciado)
  * `cotaB_explicita` : 0 < θ ≤ 1, Y ≥ 4, 1 ≤ M₀ ≤ 4Y, cG ≤ 4Y, r ≥ 1, T ≥ 0, Y^r ≥ 2T + 3,
                        log((4Y)^r) ≤ Λ ⟹ cotaB r θ Y T M₀ cG k ≤ 30(1 + Λ²)(1 + Λ)·16^r·r^{rk}·θ^{−2r}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas no enunciado.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1ArcoTotal
import Mathlib.Tactic

namespace H1Lichtman

theorem cotaB_explicita {r : ℕ} {θ Y T Λ : ℝ} {M₀ cG k : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hY : 4 ≤ Y) (hM01 : 1 ≤ M₀) (hM0 : (M₀ : ℝ) ≤ 4 * Y) (hcG : (cG : ℝ) ≤ 4 * Y) (hr : 1 ≤ r)
    (hT : 0 ≤ T) (hYr : 2 * T + 3 ≤ Y ^ r) (hΛ : Real.log ((4 * Y) ^ r) ≤ Λ) :
    cotaB r θ Y T M₀ cG k
      ≤ 30 * (1 + Λ ^ 2) * (1 + Λ) * (16 : ℝ) ^ r * (r : ℝ) ^ (r * k) / θ ^ (2 * r) := by
  have hY0 : 0 < Y := by linarith
  have hM0r : (1 : ℝ) ≤ ((M₀ ^ r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hM01
  have hM0le : ((M₀ ^ r : ℕ) : ℝ) ≤ (4 * Y) ^ r := by
    push_cast; exact pow_le_pow_left₀ (by positivity) hM0 r
  have hlog0 : 0 ≤ Real.log ((M₀ ^ r : ℕ) : ℝ) := Real.log_nonneg hM0r
  have hlogle : Real.log ((M₀ ^ r : ℕ) : ℝ) ≤ Λ :=
    (Real.log_le_log (by positivity) hM0le).trans hΛ
  have hΛ0 : 0 ≤ Λ := hlog0.trans hlogle
  have hcGr : (cG : ℝ) ^ r ≤ (4 * Y) ^ r := pow_le_pow_left₀ (by positivity) hcG r
  have hθY : 0 < θ * Y := by positivity
  unfold cotaB
  rw [div_le_div_iff₀ (pow_pos hθY _) (pow_pos hθ0 _)]
  -- numerador
  have h1 : 1 + Real.log ((M₀ ^ r : ℕ) : ℝ) ^ 2 ≤ 1 + Λ ^ 2 := by
    have := pow_le_pow_left₀ hlog0 hlogle 2; linarith
  have h2 : 2 * (T + 1) + 1 + 4 * ((M₀ ^ r : ℕ) : ℝ) * (1 + Real.log ((M₀ ^ r : ℕ) : ℝ))
      ≤ Y ^ r + 4 * (4 * Y) ^ r * (1 + Λ) := by
    have : 4 * ((M₀ ^ r : ℕ) : ℝ) * (1 + Real.log ((M₀ ^ r : ℕ) : ℝ)) ≤ 4 * (4 * Y) ^ r * (1 + Λ) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    linarith
  have hYr0 : 0 < Y ^ r := pow_pos hY0 r
  -- (θY)^{2r} = θ^{2r} Y^{2r}
  have e1 : (θ * Y) ^ (2 * r) = θ ^ (2 * r) * (Y ^ r) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm r 2]
  have e2 : (4 * Y) ^ r = 4 ^ r * Y ^ r := mul_pow 4 Y r
  have e16 : (16 : ℝ) ^ r = 4 ^ r * 4 ^ r := by rw [← mul_pow]; norm_num
  rw [e1]
  -- lado esquerdo ≤ 3·2(1+Λ²)·(Y^r + 4(4Y)^r(1+Λ))·(4Y)^r·r^{rk}·θ^{2r}
  have hrk : 0 ≤ (r : ℝ) ^ (r * k) := by positivity
  have hθ2 : 0 < θ ^ (2 * r) := pow_pos hθ0 _
  have hpos1 : 0 ≤ 1 + Real.log ((M₀ ^ r : ℕ) : ℝ) ^ 2 := by positivity
  have hpos2 : 0 ≤ 2 * (T + 1) + 1 + 4 * ((M₀ ^ r : ℕ) : ℝ) * (1 + Real.log ((M₀ ^ r : ℕ) : ℝ)) := by
    positivity
  calc 3 * (2 * (1 + Real.log ((M₀ ^ r : ℕ) : ℝ) ^ 2) *
          (2 * (T + 1) + 1 + 4 * ((M₀ ^ r : ℕ) : ℝ) * (1 + Real.log ((M₀ ^ r : ℕ) : ℝ))) *
          ((cG : ℝ) ^ r * (r : ℝ) ^ (r * k))) * θ ^ (2 * r)
      ≤ 3 * (2 * (1 + Λ ^ 2) * (Y ^ r + 4 * (4 * Y) ^ r * (1 + Λ)) *
          ((4 * Y) ^ r * (r : ℝ) ^ (r * k))) * θ ^ (2 * r) := by
        gcongr
    _ = 6 * (1 + Λ ^ 2) * (Y ^ r + 4 * (4 ^ r * Y ^ r) * (1 + Λ)) *
          (4 ^ r * Y ^ r) * (r : ℝ) ^ (r * k) * θ ^ (2 * r) := by rw [e2]; ring
    _ ≤ 6 * (1 + Λ ^ 2) * (5 * 4 ^ r * Y ^ r * (1 + Λ)) *
          (4 ^ r * Y ^ r) * (r : ℝ) ^ (r * k) * θ ^ (2 * r) := by
        have h4 : (1 : ℝ) ≤ 4 ^ r := one_le_pow₀ (by norm_num)
        have : Y ^ r + 4 * (4 ^ r * Y ^ r) * (1 + Λ) ≤ 5 * 4 ^ r * Y ^ r * (1 + Λ) := by
          nlinarith [mul_nonneg hYr0.le hΛ0, mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 4 ^ r) hYr0.le) hΛ0]
        gcongr
    _ = 30 * (1 + Λ ^ 2) * (1 + Λ) * (16 : ℝ) ^ r * (r : ℝ) ^ (r * k) * (θ ^ (2 * r) * (Y ^ r) ^ 2) := by
        rw [e16]; ring
    _ ≤ 30 * (1 + Λ ^ 2) * (1 + Λ) * (16 : ℝ) ^ r * (r : ℝ) ^ (r * k) * (θ ^ (2 * r) * (Y ^ r) ^ 2) :=
        le_refl _

end H1Lichtman

#print axioms H1Lichtman.cotaB_explicita
