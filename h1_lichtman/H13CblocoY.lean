/-
# A constante do bloco da aresta limpa dividida por Y   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Montagem assintótica a partir de `h96_final`: a peça rhoLimpa
  depende de Cbloco/Y (H13NormasL, `rhoLimpa_le`); aqui Cbloco/Y fica em termos simples.

DEFINIÇÕES
  * (nenhuma nova) Cbloco (H13Bloco), Chat (H13Limpa), Cpsi (H1Fourier).

O QUE ESTÁ PROVADO (c ≥ 0, Y ≥ 1, N ≥ 1, Ξ > 0)
  * `Cbloco_div_le` : Cbloco(c, Y, Q, N, Ξ)/Y ≤
        Ĉ·((7(6c+1) + 8c(1 + ln N))·Y^{−1/5} + 2(72c² + 12c)/(Q+1) + 2(N/Y)(1 + ln N))
        + (48c² + 14c + 1)·Cψ·(2/Ξ).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas no enunciado.

DE ONDE VÊM AS HIPÓTESES
  * c = 2816, Q = ⌊L^{A₀}⌋, N = Nt (truncamento livre), Ξ: as escolhas da aresta limpa.
-/
import H13NormasL
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-- **`Cbloco/Y` em termos simples** (Y ≥ 1, N ≥ 1):
`Cbloco(c,Y,Q,N,Ξ)/Y ≤ Ĉ·((7(6c+1) + 8c(1+ln N))·Y^{−1/5} + 2(72c²+12c)/(Q+1) + 2(N/Y)(1+ln N))
   + (48c²+14c+1)·Cψ·(2/Ξ)`. -/
theorem Cbloco_div_le {c Y : ℝ} (hc : 0 ≤ c) (hY : 1 ≤ Y) {Q N : ℕ} (hN : 1 ≤ N) {Ξ : ℝ}
    (hΞ : 0 < Ξ) :
    Cbloco c Y Q N Ξ / Y ≤
      Chat * ((7 * (6 * c + 1) + 8 * c * (1 + Real.log N)) * Y ^ (-(0.2 : ℝ)) +
        2 * (72 * c ^ 2 + 12 * c) / ((Q : ℝ) + 1) + 2 * ((N : ℝ) / Y) * (1 + Real.log N)) +
      (48 * c ^ 2 + 14 * c + 1) * Cpsi * (2 / Ξ) := by
  have hY0 : 0 < Y := by linarith
  set s := Y ^ (-(0.2 : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hY0 _
  have h08 : Y ^ (0.8 : ℝ) = Y * s := by
    rw [hs, ← Real.rpow_one_add' hY0.le (by norm_num)]; norm_num
  have h12 : Y ^ (1 / 2 : ℝ) ≤ Y ^ (0.8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have h1 : (1 : ℝ) ≤ Y ^ (0.8 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hYs : 1 ≤ Y * s := h08 ▸ h1
  have h12' : Y ^ (1 / 2 : ℝ) ≤ Y * s := h08 ▸ h12
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hCh := Chat_nonneg
  have hCp := Cpsi_nonneg
  have hQ : 0 < (Q : ℝ) + 1 := by positivity
  have hY12 : 0 ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hY0.le _
  rw [div_le_iff₀ hY0]
  unfold Cbloco
  rw [h08]
  -- parte de Ĉ
  have hA : (6 * c * (Y * s) + 1) + 2 * ((72 * c ^ 2 + 12 * c) * Y / ((Q : ℝ) + 1) +
      4 * c * Y ^ (1 / 2 : ℝ) * (1 + Real.log N) + 3 * (6 * c * (Y * s) + 1) +
      N * (1 + Real.log N))
      ≤ ((7 * (6 * c + 1) + 8 * c * (1 + Real.log N)) * s +
        2 * (72 * c ^ 2 + 12 * c) / ((Q : ℝ) + 1) + 2 * ((N : ℝ) / Y) * (1 + Real.log N)) * Y := by
    have e2 : 2 * ((N : ℝ) / Y) * (1 + Real.log N) * Y = 2 * (N * (1 + Real.log N)) := by
      field_simp
    have eR : ((7 * (6 * c + 1) + 8 * c * (1 + Real.log N)) * s +
        2 * (72 * c ^ 2 + 12 * c) / ((Q : ℝ) + 1) + 2 * ((N : ℝ) / Y) * (1 + Real.log N)) * Y
        = (7 * (6 * c + 1) + 8 * c * (1 + Real.log N)) * s * Y +
          2 * (72 * c ^ 2 + 12 * c) / ((Q : ℝ) + 1) * Y + 2 * (N * (1 + Real.log N)) := by
      rw [← e2]; ring
    have t1 : c * (1 + Real.log N) * (Y * s - Y ^ (1 / 2 : ℝ)) ≥ 0 := by
      have : 0 ≤ Y * s - Y ^ (1 / 2 : ℝ) := by linarith
      positivity
    have key : (7 * (6 * c + 1) + 8 * c * (1 + Real.log N)) * s * Y +
          2 * (72 * c ^ 2 + 12 * c) / ((Q : ℝ) + 1) * Y + 2 * (N * (1 + Real.log N)) -
        ((6 * c * (Y * s) + 1) + 2 * ((72 * c ^ 2 + 12 * c) * Y / ((Q : ℝ) + 1) +
          4 * c * Y ^ (1 / 2 : ℝ) * (1 + Real.log N) + 3 * (6 * c * (Y * s) + 1) +
          N * (1 + Real.log N)))
        = 7 * (Y * s - 1) + 8 * (c * (1 + Real.log N) * (Y * s - Y ^ (1 / 2 : ℝ))) := by
      ring
    rw [eR]
    linarith
  -- parte de Cψ
  have hB : (48 * c ^ 2 * Y + 8 * c * Y ^ (1 / 2 : ℝ) + 6 * c * (Y * s) + 1) ≤
      (48 * c ^ 2 + 14 * c + 1) * Y := by
    have hs1 : s ≤ 1 := by
      rw [hs]; exact Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
    have hsY : Y * s ≤ Y := by nlinarith
    have u1 : 0 ≤ c * (Y - Y ^ (1 / 2 : ℝ)) := mul_nonneg hc (by linarith)
    have u2 : 0 ≤ c * (Y - Y * s) := mul_nonneg hc (by linarith)
    have key : (48 * c ^ 2 + 14 * c + 1) * Y -
        (48 * c ^ 2 * Y + 8 * c * Y ^ (1 / 2 : ℝ) + 6 * c * (Y * s) + 1)
        = 8 * (c * (Y - Y ^ (1 / 2 : ℝ))) + 6 * (c * (Y - Y * s)) + (Y - 1) := by ring
    linarith
  have hB' : (48 * c ^ 2 * Y + 8 * c * Y ^ (1 / 2 : ℝ) + 6 * c * (Y * s) + 1) * (Cpsi * (2 / Ξ)) ≤
      (48 * c ^ 2 + 14 * c + 1) * Y * (Cpsi * (2 / Ξ)) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have hA' := mul_le_mul_of_nonneg_left hA hCh
  nlinarith

end H1Lichtman

#print axioms H1Lichtman.Cbloco_div_le
