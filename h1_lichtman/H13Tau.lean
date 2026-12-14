/-
# A cota do termo τ (o cotaV relativo)   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Montagem assintótica: o termo
  (K'_e + 1)·W^{2R}·tau0 de `delta96_le` (H13TermoR) em termos de uma cota grande G e de κ ≈ #células.

DEFINIÇÕES
  * nenhuma nova (tau0 em H13TermoR).

O QUE ESTÁ PROVADO (C ≥ 0, Y, M, N > 0, κ > 0, G ≥ 1)
  * `tau_le` : se κ ≤ K ≤ 2κ, Pr⁵·Pr₁ ≤ G, min(2^eYM, N)^{−1/100} ≤ κ^{−2}, 4608·N₂·2^e·Y ≤ G,
        4608·N₂·2^e·Y/(2^eYMN) ≤ w, (N₂+1)(2 + 2Fc(2(2Q·1024 + 201))) ≤ G, 0 ≤ K'+1 ≤ G e
        0 ≤ W^{2R} ≤ G, então
        (K'+1)·W^{2R}·tau0 ≤ G²·(24·C·G/κ + 120·(16384·G/κ + 64·w) + G·(30/κ + 2·C·G/κ²)).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas no enunciado.

DE ONDE VÊM AS HIPÓTESES
  * κ = e^{δ'·ln x/200}, G = exp((ln x)^{γ₀}) com β + 1/2 < γ₀ < 1: o arquivo do regime.
-/
import H13Lado
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-- **A cota de τ**: com `κ ≤ K ≤ 2κ` (κ > 0), `Pr⁵·Pr₁ ≤ G`, `min(2^eYM, N)^{−1/100} ≤ κ⁻²`,
`4608·N₂·2^e·Y ≤ G`, `4608·N₂·2^e·Y/(2^eYMN) ≤ w`, `(N₂+1)(2 + 2Fc(2(2Q·1024+201))) ≤ G`,
`K'+1 ≤ G` e `W^{2R} ≤ G` (G ≥ 1, C ≥ 0):
`(K'+1)·W^{2R}·tau0 ≤ G·G·(24·C·G/κ + 120·(16384·G/κ + 64·w) + G·(30/κ + 2·C·G/κ²))`. -/
theorem tau_le {C : ℝ} (hC0 : 0 ≤ C) {e N₂ K : ℕ} {Pr Pr₁ Fc Q : ℝ} (hPr : 0 ≤ Pr) (hPr₁ : 0 ≤ Pr₁)
    (hFc : 0 ≤ Fc) (hQ : 0 ≤ Q) (hY : 0 < O.Y) (hM : 0 < O.M) (hN : 0 < O.N)
    {κ G w Kp1 Wp : ℝ} (hκ : 0 < κ) (hK1 : κ ≤ K) (hK2 : (K : ℝ) ≤ 2 * κ) (hG1 : 1 ≤ G)
    (hPP : Pr ^ 5 * Pr₁ ≤ G)
    (hμ : (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ)) ≤ (κ ^ 2)⁻¹)
    (hW0 : 4608 * (N₂ : ℝ) * (2 : ℝ) ^ e * O.Y ≤ G)
    (hw : 4608 * (N₂ : ℝ) * (2 : ℝ) ^ e * O.Y / ((2 : ℝ) ^ e * O.Y * O.M * O.N) ≤ w)
    (hFQ : ((N₂ : ℝ) + 1) * (2 + 2 * (Fc * (2 * (2 * Q * 1024 + 2 * 100 + 1)))) ≤ G)
    (hKp0 : 0 ≤ Kp1) (hKp : Kp1 ≤ G) (hWp0 : 0 ≤ Wp) (hWp : Wp ≤ G) :
    Kp1 * Wp * O.tau0 C e N₂ K Pr Pr₁ Fc Q ≤
      G * G * (24 * C * G / κ + 120 * (16384 * G / κ + 64 * w) + G * (30 / κ + 2 * C * G / κ ^ 2)) := by
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le hκ hK1
  have hpi : 6 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := Real.pi_gt_three; nlinarith
  have hpi0 : 0 ≤ 6 / Real.pi ^ 2 := by positivity
  set μ := (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ)) with hμd
  have hμ0 : 0 ≤ μ := Real.rpow_nonneg (le_min (by positivity) hN.le) _
  set W0 := 4608 * (N₂ : ℝ) * (2 : ℝ) ^ e * O.Y with hW0d
  have hW00 : 0 ≤ W0 := by positivity
  have hAN : 0 < (2 : ℝ) ^ e * O.Y * O.M * O.N := by positivity
  have hw0 : 0 ≤ W0 / ((2 : ℝ) ^ e * O.Y * O.M * O.N) := by positivity
  set FQ := ((N₂ : ℝ) + 1) * (2 + 2 * (Fc * (2 * (2 * Q * 1024 + 2 * 100 + 1)))) with hFQd
  have hFQ0 : 0 ≤ FQ := by positivity
  -- termo 1: K·12·C·PP·μ ≤ 24·C·G/κ
  have t1 : (K : ℝ) * (12 * (C * Pr ^ 5 * Pr₁ * μ)) ≤ 24 * C * G / κ := by
    have hPP0 : 0 ≤ Pr ^ 5 * Pr₁ := by positivity
    have a : (K : ℝ) * μ ≤ 2 * κ * (κ ^ 2)⁻¹ := mul_le_mul hK2 hμ hμ0 (by positivity)
    have b : 2 * κ * (κ ^ 2)⁻¹ = 2 / κ := by field_simp
    have c : (K : ℝ) * (12 * (C * Pr ^ 5 * Pr₁ * μ)) = 12 * C * (Pr ^ 5 * Pr₁) * ((K : ℝ) * μ) := by
      ring
    rw [c]
    calc 12 * C * (Pr ^ 5 * Pr₁) * ((K : ℝ) * μ) ≤ 12 * C * G * (2 / κ) := by
          rw [← b]; gcongr
      _ = 24 * C * G / κ := by ring
  -- termo 2: 120·(16384·W0/K + 64·W0/(AN))·(6/π²) ≤ 120·(16384·G/κ + 64·w)
  have t2 : 120 * (16384 * W0 / K + 64 * W0 / ((2 : ℝ) ^ e * O.Y * O.M * O.N)) * (6 / Real.pi ^ 2)
      ≤ 120 * (16384 * G / κ + 64 * w) := by
    have a : 16384 * W0 / K ≤ 16384 * G / κ := by
      rw [div_le_div_iff₀ hK0 hκ]
      have := mul_le_mul hW0 hK1 hκ.le (by linarith)
      nlinarith
    have b : 64 * W0 / ((2 : ℝ) ^ e * O.Y * O.M * O.N) ≤ 64 * w := by
      rw [mul_div_assoc]; linarith
    have hs : 0 ≤ 16384 * W0 / K + 64 * W0 / ((2 : ℝ) ^ e * O.Y * O.M * O.N) := by positivity
    calc 120 * (16384 * W0 / K + 64 * W0 / ((2 : ℝ) ^ e * O.Y * O.M * O.N)) * (6 / Real.pi ^ 2)
        ≤ 120 * (16384 * W0 / K + 64 * W0 / ((2 : ℝ) ^ e * O.Y * O.M * O.N)) * 1 :=
          mul_le_mul_of_nonneg_left hpi (by positivity)
      _ ≤ 120 * (16384 * G / κ + 64 * w) := by linarith
  -- termo 3: FQ·(30·(6/π²)/K + 2·C·PP·μ) ≤ G·(30/κ + 2·C·G/κ²)
  have t3 : FQ * (30 * (6 / Real.pi ^ 2) / K + 2 * (C * Pr ^ 5 * Pr₁ * μ)) ≤
      G * (30 / κ + 2 * C * G / κ ^ 2) := by
    have a : 30 * (6 / Real.pi ^ 2) / K ≤ 30 / κ := by
      rw [div_le_div_iff₀ hK0 hκ]
      have : 30 * (6 / Real.pi ^ 2) * κ ≤ 30 * 1 * κ := by gcongr
      nlinarith
    have b : 2 * (C * Pr ^ 5 * Pr₁ * μ) ≤ 2 * C * G / κ ^ 2 := by
      have : C * (Pr ^ 5 * Pr₁) * μ ≤ C * G * (κ ^ 2)⁻¹ := by gcongr
      rw [div_eq_mul_inv]
      nlinarith
    have hs0 : 0 ≤ 30 * (6 / Real.pi ^ 2) / K + 2 * (C * Pr ^ 5 * Pr₁ * μ) := by positivity
    calc FQ * (30 * (6 / Real.pi ^ 2) / K + 2 * (C * Pr ^ 5 * Pr₁ * μ))
        ≤ G * (30 * (6 / Real.pi ^ 2) / K + 2 * (C * Pr ^ 5 * Pr₁ * μ)) :=
          mul_le_mul_of_nonneg_right hFQ hs0
      _ ≤ G * (30 / κ + 2 * C * G / κ ^ 2) := by gcongr
  have htau : O.tau0 C e N₂ K Pr Pr₁ Fc Q ≤
      24 * C * G / κ + 120 * (16384 * G / κ + 64 * w) + G * (30 / κ + 2 * C * G / κ ^ 2) := by
    unfold tau0
    rw [← hμd, ← hW0d, ← hFQd]
    linarith
  have ht0 : 0 ≤ O.tau0 C e N₂ K Pr Pr₁ Fc Q := by
    unfold tau0; rw [← hμd, ← hW0d, ← hFQd]; positivity
  calc Kp1 * Wp * O.tau0 C e N₂ K Pr Pr₁ Fc Q
      ≤ G * G * O.tau0 C e N₂ K Pr Pr₁ Fc Q := by gcongr
    _ ≤ G * G * (24 * C * G / κ + 120 * (16384 * G / κ + 64 * w) + G * (30 / κ + 2 * C * G / κ ^ 2)) := by
        gcongr

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.tau_le
