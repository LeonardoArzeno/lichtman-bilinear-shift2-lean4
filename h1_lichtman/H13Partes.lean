/-
# As parcelas T1 e ε₉₄ da Prop. 9.1 relativas a Y·M·N   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Montagem assintótica: as duas parcelas de
  `prop91_h96` que não envolvem T_R, escritas como Y·M·N vezes um fator.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (desigualdades reais; hipóteses escritas nos enunciados)
  * `parte_T1` : com K + 2 ≤ 6MN, K ≤ 4MN, Y·Q₀ ≤ MN·q₁, 1 + ln Q₀ ≤ 2L, 1 + ln K ≤ 2L,
        k(nAΩm + nA²m)·(⌊4Y⌋²·(Bb²·4((K+2)/Y·(1+ln Q₀)³ + 2Q₀(1+ln Q₀)²) + Bb²(16L^{3A₀}/Y)·19K(1+ln K)³))
        ≤ Y·MN·(k(nAΩ + nA²)m·Bb²·(3072L³ + 512q₁L² + 155648·L^{3A₀}L³)).
  * `parte_T2` : (0 < V ≤ 1) (V²/2^e)·2Bb²·Hs·(495(6/π²)·2^eYMN·εb + c·C·2^eYM·N·Sb⁵·μ·Nb·κ_V·T·(F/V))
        ≤ Y·MN·(2Bb²·Hs·(495εb + c·C·Sb⁵·μ·Nb·κ_V·T·(F/V))).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * K = ⌊4MN⌋, Q₀ = ⌈K^{3/4}⌉, q₁ = 8·e^{2L^β − L/4}: o teorema na escala fixa.
-/
import H13Escala1
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-- **A parcela do Lema 9.3** (erro do termo com `Q₀`): com `K + 2 ≤ 6MN`, `K ≤ 4MN`,
`Y·Q₀ ≤ MN·q₁`, `1 + ln Q₀ ≤ 2L` e `1 + ln K ≤ 2L`, a parcela fica `≤ Y·MN·(…)`. -/
theorem parte_T1 {k nA Ω m Bb Y L A₀ M N q₁ : ℝ} {K Q₀ : ℕ}
    (hk : 0 ≤ k) (hnA : 0 ≤ nA) (hΩ : 0 ≤ Ω) (hm : 0 ≤ m) (hY : 1 ≤ Y) (hL : 1 ≤ L)
    (hMN : 0 ≤ M * N) (hK2 : (K : ℝ) + 2 ≤ 6 * (M * N)) (hK4 : (K : ℝ) ≤ 4 * (M * N))
    (hq₁ : 0 ≤ q₁) (hYQ : Y * Q₀ ≤ M * N * q₁)
    (hlQ : 1 + Real.log Q₀ ≤ 2 * L) (hlK : 1 + Real.log K ≤ 2 * L) :
    k * (nA * Ω * m + nA ^ 2 * m) * ((⌊4 * Y⌋₊ : ℝ) ^ 2 *
          (Bb ^ 2 * (4 * (((K : ℝ) + 2) / Y * (1 + Real.log Q₀) ^ 3 +
            2 * Q₀ * (1 + Real.log Q₀) ^ 2))
          + Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))))
      ≤ Y * (M * N) * (k * (nA * Ω + nA ^ 2) * m * Bb ^ 2 *
          (3072 * L ^ 3 + 512 * q₁ * L ^ 2 + 155648 * (L ^ (3 * A₀) * L ^ 3))) := by
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < L := by linarith
  set lQ := 1 + Real.log Q₀ with hlQd
  set lK := 1 + Real.log K with hlKd
  have hlQ0 : 0 ≤ lQ := by have := Real.log_natCast_nonneg Q₀; linarith
  have hlK0 : 0 ≤ lK := by have := Real.log_natCast_nonneg K; linarith
  have hF : (⌊4 * Y⌋₊ : ℝ) ^ 2 ≤ 16 * Y ^ 2 := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ 4 * Y by positivity)
    have h0 : (0 : ℝ) ≤ ⌊4 * Y⌋₊ := Nat.cast_nonneg _
    nlinarith
  have hLA : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hL0.le _
  have hB2 : 0 ≤ Bb ^ 2 := sq_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Q₀ := Nat.cast_nonneg _
  have hinner0 : 0 ≤ Bb ^ 2 * (4 * (((K : ℝ) + 2) / Y * lQ ^ 3 + 2 * Q₀ * lQ ^ 2))
      + Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) * (19 * ((K : ℝ) * lK ^ 3)) := by positivity
  -- as três peças
  have p1 : 16 * Y ^ 2 * (Bb ^ 2 * (4 * (((K : ℝ) + 2) / Y * lQ ^ 3))) ≤
      Y * (M * N) * (Bb ^ 2 * (3072 * L ^ 3)) := by
    have e : 16 * Y ^ 2 * (Bb ^ 2 * (4 * (((K : ℝ) + 2) / Y * lQ ^ 3))) =
        64 * Bb ^ 2 * Y * (((K : ℝ) + 2) * lQ ^ 3) := by field_simp; ring
    rw [e]
    have h3 : lQ ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlQ0 hlQ 3
    have : ((K : ℝ) + 2) * lQ ^ 3 ≤ (6 * (M * N)) * (2 * L) ^ 3 :=
      mul_le_mul hK2 h3 (by positivity) (by positivity)
    have h64 : 0 ≤ 64 * Bb ^ 2 * Y := by positivity
    calc 64 * Bb ^ 2 * Y * (((K : ℝ) + 2) * lQ ^ 3) ≤ 64 * Bb ^ 2 * Y * ((6 * (M * N)) * (2 * L) ^ 3) :=
          mul_le_mul_of_nonneg_left this h64
      _ = Y * (M * N) * (Bb ^ 2 * (3072 * L ^ 3)) := by ring
  have p2 : 16 * Y ^ 2 * (Bb ^ 2 * (4 * (2 * Q₀ * lQ ^ 2))) ≤
      Y * (M * N) * (Bb ^ 2 * (512 * q₁ * L ^ 2)) := by
    have e : 16 * Y ^ 2 * (Bb ^ 2 * (4 * (2 * Q₀ * lQ ^ 2))) = 128 * Bb ^ 2 * Y * ((Y * Q₀) * lQ ^ 2) := by
      ring
    rw [e]
    have h2 : lQ ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hlQ0 hlQ 2
    have : (Y * Q₀) * lQ ^ 2 ≤ (M * N * q₁) * (2 * L) ^ 2 :=
      mul_le_mul hYQ h2 (by positivity) (by positivity)
    have h128 : 0 ≤ 128 * Bb ^ 2 * Y := by positivity
    calc 128 * Bb ^ 2 * Y * ((Y * Q₀) * lQ ^ 2) ≤ 128 * Bb ^ 2 * Y * ((M * N * q₁) * (2 * L) ^ 2) :=
          mul_le_mul_of_nonneg_left this h128
      _ = Y * (M * N) * (Bb ^ 2 * (512 * q₁ * L ^ 2)) := by ring
  have p3 : 16 * Y ^ 2 * (Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) * (19 * ((K : ℝ) * lK ^ 3))) ≤
      Y * (M * N) * (Bb ^ 2 * (155648 * (L ^ (3 * A₀) * L ^ 3))) := by
    have e : 16 * Y ^ 2 * (Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) * (19 * ((K : ℝ) * lK ^ 3))) =
        4864 * Bb ^ 2 * L ^ (3 * A₀) * Y * ((K : ℝ) * lK ^ 3) := by field_simp; ring
    rw [e]
    have h3 : lK ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlK0 hlK 3
    have : (K : ℝ) * lK ^ 3 ≤ (4 * (M * N)) * (2 * L) ^ 3 :=
      mul_le_mul hK4 h3 (by positivity) (by positivity)
    have h48 : 0 ≤ 4864 * Bb ^ 2 * L ^ (3 * A₀) * Y := by positivity
    calc 4864 * Bb ^ 2 * L ^ (3 * A₀) * Y * ((K : ℝ) * lK ^ 3)
        ≤ 4864 * Bb ^ 2 * L ^ (3 * A₀) * Y * ((4 * (M * N)) * (2 * L) ^ 3) :=
          mul_le_mul_of_nonneg_left this h48
      _ = Y * (M * N) * (Bb ^ 2 * (155648 * (L ^ (3 * A₀) * L ^ 3))) := by ring
  have hpre : 0 ≤ k * (nA * Ω * m + nA ^ 2 * m) := by positivity
  calc k * (nA * Ω * m + nA ^ 2 * m) * ((⌊4 * Y⌋₊ : ℝ) ^ 2 *
          (Bb ^ 2 * (4 * (((K : ℝ) + 2) / Y * lQ ^ 3 + 2 * Q₀ * lQ ^ 2))
          + Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) * (19 * ((K : ℝ) * lK ^ 3))))
      ≤ k * (nA * Ω * m + nA ^ 2 * m) * (16 * Y ^ 2 *
          (Bb ^ 2 * (4 * (((K : ℝ) + 2) / Y * lQ ^ 3 + 2 * Q₀ * lQ ^ 2))
          + Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) * (19 * ((K : ℝ) * lK ^ 3)))) := by
        gcongr
    _ = k * (nA * Ω * m + nA ^ 2 * m) * (16 * Y ^ 2 * (Bb ^ 2 * (4 * (((K : ℝ) + 2) / Y * lQ ^ 3))) +
          16 * Y ^ 2 * (Bb ^ 2 * (4 * (2 * Q₀ * lQ ^ 2))) +
          16 * Y ^ 2 * (Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) * (19 * ((K : ℝ) * lK ^ 3)))) := by ring
    _ ≤ k * (nA * Ω * m + nA ^ 2 * m) * (Y * (M * N) * (Bb ^ 2 * (3072 * L ^ 3)) +
          Y * (M * N) * (Bb ^ 2 * (512 * q₁ * L ^ 2)) +
          Y * (M * N) * (Bb ^ 2 * (155648 * (L ^ (3 * A₀) * L ^ 3)))) := by
        gcongr
    _ = Y * (M * N) * (k * (nA * Ω + nA ^ 2) * m * Bb ^ 2 *
          (3072 * L ^ 3 + 512 * q₁ * L ^ 2 + 155648 * (L ^ (3 * A₀) * L ^ 3))) := by ring

/-- **A parcela ε₉₄ por escala**: `(V²/2^e)·ε₉₄(e) ≤ Y·M·N·(2·Bb²·Hs·(495·εb + c·C·S⁵·μ·Nb·κ_V·T·(F/V)))`
com V ≤ 1 (e as demais quantidades ≥ 0). -/
theorem parte_T2 {V Bb Hs Y M N εb C Sb μ Nb κV T F c : ℝ} (e : ℕ) (hV0 : 0 < V) (hV1 : V ≤ 1)
    (hHs : 0 ≤ Hs) (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N) (hεb : 0 ≤ εb) (hC : 0 ≤ C) (hSb : 0 ≤ Sb)
    (hμ : 0 ≤ μ) (hNb : 0 ≤ Nb) (hκV : 0 ≤ κV) (hT : 0 ≤ T) (hF : 0 ≤ F) (hc : 0 ≤ c) :
    V ^ 2 / 2 ^ e * (2 * Bb ^ 2 * (Hs * (33 * 15 * (6 / Real.pi ^ 2) * ((2 : ℝ) ^ e * Y * M * N) * εb
        + c * (C * ((2 : ℝ) ^ e * Y * M) * N * Sb ^ 5 * μ) * Nb * (κV * T * (F / V)))))
      ≤ Y * (M * N) * (2 * Bb ^ 2 * Hs * (495 * εb + c * C * Sb ^ 5 * μ * Nb * κV * T * (F / V))) := by
  have hpi : 6 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := Real.pi_gt_three; nlinarith
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hV2 : V ^ 2 ≤ 1 := by nlinarith
  have e1 : V ^ 2 / 2 ^ e * (2 * Bb ^ 2 * (Hs * (33 * 15 * (6 / Real.pi ^ 2) * ((2 : ℝ) ^ e * Y * M * N) * εb
        + c * (C * ((2 : ℝ) ^ e * Y * M) * N * Sb ^ 5 * μ) * Nb * (κV * T * (F / V)))))
      = V ^ 2 * (Y * (M * N) * (2 * Bb ^ 2 * Hs * (495 * (6 / Real.pi ^ 2) * εb +
          c * C * Sb ^ 5 * μ * Nb * κV * T * (F / V)))) := by
    field_simp; ring
  rw [e1]
  have hX : 0 ≤ Y * (M * N) * (2 * Bb ^ 2 * Hs * (495 * (6 / Real.pi ^ 2) * εb +
          c * C * Sb ^ 5 * μ * Nb * κV * T * (F / V))) := by positivity
  calc V ^ 2 * (Y * (M * N) * (2 * Bb ^ 2 * Hs * (495 * (6 / Real.pi ^ 2) * εb +
          c * C * Sb ^ 5 * μ * Nb * κV * T * (F / V))))
      ≤ 1 * (Y * (M * N) * (2 * Bb ^ 2 * Hs * (495 * (6 / Real.pi ^ 2) * εb +
          c * C * Sb ^ 5 * μ * Nb * κV * T * (F / V)))) := mul_le_mul_of_nonneg_right hV2 hX
    _ ≤ Y * (M * N) * (2 * Bb ^ 2 * Hs * (495 * εb + c * C * Sb ^ 5 * μ * Nb * κV * T * (F / V))) := by
        rw [one_mul]
        have : 495 * (6 / Real.pi ^ 2) * εb ≤ 495 * εb := by nlinarith
        have h0 : 0 ≤ Y * (M * N) * (2 * Bb ^ 2 * Hs) := by positivity
        have := mul_le_mul_of_nonneg_left (add_le_add_right this (c * C * Sb ^ 5 * μ * Nb * κV * T * (F / V))) h0
        linarith

end H1Lichtman

#print axioms H1Lichtman.parte_T1
#print axioms H1Lichtman.parte_T2
