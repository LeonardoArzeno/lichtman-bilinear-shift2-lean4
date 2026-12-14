/-
# Os arcos maiores: as contas finais entre números reais   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo: as desigualdades entre números reais que
  levam a cota de `arco_total` à forma K·S·(MN·Y²).

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cota_E`         : o erro das células ≤ 311296·(4Lη + 1872Lψ + 7520π)·S·XY², se ε·Lc²·LA·L³ ≤ S.
  * `cota_VD`        : VD ≤ 3584·Lc²L⁴·XY².
  * `cota_VCl`       : VC' ≤ LA⁶·3584·Lc²L⁴·XY².
  * `cota_VC`        : VC ≤ LA⁶·(256·θl²Lc²L⁴ + 98304·K81²·LA'²Lc²L)·MN·Y².
  * `cota_principal` : #células·(...) ≤ 32·Cp·(ε⁻³λ(24V₁ + 16V₂/(J₀+1)) + ε⁻³λ⁻¹·40V₃), se #células ≤ 64ε⁻³.
  * `cota_orcamento` : com os orçamentos B2–B5, a última ≤ 32·Cp·(24(256 + 98304K81²) + 16·3584 + 40·3584)·S·W.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1MaioresA
import Mathlib.Tactic

namespace H1Lichtman

theorem cota_E {Lc ε X Y G L LA Lη Lψ bY S : ℝ} {Kc : ℕ}
    (hε : 0 < ε) (hX : 0 < X) (hXε : 1 / X ≤ ε) (hG0 : 0 ≤ G) (hG : G ≤ 4 * Y)
    (hK1 : 1 ≤ Kc) (hKX : (Kc : ℝ) ≤ 4 * X) (hlK : 1 + Real.log Kc ≤ 2 * L)
    (hLA : 1 ≤ LA) (hbY0 : 0 ≤ bY) (hbY : bY ≤ 2 * LA) (hLη : 0 ≤ Lη) (hLψ : 0 ≤ Lψ)
    (hB : ε * (Lc ^ 2 * LA * L ^ 3) ≤ S) :
    Lc ^ 2 * (4 * ε * (Lη + 4 * Real.pi * bY) + (Lψ + 2 * Real.pi * bY) * (576 * ε + 1296 / X)) *
        (G ^ 2 * (608 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3)))
      ≤ 311296 * (4 * Lη + 1872 * Lψ + 7520 * Real.pi) * S * (X * Y ^ 2) := by
  have hpi := Real.pi_pos
  have hlK0 : 0 ≤ 1 + Real.log Kc := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ Kc by exact_mod_cast hK1); linarith
  have hL0 : 0 ≤ L := by linarith
  have hc0 : 0 ≤ 4 * Lη + 1872 * Lψ + 7520 * Real.pi := by linarith
  have p1 : 0 ≤ Lη + 4 * Real.pi * bY := by have := mul_nonneg hpi.le hbY0; linarith
  have p2 : 0 ≤ Lψ + 2 * Real.pi * bY := by have := mul_nonneg hpi.le hbY0; linarith
  have p3 : 0 ≤ 576 * ε + 1296 / X := by
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 1296) hX.le; linarith
  have h1 : 4 * ε * (Lη + 4 * Real.pi * bY) + (Lψ + 2 * Real.pi * bY) * (576 * ε + 1296 / X)
      ≤ ε * LA * (4 * Lη + 1872 * Lψ + 7520 * Real.pi) := by
    have e1 : 1296 / X ≤ 1296 * ε := by
      rw [div_le_iff₀ hX]
      have := (div_le_iff₀ hX).mp hXε
      linarith
    have e2 : 576 * ε + 1296 / X ≤ 1872 * ε := by linarith
    have e3 : Lψ + 2 * Real.pi * bY ≤ LA * (Lψ + 4 * Real.pi) := by
      have a1 : Lψ ≤ LA * Lψ := by nlinarith [mul_nonneg (sub_nonneg.mpr hLA) hLψ]
      have a2 := mul_le_mul_of_nonneg_left hbY (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      nlinarith
    have e4 : Lη + 4 * Real.pi * bY ≤ LA * (Lη + 8 * Real.pi) := by
      have a1 : Lη ≤ LA * Lη := by nlinarith [mul_nonneg (sub_nonneg.mpr hLA) hLη]
      have a2 := mul_le_mul_of_nonneg_left hbY (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
      nlinarith
    have e5 : (Lψ + 2 * Real.pi * bY) * (576 * ε + 1296 / X)
        ≤ LA * (Lψ + 4 * Real.pi) * (1872 * ε) :=
      mul_le_mul e3 e2 p3 (mul_nonneg (by linarith) (by linarith))
    have e6 : 4 * ε * (Lη + 4 * Real.pi * bY) ≤ 4 * ε * (LA * (Lη + 8 * Real.pi)) :=
      mul_le_mul_of_nonneg_left e4 (by linarith)
    calc _ ≤ 4 * ε * (LA * (Lη + 8 * Real.pi)) + LA * (Lψ + 4 * Real.pi) * (1872 * ε) :=
          add_le_add e6 e5
      _ = ε * LA * (4 * Lη + 1872 * Lψ + 7520 * Real.pi) := by ring
  have h2 : G ^ 2 * (608 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3)) ≤ 311296 * (X * Y ^ 2 * L ^ 3) := by
    have g1 : G ^ 2 ≤ (4 * Y) ^ 2 := pow_le_pow_left₀ hG0 hG 2
    have g2 : (Kc : ℝ) * (1 + Real.log Kc) ^ 3 ≤ (4 * X) * (2 * L) ^ 3 :=
      mul_le_mul hKX (pow_le_pow_left₀ hlK0 hlK 3) (pow_nonneg hlK0 3) (by linarith)
    calc G ^ 2 * (608 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3))
        ≤ (4 * Y) ^ 2 * (608 * ((4 * X) * (2 * L) ^ 3)) :=
          mul_le_mul g1 (mul_le_mul_of_nonneg_left g2 (by norm_num))
            (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlK0 3)))
            (by positivity)
      _ = 311296 * (X * Y ^ 2 * L ^ 3) := by ring
  have hW : 0 ≤ X * Y ^ 2 := mul_nonneg hX.le (sq_nonneg Y)
  calc Lc ^ 2 * (4 * ε * (Lη + 4 * Real.pi * bY) + (Lψ + 2 * Real.pi * bY) * (576 * ε + 1296 / X)) *
        (G ^ 2 * (608 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3)))
      ≤ Lc ^ 2 * (ε * LA * (4 * Lη + 1872 * Lψ + 7520 * Real.pi)) * (311296 * (X * Y ^ 2 * L ^ 3)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg Lc)) h2
          (mul_nonneg (sq_nonneg G) (mul_nonneg (by norm_num)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlK0 3))))
          (mul_nonneg (sq_nonneg Lc) (mul_nonneg (mul_nonneg hε.le (by linarith)) hc0))
    _ = 311296 * (4 * Lη + 1872 * Lψ + 7520 * Real.pi) * (ε * (Lc ^ 2 * LA * L ^ 3)) * (X * Y ^ 2) := by
        ring
    _ ≤ 311296 * (4 * Lη + 1872 * Lψ + 7520 * Real.pi) * S * (X * Y ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hW
        exact mul_le_mul_of_nonneg_left hB (by linarith)

theorem cota_VD {G Y X L Lc : ℝ} {Kc : ℕ} (hG0 : 0 ≤ G) (hG : G ≤ 4 * Y) (hX : 0 < X) (hL : 1 ≤ L)
    (hK1 : 1 ≤ Kc) (hKX : (Kc : ℝ) ≤ 4 * X) (hlK : 1 + Real.log Kc ≤ 2 * L) :
    G ^ 2 * (1 + 4 * (Kc : ℝ) * (1 + Real.log Kc) / (2 * Real.pi * X)) *
        (Lc ^ 2 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3))
      ≤ 3584 * (Lc ^ 2 * L ^ 4) * (X * Y ^ 2) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hL0 : 0 < L := by linarith
  have hlK0 : 0 ≤ 1 + Real.log Kc := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ Kc by exact_mod_cast hK1); linarith
  have hK0 : (0 : ℝ) ≤ Kc := Nat.cast_nonneg _
  have g1 : G ^ 2 ≤ (4 * Y) ^ 2 := pow_le_pow_left₀ hG0 hG 2
  have g2 : 1 + 4 * (Kc : ℝ) * (1 + Real.log Kc) / (2 * Real.pi * X) ≤ 7 * L := by
    have hKl : (Kc : ℝ) * (1 + Real.log Kc) ≤ (4 * X) * (2 * L) :=
      mul_le_mul hKX hlK hlK0 (by linarith)
    have p1 : 3 * (L * X) ≤ Real.pi * (L * X) := by nlinarith [mul_pos hL0 hX]
    have : 4 * (Kc : ℝ) * (1 + Real.log Kc) / (2 * Real.pi * X) ≤ 6 * L := by
      rw [div_le_iff₀ (mul_pos (by positivity) hX)]
      nlinarith [mul_pos hL0 hX]
    linarith
  have g3 : (Kc : ℝ) * (1 + Real.log Kc) ^ 3 ≤ (4 * X) * (2 * L) ^ 3 :=
    mul_le_mul hKX (pow_le_pow_left₀ hlK0 hlK 3) (pow_nonneg hlK0 3) (by linarith)
  have hA : 0 ≤ 1 + 4 * (Kc : ℝ) * (1 + Real.log Kc) / (2 * Real.pi * X) := by
    have : 0 ≤ 4 * (Kc : ℝ) * (1 + Real.log Kc) / (2 * Real.pi * X) :=
      div_nonneg (mul_nonneg (by positivity) hlK0) (mul_nonneg (by positivity) hX.le)
    linarith
  calc G ^ 2 * (1 + 4 * (Kc : ℝ) * (1 + Real.log Kc) / (2 * Real.pi * X)) *
        (Lc ^ 2 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3))
      ≤ (4 * Y) ^ 2 * (7 * L) * (Lc ^ 2 * ((4 * X) * (2 * L) ^ 3)) :=
        mul_le_mul (mul_le_mul g1 g2 hA (by positivity))
          (mul_le_mul_of_nonneg_left g3 (sq_nonneg Lc))
          (mul_nonneg (sq_nonneg Lc) (mul_nonneg hK0 (pow_nonneg hlK0 3)))
          (mul_nonneg (by positivity) (by linarith))
    _ = 3584 * (Lc ^ 2 * L ^ 4) * (X * Y ^ 2) := by ring

theorem cota_VCl {G Y X L Lc LA : ℝ} {Kc q : ℕ} (hG0 : 0 ≤ G) (hG : G ≤ 4 * Y) (hX : 0 < X)
    (hL : 1 ≤ L) (hK1 : 1 ≤ Kc) (hKX : (Kc : ℝ) ≤ 4 * X) (hlK : 1 + Real.log Kc ≤ 2 * L)
    (hqLA : (q : ℝ) ≤ LA) :
    (q : ℝ) ^ 6 * (G ^ 2 * (1 + 4 * (Kc : ℝ) * (1 + Real.log Kc) / (2 * Real.pi * X)) *
        (Lc ^ 2 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3)))
      ≤ LA ^ 6 * (3584 * (Lc ^ 2 * L ^ 4)) * (X * Y ^ 2) := by
  have h := cota_VD (Lc := Lc) hG0 hG hX hL hK1 hKX hlK
  have hq6 : (q : ℝ) ^ 6 ≤ LA ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqLA 6
  have hb : 0 ≤ 3584 * (Lc ^ 2 * L ^ 4) * (X * Y ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg hX.le (sq_nonneg Y))
  calc (q : ℝ) ^ 6 * (G ^ 2 * (1 + 4 * (Kc : ℝ) * (1 + Real.log Kc) / (2 * Real.pi * X)) *
        (Lc ^ 2 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3)))
      ≤ (q : ℝ) ^ 6 * (3584 * (Lc ^ 2 * L ^ 4) * (X * Y ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ LA ^ 6 * (3584 * (Lc ^ 2 * L ^ 4) * (X * Y ^ 2)) := mul_le_mul_of_nonneg_right hq6 hb
    _ = LA ^ 6 * (3584 * (Lc ^ 2 * L ^ 4)) * (X * Y ^ 2) := by ring

theorem cota_VC {G Y L Lc LA θl K81 LA' M N : ℝ} {Kc q : ℕ} (hG0 : 0 ≤ G) (hG : G ≤ 4 * Y)
    (hM : 0 < M) (hN : 0 < N) (hX1 : 1 ≤ M * N) (hL : 1 ≤ L)
    (hK1 : 1 ≤ Kc) (hKX : (Kc : ℝ) ≤ 4 * (M * N)) (hlK : 1 + Real.log Kc ≤ 2 * L)
    (hqLA : (q : ℝ) ≤ LA) :
    (q : ℝ) ^ 6 * ((θl * Y) ^ 2 * ((1 + (2 + 4 * (Kc : ℝ) * (1 + Real.log Kc)) / (2 * Real.pi * (M * N))) *
        (Lc ^ 2 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3))) +
      G ^ 2 * (K81 * (2 * M) * LA') ^ 2 * (3 * (256 * N * L) * (2 * N * Lc ^ 2)) /
        (2 * Real.pi * (M * N)))
      ≤ LA ^ 6 * (256 * (θl ^ 2 * Lc ^ 2 * L ^ 4) + 98304 * K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1)) *
          (M * N * Y ^ 2) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hX : 0 < M * N := mul_pos hM hN
  have hL0 : 0 < L := by linarith
  have hlK0 : 0 ≤ 1 + Real.log Kc := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ Kc by exact_mod_cast hK1); linarith
  have hK0 : (0 : ℝ) ≤ Kc := Nat.cast_nonneg _
  have h2pX : 0 < 2 * Real.pi * (M * N) := mul_pos (by positivity) hX
  -- primeira parte
  have f1 : 1 + (2 + 4 * (Kc : ℝ) * (1 + Real.log Kc)) / (2 * Real.pi * (M * N)) ≤ 8 * L := by
    have hKl : (Kc : ℝ) * (1 + Real.log Kc) ≤ (4 * (M * N)) * (2 * L) :=
      mul_le_mul hKX hlK hlK0 (by linarith)
    have p1 : 3 * (M * N) ≤ Real.pi * (M * N) := by nlinarith
    have p2 : 3 * (L * (M * N)) ≤ Real.pi * (L * (M * N)) := by nlinarith [mul_pos hL0 hX]
    have p3 : 0 < L * (M * N) := mul_pos hL0 hX
    have : (2 + 4 * (Kc : ℝ) * (1 + Real.log Kc)) / (2 * Real.pi * (M * N)) ≤ 1 + 6 * L := by
      rw [div_le_iff₀ h2pX]
      nlinarith
    linarith
  have f2 : (Kc : ℝ) * (1 + Real.log Kc) ^ 3 ≤ (4 * (M * N)) * (2 * L) ^ 3 :=
    mul_le_mul hKX (pow_le_pow_left₀ hlK0 hlK 3) (pow_nonneg hlK0 3) (by linarith)
  have hA1 : 0 ≤ 1 + (2 + 4 * (Kc : ℝ) * (1 + Real.log Kc)) / (2 * Real.pi * (M * N)) := by
    have : 0 ≤ (2 + 4 * (Kc : ℝ) * (1 + Real.log Kc)) / (2 * Real.pi * (M * N)) :=
      div_nonneg (by nlinarith [mul_nonneg hK0 hlK0]) h2pX.le
    linarith
  have P1 : (θl * Y) ^ 2 * ((1 + (2 + 4 * (Kc : ℝ) * (1 + Real.log Kc)) / (2 * Real.pi * (M * N))) *
        (Lc ^ 2 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3)))
      ≤ 256 * (θl ^ 2 * Lc ^ 2 * L ^ 4) * (M * N * Y ^ 2) := by
    calc _ ≤ (θl * Y) ^ 2 * ((8 * L) * (Lc ^ 2 * ((4 * (M * N)) * (2 * L) ^ 3))) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact mul_le_mul f1 (mul_le_mul_of_nonneg_left f2 (sq_nonneg Lc))
            (mul_nonneg (sq_nonneg Lc) (mul_nonneg hK0 (pow_nonneg hlK0 3))) (by linarith)
      _ = 256 * (θl ^ 2 * Lc ^ 2 * L ^ 4) * (M * N * Y ^ 2) := by ring
  -- segunda parte
  have hZ : 0 ≤ K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1) * (M * N) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg hL0.le 1))) (sq_nonneg _)
  have g1 : G ^ 2 ≤ 16 * Y ^ 2 := by nlinarith [pow_le_pow_left₀ hG0 hG 2]
  have key : ∀ Z : ℝ, 0 ≤ Z → 6144 * G ^ 2 * Z ≤ 2 * Real.pi * (98304 * Y ^ 2 * Z) := by
    intro Z hZ0
    have a : 6144 * G ^ 2 * Z ≤ 98304 * Y ^ 2 * Z := by
      nlinarith [mul_le_mul_of_nonneg_right g1 hZ0]
    have b : 0 ≤ 98304 * Y ^ 2 * Z := mul_nonneg (by positivity) hZ0
    have c : 98304 * Y ^ 2 * Z ≤ 2 * Real.pi * (98304 * Y ^ 2 * Z) :=
      le_mul_of_one_le_left b (by linarith)
    linarith
  have P2 : G ^ 2 * (K81 * (2 * M) * LA') ^ 2 * (3 * (256 * N * L) * (2 * N * Lc ^ 2)) /
        (2 * Real.pi * (M * N))
      ≤ 98304 * K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1) * (M * N * Y ^ 2) := by
    rw [div_le_iff₀ h2pX]
    have e1 : G ^ 2 * (K81 * (2 * M) * LA') ^ 2 * (3 * (256 * N * L) * (2 * N * Lc ^ 2))
        = 6144 * G ^ 2 * (K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1) * (M * N) ^ 2) := by ring
    have e2 : 98304 * K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1) * (M * N * Y ^ 2) * (2 * Real.pi * (M * N))
        = 2 * Real.pi * (98304 * Y ^ 2 * (K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1) * (M * N) ^ 2)) := by
      ring
    rw [e1, e2]
    exact key _ hZ
  have hB : 0 ≤ 256 * (θl ^ 2 * Lc ^ 2 * L ^ 4) * (M * N * Y ^ 2) +
      98304 * K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1) * (M * N * Y ^ 2) := by
    have hW : 0 ≤ M * N * Y ^ 2 := mul_nonneg hX.le (sq_nonneg Y)
    have a1 : 0 ≤ 256 * (θl ^ 2 * Lc ^ 2 * L ^ 4) := by positivity
    have a2 : 0 ≤ 98304 * K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1) :=
      mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (pow_nonneg hL0.le 1))
    exact add_nonneg (mul_nonneg a1 hW) (mul_nonneg a2 hW)
  have hq6 : (q : ℝ) ^ 6 ≤ LA ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqLA 6
  calc (q : ℝ) ^ 6 * ((θl * Y) ^ 2 * ((1 + (2 + 4 * (Kc : ℝ) * (1 + Real.log Kc)) /
          (2 * Real.pi * (M * N))) * (Lc ^ 2 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3))) +
        G ^ 2 * (K81 * (2 * M) * LA') ^ 2 * (3 * (256 * N * L) * (2 * N * Lc ^ 2)) /
          (2 * Real.pi * (M * N)))
      ≤ (q : ℝ) ^ 6 * (256 * (θl ^ 2 * Lc ^ 2 * L ^ 4) * (M * N * Y ^ 2) +
          98304 * K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1) * (M * N * Y ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add P1 P2) (by positivity)
    _ ≤ LA ^ 6 * (256 * (θl ^ 2 * Lc ^ 2 * L ^ 4) * (M * N * Y ^ 2) +
          98304 * K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1) * (M * N * Y ^ 2)) :=
        mul_le_mul_of_nonneg_right hq6 hB
    _ = _ := by ring

theorem cota_principal {nk ε lam Cp J0 VC VC' VD V1 V2 V3 : ℝ}
    (hnk0 : 0 ≤ nk) (hnk : nk ≤ 64 * ε⁻¹ ^ 3) (hlam : 0 < lam) (hCp : 0 ≤ Cp) (hJ0 : 0 ≤ J0)
    (hVC : VC ≤ V1) (hVC' : VC' ≤ V2) (hVD : VD ≤ V3) (h1 : 0 ≤ V1) (h2 : 0 ≤ V2) (h3 : 0 ≤ V3) :
    nk * ((lam / 2) * (Cp * (24 * VC + 16 / (J0 + 1) * VC')) +
        (lam⁻¹ / 2) * (Cp * (24 * VD + 16 / (J0 + 1) * VD)))
      ≤ 32 * Cp * (ε⁻¹ ^ 3 * lam * (24 * V1 + 16 / (J0 + 1) * V2) + ε⁻¹ ^ 3 * lam⁻¹ * (40 * V3)) := by
  have hJ1 : 0 < J0 + 1 := by linarith
  have hd : 0 ≤ 16 / (J0 + 1) := div_nonneg (by norm_num) hJ1.le
  have hd16 : 16 / (J0 + 1) ≤ 16 := by rw [div_le_iff₀ hJ1]; nlinarith
  have hli : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hl2 : 0 ≤ lam / 2 := by linarith
  have hli2 : 0 ≤ lam⁻¹ / 2 := div_nonneg hli.le (by norm_num)
  have hZ0 : 0 ≤ (lam / 2) * (Cp * (24 * V1 + 16 / (J0 + 1) * V2)) + (lam⁻¹ / 2) * (Cp * (40 * V3)) := by
    have a : 0 ≤ 24 * V1 + 16 / (J0 + 1) * V2 := by have := mul_nonneg hd h2; linarith
    have b : 0 ≤ 40 * V3 := by linarith
    exact add_nonneg (mul_nonneg hl2 (mul_nonneg hCp a)) (mul_nonneg hli2 (mul_nonneg hCp b))
  have hle : (lam / 2) * (Cp * (24 * VC + 16 / (J0 + 1) * VC')) +
        (lam⁻¹ / 2) * (Cp * (24 * VD + 16 / (J0 + 1) * VD))
      ≤ (lam / 2) * (Cp * (24 * V1 + 16 / (J0 + 1) * V2)) + (lam⁻¹ / 2) * (Cp * (40 * V3)) := by
    have a1 : 24 * VC + 16 / (J0 + 1) * VC' ≤ 24 * V1 + 16 / (J0 + 1) * V2 := by
      have := mul_le_mul_of_nonneg_left hVC' hd; linarith
    have a2 : 24 * VD + 16 / (J0 + 1) * VD ≤ 40 * V3 := by
      have b1 := mul_le_mul_of_nonneg_left hVD hd
      have b2 := mul_le_mul_of_nonneg_right hd16 h3
      linarith
    have c1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 hCp) hl2
    have c2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a2 hCp) hli2
    linarith
  calc nk * ((lam / 2) * (Cp * (24 * VC + 16 / (J0 + 1) * VC')) +
        (lam⁻¹ / 2) * (Cp * (24 * VD + 16 / (J0 + 1) * VD)))
      ≤ nk * ((lam / 2) * (Cp * (24 * V1 + 16 / (J0 + 1) * V2)) + (lam⁻¹ / 2) * (Cp * (40 * V3))) :=
        mul_le_mul_of_nonneg_left hle hnk0
    _ ≤ (64 * ε⁻¹ ^ 3) * ((lam / 2) * (Cp * (24 * V1 + 16 / (J0 + 1) * V2)) +
          (lam⁻¹ / 2) * (Cp * (40 * V3))) := mul_le_mul_of_nonneg_right hnk hZ0
    _ = 32 * Cp * (ε⁻¹ ^ 3 * lam * (24 * V1 + 16 / (J0 + 1) * V2) +
          ε⁻¹ ^ 3 * lam⁻¹ * (40 * V3)) := by ring

theorem cota_orcamento {ε lam Cp J0 LA θl Lc L LA' K81 S W : ℝ} (hCp : 0 ≤ Cp) (hW : 0 ≤ W)
    (hB2 : ε⁻¹ ^ 3 * lam * (LA ^ 6 * θl ^ 2 * Lc ^ 2 * L ^ 4) ≤ S)
    (hB3 : ε⁻¹ ^ 3 * lam * (LA ^ 6 * LA' ^ 2 * Lc ^ 2 * L ^ 1) ≤ S)
    (hB4 : ε⁻¹ ^ 3 * lam * (LA ^ 6 * Lc ^ 2 * L ^ 4) / (J0 + 1) ≤ S)
    (hB5 : ε⁻¹ ^ 3 * lam⁻¹ * (Lc ^ 2 * L ^ 4) ≤ S) :
    32 * Cp * (ε⁻¹ ^ 3 * lam * (24 * (LA ^ 6 * (256 * (θl ^ 2 * Lc ^ 2 * L ^ 4) +
        98304 * K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1)) * W) +
        16 / (J0 + 1) * (LA ^ 6 * (3584 * (Lc ^ 2 * L ^ 4)) * W)) +
      ε⁻¹ ^ 3 * lam⁻¹ * (40 * (3584 * (Lc ^ 2 * L ^ 4) * W)))
      ≤ 32 * Cp * (24 * (256 + 98304 * K81 ^ 2) + 16 * 3584 + 40 * 3584) * S * W := by
  have e : ε⁻¹ ^ 3 * lam * (24 * (LA ^ 6 * (256 * (θl ^ 2 * Lc ^ 2 * L ^ 4) +
        98304 * K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1)) * W) +
        16 / (J0 + 1) * (LA ^ 6 * (3584 * (Lc ^ 2 * L ^ 4)) * W)) +
      ε⁻¹ ^ 3 * lam⁻¹ * (40 * (3584 * (Lc ^ 2 * L ^ 4) * W))
      = 6144 * ((ε⁻¹ ^ 3 * lam * (LA ^ 6 * θl ^ 2 * Lc ^ 2 * L ^ 4)) * W)
        + 2359296 * (K81 ^ 2 * ((ε⁻¹ ^ 3 * lam * (LA ^ 6 * LA' ^ 2 * Lc ^ 2 * L ^ 1)) * W))
        + 57344 * ((ε⁻¹ ^ 3 * lam * (LA ^ 6 * Lc ^ 2 * L ^ 4) / (J0 + 1)) * W)
        + 143360 * ((ε⁻¹ ^ 3 * lam⁻¹ * (Lc ^ 2 * L ^ 4)) * W) := by ring
  rw [e]
  have hK : 0 ≤ K81 ^ 2 := sq_nonneg _
  have t2 := mul_le_mul_of_nonneg_right hB2 hW
  have t3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB3 hW) hK
  have t4 := mul_le_mul_of_nonneg_right hB4 hW
  have t5 := mul_le_mul_of_nonneg_right hB5 hW
  have hin : 6144 * ((ε⁻¹ ^ 3 * lam * (LA ^ 6 * θl ^ 2 * Lc ^ 2 * L ^ 4)) * W)
        + 2359296 * (K81 ^ 2 * ((ε⁻¹ ^ 3 * lam * (LA ^ 6 * LA' ^ 2 * Lc ^ 2 * L ^ 1)) * W))
        + 57344 * ((ε⁻¹ ^ 3 * lam * (LA ^ 6 * Lc ^ 2 * L ^ 4) / (J0 + 1)) * W)
        + 143360 * ((ε⁻¹ ^ 3 * lam⁻¹ * (Lc ^ 2 * L ^ 4)) * W)
      ≤ 6144 * (S * W) + 2359296 * (K81 ^ 2 * (S * W)) + 57344 * (S * W) + 143360 * (S * W) := by
    linarith
  calc 32 * Cp * (6144 * ((ε⁻¹ ^ 3 * lam * (LA ^ 6 * θl ^ 2 * Lc ^ 2 * L ^ 4)) * W)
        + 2359296 * (K81 ^ 2 * ((ε⁻¹ ^ 3 * lam * (LA ^ 6 * LA' ^ 2 * Lc ^ 2 * L ^ 1)) * W))
        + 57344 * ((ε⁻¹ ^ 3 * lam * (LA ^ 6 * Lc ^ 2 * L ^ 4) / (J0 + 1)) * W)
        + 143360 * ((ε⁻¹ ^ 3 * lam⁻¹ * (Lc ^ 2 * L ^ 4)) * W))
      ≤ 32 * Cp * (6144 * (S * W) + 2359296 * (K81 ^ 2 * (S * W)) + 57344 * (S * W) +
          143360 * (S * W)) := mul_le_mul_of_nonneg_left hin (by linarith)
    _ = 32 * Cp * (24 * (256 + 98304 * K81 ^ 2) + 16 * 3584 + 40 * 3584) * S * W := by ring

end H1Lichtman

#print axioms H1Lichtman.cota_E
#print axioms H1Lichtman.cota_VD
#print axioms H1Lichtman.cota_VCl
#print axioms H1Lichtman.cota_VC
#print axioms H1Lichtman.cota_principal
#print axioms H1Lichtman.cota_orcamento
