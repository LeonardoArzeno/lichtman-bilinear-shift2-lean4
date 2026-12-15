/-
# Etapa 2.3: a cota de 1/F num disco sem zeros; a função λ de Vinogradov–Korobov   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). A hipótese `RegiaoVKAlta`
  pede, além de L(s, χ) ≠ 0, a cota |1/L(s, χ)| ≤ (log |Im s|)^A. Ela sai de Borel–Carathéodory
  (`inv_dentro`, H1GRHLog) num disco sem zeros de raio da ordem da largura da região.

DEFINIÇÕES
  lamVK y = (log y)^{2/3}·(log log y)^{1/3}.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `inv_disco`    : F holomorfa e sem zeros em B(c, 2w), |F| ≤ U lá (U > 1), |1/F(c)| ≤ V (V ≥ 1)
                     ⟹ |1/F(s)| ≤ e^{16}·U⁹·V⁵ para |s − c| ≤ 5w/4 (`inv_dentro` com ρ = 19w/10,
                     r₁ = 5w/4).
  * `lamVK_mono`   : e ≤ y₁ ≤ y₂ ⟹ λ(y₁) ≤ λ(y₂).
  * `lamVK_pos`    : y > e^e ⟹ λ(y) > 0.
  * `lamVK_desloc` : y ≥ 16 ⟹ λ(y + 4) ≤ 2λ(y).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas (Borel–Carathéodory e o logaritmo holomorfo numa bola estão em
    H1GRHLog, a partir do Mathlib).
-/
import H2RegiaoQ
import H1GRHLog
import Mathlib.Tactic

open Complex Filter Topology Metric
open scoped Real

namespace H1Lichtman

/-- **1/F num disco sem zeros** (Borel–Carathéodory via `inv_dentro`): se F é holomorfa e sem zeros
em B(c, 2w), |F| ≤ U lá (U > 1) e |1/F(c)| ≤ V (V ≥ 1), então |1/F(s)| ≤ e^{16} U⁹ V⁵ para
|s − c| ≤ 5w/4. -/
theorem inv_disco {F : ℂ → ℂ} {c : ℂ} {w U V : ℝ} (hw : 0 < w) (hU : 1 < U) (hV : 1 ≤ V)
    (hF : DifferentiableOn ℂ F (ball c (2 * w))) (hF0 : ∀ z ∈ ball c (2 * w), F z ≠ 0)
    (hFU : ∀ z ∈ ball c (2 * w), ‖F z‖ ≤ U) (hFc : ‖(F c)⁻¹‖ ≤ V) {s : ℂ}
    (hs : ‖s - c‖ ≤ (5 / 4) * w) :
    ‖(F s)⁻¹‖ ≤ Real.exp 16 * U ^ 9 * V ^ 5 := by
  have hc : c ∈ ball c (2 * w) := mem_ball_self (by linarith)
  have hFc0 : F c ≠ 0 := hF0 c hc
  have hnc : 0 < ‖F c‖ := norm_pos_iff.mpr hFc0
  have hlogU : 0 < Real.log U := Real.log_pos hU
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV
  set ℓ₀ : ℝ := Real.log U + Real.log V with hℓ₀
  have hsmall : ∀ z ∈ ball c ((19 / 10) * w), Real.log ‖F z‖ ≤ Real.log U := by
    intro z hz
    have hz2 : z ∈ ball c (2 * w) := ball_subset_ball (by linarith) hz
    exact Real.log_le_log (norm_pos_iff.mpr (hF0 z hz2)) (hFU z hz2)
  have hcabs : |Real.log ‖F c‖| ≤ ℓ₀ := by
    rw [abs_le]
    constructor
    · have h1 : ‖(F c)⁻¹‖ = (‖F c‖)⁻¹ := norm_inv _
      have h2 : Real.log (‖F c‖)⁻¹ ≤ Real.log V := by
        rw [← h1]; exact Real.log_le_log (by rw [h1]; positivity) hFc
      rw [Real.log_inv] at h2
      linarith
    · have := Real.log_le_log hnc (hFU c hc)
      linarith
  have h := inv_dentro (R := 2 * w) (ρ := (19 / 10) * w) (r₁ := (5 / 4) * w) (m := Real.log U)
    (ℓ₀ := ℓ₀) hF hF0 (by positivity) (by linarith) (by linarith) hlogU hsmall hcabs hs
  have hcota : cotaBC (Real.log U) ((5 / 4) * w) ((19 / 10) * w) ℓ₀ ≤
      9 * Real.log U + 5 * Real.log V + 16 := by
    unfold cotaBC
    have hden : (19 / 10) * w - (5 / 4) * w = (13 / 20) * w := by ring
    have hsum : (19 / 10) * w + (5 / 4) * w = (63 / 20) * w := by ring
    rw [hden, hsum]
    have e1 : 2 * Real.log U * ((5 / 4) * w) / ((13 / 20) * w) = (50 / 13) * Real.log U := by
      field_simp; ring
    have e2 : (ℓ₀ + Real.pi) * ((63 / 20) * w) / ((13 / 20) * w) = (63 / 13) * (ℓ₀ + Real.pi) := by
      field_simp
    rw [e1, e2, hℓ₀]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith
  have hexp : Real.exp (9 * Real.log U + 5 * Real.log V + 16) = Real.exp 16 * U ^ 9 * V ^ 5 := by
    rw [show 9 * Real.log U + 5 * Real.log V + 16 = 16 + (Real.log (U ^ 9) + Real.log (V ^ 5)) by
      rw [Real.log_pow, Real.log_pow]; push_cast; ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
    ring
  calc ‖(F s)⁻¹‖ ≤ Real.exp (cotaBC (Real.log U) ((5 / 4) * w) ((19 / 10) * w) ℓ₀) := h
    _ ≤ Real.exp (9 * Real.log U + 5 * Real.log V + 16) := Real.exp_le_exp.mpr hcota
    _ = Real.exp 16 * U ^ 9 * V ^ 5 := hexp

/-- λ(y) = (log y)^{2/3}·(log log y)^{1/3}. -/
noncomputable def lamVK (y : ℝ) : ℝ := (Real.log y) ^ (2 / 3 : ℝ) * (Real.log (Real.log y)) ^ (1 / 3 : ℝ)

theorem lamVK_mono {y₁ y₂ : ℝ} (h1 : Real.exp 1 ≤ y₁) (h12 : y₁ ≤ y₂) : lamVK y₁ ≤ lamVK y₂ := by
  unfold lamVK
  have hy1 : 0 < y₁ := lt_of_lt_of_le (Real.exp_pos 1) h1
  have hl1 : 1 ≤ Real.log y₁ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h1
  have hl12 : Real.log y₁ ≤ Real.log y₂ := Real.log_le_log hy1 h12
  have hll1 : 0 ≤ Real.log (Real.log y₁) := Real.log_nonneg hl1
  have hll12 : Real.log (Real.log y₁) ≤ Real.log (Real.log y₂) := Real.log_le_log (by linarith) hl12
  apply mul_le_mul (Real.rpow_le_rpow (by linarith) hl12 (by norm_num))
    (Real.rpow_le_rpow hll1 hll12 (by norm_num)) (Real.rpow_nonneg hll1 _)
    (Real.rpow_nonneg (by linarith) _)

theorem lamVK_pos {y : ℝ} (h : Real.exp (Real.exp 1) < y) : 0 < lamVK y := by
  unfold lamVK
  have hy : 0 < y := lt_trans (Real.exp_pos _) h
  have hl : Real.exp 1 < Real.log y := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) h
  have hl0 : 0 < Real.log y := lt_trans (Real.exp_pos 1) hl
  have hll : 1 < Real.log (Real.log y) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hl
  exact mul_pos (Real.rpow_pos_of_pos hl0 _) (Real.rpow_pos_of_pos (by linarith) _)

/-- λ(y + 4) ≤ 2·λ(y) para y ≥ 16. -/
theorem lamVK_desloc {y : ℝ} (hy : 16 ≤ y) : lamVK (y + 4) ≤ 2 * lamVK y := by
  unfold lamVK
  have hy0 : 0 < y := by linarith
  have hl2 : 2 ≤ Real.log y := by
    have h : Real.exp 2 ≤ 16 := by
      have he := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hA : Real.log (y + 4) ≤ 2 * Real.log y := by
    have hsq : y + 4 ≤ y ^ 2 := by nlinarith
    calc Real.log (y + 4) ≤ Real.log (y ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  have hl0 : 0 < Real.log y := by linarith
  have hll0 : Real.log 2 ≤ Real.log (Real.log y) := Real.log_le_log (by norm_num) hl2
  have hl4pos : 0 < Real.log (y + 4) := Real.log_pos (by linarith)
  have hB : Real.log (Real.log (y + 4)) ≤ 2 * Real.log (Real.log y) := by
    calc Real.log (Real.log (y + 4)) ≤ Real.log (2 * Real.log y) := Real.log_le_log hl4pos hA
      _ = Real.log 2 + Real.log (Real.log y) := Real.log_mul (by norm_num) hl0.ne'
      _ ≤ 2 * Real.log (Real.log y) := by linarith
  have hll4 : 0 ≤ Real.log (Real.log (y + 4)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ Real.log y := by linarith
    linarith [Real.log_le_log hy0 (show y ≤ y + 4 by linarith)])
  have h1 : (Real.log (y + 4)) ^ (2 / 3 : ℝ) ≤ (2 * Real.log y) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hl4pos.le hA (by norm_num)
  have h2 : (Real.log (Real.log (y + 4))) ^ (1 / 3 : ℝ) ≤ (2 * Real.log (Real.log y)) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hll4 hB (by norm_num)
  have hll0' : 0 ≤ Real.log (Real.log y) := le_trans (Real.log_nonneg (by norm_num)) hll0
  have e1 : (2 * Real.log y) ^ (2 / 3 : ℝ) = 2 ^ (2 / 3 : ℝ) * (Real.log y) ^ (2 / 3 : ℝ) :=
    Real.mul_rpow (by norm_num) hl0.le
  have e2 : (2 * Real.log (Real.log y)) ^ (1 / 3 : ℝ) =
      2 ^ (1 / 3 : ℝ) * (Real.log (Real.log y)) ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hll0'
  have e3 : (2 : ℝ) ^ (2 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  calc (Real.log (y + 4)) ^ (2 / 3 : ℝ) * (Real.log (Real.log (y + 4))) ^ (1 / 3 : ℝ)
      ≤ (2 * Real.log y) ^ (2 / 3 : ℝ) * (2 * Real.log (Real.log y)) ^ (1 / 3 : ℝ) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hll4 _) (Real.rpow_nonneg (by positivity) _)
    _ = (2 ^ (2 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ)) *
          ((Real.log y) ^ (2 / 3 : ℝ) * (Real.log (Real.log y)) ^ (1 / 3 : ℝ)) := by
        rw [e1, e2]; ring
    _ = 2 * ((Real.log y) ^ (2 / 3 : ℝ) * (Real.log (Real.log y)) ^ (1 / 3 : ℝ)) := by rw [e3]

end H1Lichtman

#print axioms H1Lichtman.inv_disco
#print axioms H1Lichtman.lamVK_mono
#print axioms H1Lichtman.lamVK_desloc
