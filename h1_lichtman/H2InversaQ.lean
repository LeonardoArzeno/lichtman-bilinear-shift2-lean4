/-
# Etapa 2.3: 1/L(s, χ) na região de Vinogradov–Korobov, χ ≠ 1, alturas grandes   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). Para cada χ ≠ 1 mod q
  pequeno diante da altura, junta a região livre de zeros (`regiao_q`, H2RegiaoQ), a cota de Richert
  (`richert_q_alto`, H2Bolas) e Borel–Carathéodory num disco (`inv_disco`, H2Disco).

DEFINIÇÕES
  * nenhuma nova (usa `lamVK`, H2Disco).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `exp_exp_um_lt_16`, `pot_expo_log` (y^{a/log y} = e^a), `lamVK_le_log` (λ(y) ≤ log y),
    `w_pot_le` ((A₁/λ(y))^{3/2} ≤ A₁^{3/2}/log y quando log log y ≥ 1) : contas auxiliares.
  * `inversa_q` : para B' > 0 há c > 0 e T₃ ≥ 16 tais que, para χ ≠ 1 mod q, |Im s| ≥ T₃,
        q ≤ (log |Im s|)^{B'} e 1 − c/λ(|Im s|) ≤ Re s ≤ 2: L(s, χ) ≠ 0 e
        |1/L(s, χ)| ≤ (log |Im s|)^{15}.
        Escolhas: w = A₁/λ(|t| + 4), disco de centro 1 + w + it e raio 2w,
        U = C₁ e^{B₁ A₁^{3/2}} log(|t| + 4) + 2 (o expoente de Richert fica ≤ B₁A₁^{3/2}/log(|t|+4)),
        V = 1 + 1/w; para Re s ≥ 1 + w, |1/L| ≤ 1 + 1/(Re s − 1) (PaperLib).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas. Usa `DirichletCharacter.inv_norm_LFunction_le` (PaperLib).
-/
import H2Disco
import Mathlib.Tactic

open Complex Filter Topology Metric
open scoped Real

namespace H1Lichtman

theorem exp_exp_um_lt_16 : Real.exp (Real.exp 1) < 16 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp (Real.exp 1) < Real.exp 2.7182818286 := Real.exp_lt_exp.mpr h1
  have h3 : Real.exp 2.7182818286 < 16 := by
    -- e^3 ≈ 20,09 > 16: usamos uma cota melhor, e^{2,72} < 16
    have h5 : Real.exp 2.7182818286 < 16 := by
      have hlog : Real.log 16 > 2.7182818286 := by
        have h16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        rw [h16]
        have := Real.log_two_gt_d9
        linarith
      calc Real.exp 2.7182818286 < Real.exp (Real.log 16) := Real.exp_lt_exp.mpr hlog
        _ = 16 := Real.exp_log (by norm_num)
    exact h5
  linarith

/-- `y^{a / log y} = e^a` para y > 1. -/
theorem pot_expo_log {y a : ℝ} (hy : 1 < y) : y ^ (a / Real.log y) = Real.exp a := by
  have hy0 : 0 < y := by linarith
  have hl : Real.log y ≠ 0 := (Real.log_pos hy).ne'
  rw [Real.rpow_def_of_pos hy0]
  congr 1
  field_simp

/-- `λ(y) ≤ log y` para `y ≥ e`. -/
theorem lamVK_le_log {y : ℝ} (hy : Real.exp 1 ≤ y) : lamVK y ≤ Real.log y := by
  unfold lamVK
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hl1 : 1 ≤ Real.log y := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hy
  have hl0 : 0 < Real.log y := by linarith
  have hll : Real.log (Real.log y) ≤ Real.log y := by
    have := Real.log_le_sub_one_of_pos hl0; linarith
  have hll0 : 0 ≤ Real.log (Real.log y) := Real.log_nonneg hl1
  calc (Real.log y) ^ (2 / 3 : ℝ) * (Real.log (Real.log y)) ^ (1 / 3 : ℝ)
      ≤ (Real.log y) ^ (2 / 3 : ℝ) * (Real.log y) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hll0 hll (by norm_num)) (Real.rpow_nonneg hl0.le _)
    _ = Real.log y := by rw [← Real.rpow_add hl0]; norm_num

/-- `(A₁/λ(y))^{3/2} ≤ A₁^{3/2}/log y` quando `log log y ≥ 1`. -/
theorem w_pot_le {y A₁ : ℝ} (hA₁ : 0 < A₁) (hll : 1 ≤ Real.log (Real.log y)) (hl : 0 < Real.log y) :
    (A₁ / lamVK y) ^ (3 / 2 : ℝ) ≤ A₁ ^ (3 / 2 : ℝ) / Real.log y := by
  have hll0 : 0 < Real.log (Real.log y) := by linarith
  have hlam : 0 < lamVK y := by unfold lamVK; positivity
  have h1 : (lamVK y) ^ (3 / 2 : ℝ) = Real.log y * (Real.log (Real.log y)) ^ (1 / 2 : ℝ) := by
    unfold lamVK
    rw [Real.mul_rpow (Real.rpow_nonneg hl.le _) (Real.rpow_nonneg hll0.le _),
      ← Real.rpow_mul hl.le, ← Real.rpow_mul hll0.le]
    norm_num
  have h2 : Real.log y ≤ (lamVK y) ^ (3 / 2 : ℝ) := by
    rw [h1]
    have : (1 : ℝ) ≤ (Real.log (Real.log y)) ^ (1 / 2 : ℝ) := Real.one_le_rpow hll (by norm_num)
    nlinarith
  rw [Real.div_rpow hA₁.le hlam.le]
  apply div_le_div_of_nonneg_left (Real.rpow_nonneg hA₁.le _) hl h2

set_option maxHeartbeats 2000000 in
/-- **1/L(s, χ) na região de Vinogradov–Korobov, χ ≠ 1, alturas grandes**: para B' > 0 há c > 0 e
T₃ ≥ 16 tais que, para χ ≠ 1 mod q, |Im s| ≥ T₃, q ≤ (log |Im s|)^{B'} e
1 − c/λ(|Im s|) ≤ Re s ≤ 2: L(s, χ) ≠ 0 e |1/L(s, χ)| ≤ (log |Im s|)^{15}. -/
theorem inversa_q {B' : ℝ} (hB' : 0 < B') :
    ∃ c T₃ : ℝ, 0 < c ∧ 16 ≤ T₃ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ,
        T₃ ≤ |s.im| → (q : ℝ) ≤ (Real.log |s.im|) ^ B' →
        1 - c / lamVK |s.im| ≤ s.re → s.re ≤ 2 →
        χ.LFunction s ≠ 0 ∧ ‖(χ.LFunction s)⁻¹‖ ≤ (Real.log |s.im|) ^ (15 : ℝ) := by
  obtain ⟨A₁, T₂, hA₁, hT₂, hreg⟩ := regiao_q (B' := B' + 1) (by linarith)
  obtain ⟨B₁, C₁, H₀, hB₁, hC₁, hH₀, hrich⟩ := richert_q_alto (B' := B' + 1) (by linarith)
  set KU : ℝ := 2 * C₁ * Real.exp (B₁ * A₁ ^ (3 / 2 : ℝ)) + 2 with hKU
  set KV : ℝ := 1 + 2 / A₁ with hKV
  have hKU0 : 0 < KU := by positivity
  have hKV0 : 1 ≤ KV := by rw [hKV]; have : 0 ≤ 2 / A₁ := by positivity
                           linarith
  -- condições eventuais em T
  have hevT : ∀ᶠ T : ℝ in atTop, max (T₂ + 2) (H₀ + 2) ≤ T ∧ 1 ≤ Real.log (T - 1) ∧
      (Real.log T) ^ B' ≤ (Real.log (T - 1)) ^ (B' + 1) ∧ (Real.log T) ^ B' ≤ T ∧
      Real.exp (Real.exp 1) ≤ T - 1 ∧ 2 ≤ Real.log T ∧
      Real.exp 16 * KU ^ 9 * KV ^ 5 ≤ Real.log T ∧ 2 * A₁ ≤ Real.log T ∧ 8 * A₁ ≤ lamVK T := by
    have hb := pot_le_exp (α := 1) (b := 1) one_pos one_pos 1 B'
    have hlogm : Tendsto (fun T : ℝ ↦ Real.log (T - 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    have hlam : Tendsto lamVK atTop atTop := by
      unfold lamVK
      have h1 : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (2 / 3 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
      have h2 : ∀ᶠ T : ℝ in atTop, 1 ≤ (Real.log (Real.log T)) ^ (1 / 3 : ℝ) := by
        filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
          with T hT
        exact Real.one_le_rpow hT (by norm_num)
      refine tendsto_atTop_mono' atTop ?_ h1
      filter_upwards [h2, Real.tendsto_log_atTop.eventually_ge_atTop 0] with T hT hT0
      have := Real.rpow_nonneg hT0 (2 / 3 : ℝ)
      nlinarith
    filter_upwards [eventually_ge_atTop (max (T₂ + 2) (H₀ + 2)),
      hlogm.eventually_ge_atTop (2 ^ (B' + 1)), hlogm.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually hb,
      (tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually_ge_atTop (Real.exp (Real.exp 1)),
      Real.tendsto_log_atTop.eventually_ge_atTop (max (max 2 (Real.exp 16 * KU ^ 9 * KV ^ 5)) (2 * A₁)),
      hlam.eventually_ge_atTop (8 * A₁), eventually_ge_atTop (3 : ℝ)] with
      T h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨h1, h3, ?_, ?_, h5, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h6,
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h6, le_trans (le_max_right _ _) h6, h7⟩
    · have hT1 : 1 ≤ T - 1 := by linarith
      have hlT : Real.log T ≤ 2 * Real.log (T - 1) := by
        have hsq : T ≤ (T - 1) ^ 2 := by nlinarith [h8]
        calc Real.log T ≤ Real.log ((T - 1) ^ 2) := Real.log_le_log (by linarith) hsq
          _ = 2 * Real.log (T - 1) := by rw [Real.log_pow]; norm_num
      have hl0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      have hlm : 0 < Real.log (T - 1) := by linarith
      calc (Real.log T) ^ B' ≤ (2 * Real.log (T - 1)) ^ B' := Real.rpow_le_rpow hl0 hlT hB'.le
        _ = 2 ^ B' * (Real.log (T - 1)) ^ B' := Real.mul_rpow (by norm_num) hlm.le
        _ ≤ Real.log (T - 1) * (Real.log (T - 1)) ^ B' := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlm.le _)
            have : (2 : ℝ) ^ B' ≤ 2 ^ (B' + 1) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            linarith
        _ = (Real.log (T - 1)) ^ (B' + 1) := by rw [Real.rpow_add hlm, Real.rpow_one]; ring
    · rw [one_mul, Real.rpow_one, one_mul, Real.exp_log (by linarith)] at h4
      exact h4
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hevT
  refine ⟨A₁ / 8, max T₁ 16, by positivity, le_max_right _ _, ?_⟩
  intro q _ χ hχ s hsT hqs hre_lo hre_hi
  set t : ℝ := s.im with ht_def
  set T : ℝ := |t| with hT_def
  obtain ⟨hTbig, hlog1, hqpow, hlogT, hTee, hL2, hLbig, hLA, hlamA⟩ := hT₁ T (le_trans (le_max_left _ _) hsT)
  have hT₂T : T₂ + 2 ≤ T := le_trans (le_max_left _ _) hTbig
  have hH₀T : H₀ + 2 ≤ T := le_trans (le_max_right _ _) hTbig
  have hT16 : 16 ≤ T := le_trans (le_max_right _ _) hsT
  have hTpos : 0 < T := by linarith
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqT : (q : ℝ) ≤ T := hqs.trans hlogT
  have hq1' : (q : ℝ) ≤ (Real.log (T - 1)) ^ (B' + 1) := hqs.trans hqpow
  -- w e o centro
  have he16 := exp_exp_um_lt_16
  have hT4e : Real.exp (Real.exp 1) < T + 4 := by linarith
  have hlam4 : 0 < lamVK (T + 4) := lamVK_pos hT4e
  set w : ℝ := A₁ / lamVK (T + 4) with hw_def
  have hw0 : 0 < w := by positivity
  have hlamT : 0 < lamVK T := lamVK_pos (by linarith)
  have hlam_le : lamVK (T + 4) ≤ 2 * lamVK T := lamVK_desloc hT16
  have hw_small : w ≤ 1 / 8 := by
    rw [hw_def, div_le_iff₀ hlam4]
    have : lamVK T ≤ lamVK (T + 4) := lamVK_mono (by linarith [Real.exp_one_lt_d9]) (by linarith)
    linarith
  -- a região: c/λ(T) ≤ w/4
  have hcw : A₁ / 8 / lamVK T ≤ w / 4 := by
    rw [hw_def, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hre_w : 1 - w / 4 ≤ s.re := by linarith
  -- L(s) ≠ 0 pela região
  have hreg_pt : ∀ z : ℂ, T - 1 ≤ |z.im| → |z.im| ≤ T + 1 → 1 - w < z.re →
      χ.LFunction z ≠ 0 := by
    intro z hz1 hz2 hz3
    have hzT₂ : T₂ ≤ |z.im| := by linarith
    have hqz : (q : ℝ) ≤ (Real.log |z.im|) ^ (B' + 1) := by
      have h1 : Real.log (T - 1) ≤ Real.log |z.im| := Real.log_le_log (by linarith) hz1
      exact hq1'.trans (Real.rpow_le_rpow (by linarith) h1 (by linarith))
    apply hreg q χ hχ z hzT₂ hqz
    have hmono : lamVK (|z.im| + 3) ≤ lamVK (T + 4) :=
      lamVK_mono (by linarith [Real.exp_one_lt_d9, abs_nonneg z.im]) (by linarith)
    have hlz : 0 < lamVK (|z.im| + 3) := lamVK_pos (by linarith)
    have : w ≤ A₁ / lamVK (|z.im| + 3) := by
      rw [hw_def]; exact div_le_div_of_nonneg_left hA₁.le hlz hmono
    show 1 - A₁ / ((Real.log (|z.im| + 3)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (|z.im| + 3))) ^ (1 / 3 : ℝ)) < z.re
    have e : (Real.log (|z.im| + 3)) ^ (2 / 3 : ℝ) * (Real.log (Real.log (|z.im| + 3))) ^ (1 / 3 : ℝ) =
        lamVK (|z.im| + 3) := rfl
    rw [e]
    linarith
  have hLs : χ.LFunction s ≠ 0 := hreg_pt s (by linarith) (by linarith) (by linarith)
  refine ⟨hLs, ?_⟩
  -- as constantes U, V
  have hlogT4 : Real.log (T + 4) ≤ 2 * Real.log T := by
    have hsq : T + 4 ≤ T ^ 2 := by nlinarith
    calc Real.log (T + 4) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  have hlogT0 : 0 < Real.log T := by linarith
  have hlog40 : 0 < Real.log (T + 4) := Real.log_pos (by linarith)
  set U : ℝ := C₁ * Real.exp (B₁ * A₁ ^ (3 / 2 : ℝ)) * Real.log (T + 4) + 2 with hU_def
  set V : ℝ := 1 + 1 / w with hV_def
  have hU1 : 1 < U := by
    have : 0 ≤ C₁ * Real.exp (B₁ * A₁ ^ (3 / 2 : ℝ)) * Real.log (T + 4) := by positivity
    linarith
  have hV1 : 1 ≤ V := by have : 0 ≤ 1 / w := by positivity
                         linarith
  have hUle : U ≤ KU * Real.log T := by
    rw [hU_def, hKU]
    have h1 : C₁ * Real.exp (B₁ * A₁ ^ (3 / 2 : ℝ)) * Real.log (T + 4) ≤
        C₁ * Real.exp (B₁ * A₁ ^ (3 / 2 : ℝ)) * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_left hlogT4 (by positivity)
    nlinarith
  have hVle : V ≤ KV * Real.log T := by
    rw [hV_def, hKV, hw_def, one_div_div]
    have h1 : lamVK (T + 4) ≤ Real.log (T + 4) :=
      lamVK_le_log (by linarith [Real.exp_one_lt_d9])
    have h2 : lamVK (T + 4) / A₁ ≤ 2 / A₁ * Real.log T := by
      rw [div_le_iff₀ hA₁]
      have : 2 / A₁ * Real.log T * A₁ = 2 * Real.log T := by field_simp
      rw [this]; linarith
    nlinarith
  -- caso Re s ≥ 1 + w
  by_cases hbig : 1 + w ≤ s.re
  · have hinv := DirichletCharacter.inv_norm_LFunction_le χ (s := s) (by linarith)
    have h1 : 1 + 1 / (s.re - 1) ≤ V := by
      rw [hV_def]
      have : 1 / (s.re - 1) ≤ 1 / w := one_div_le_one_div_of_le hw0 (by linarith)
      linarith
    have hfin : V ≤ (Real.log T) ^ (15 : ℝ) := by
      have hL1 : 1 ≤ Real.log T := by linarith
      calc V ≤ KV * Real.log T := hVle
        _ ≤ Real.log T * Real.log T := by
            apply mul_le_mul_of_nonneg_right _ hlogT0.le
            have : KV ≤ Real.exp 16 * KU ^ 9 * KV ^ 5 := by
              have hKV5 : KV ≤ KV ^ 5 := le_self_pow₀ hKV0 (by norm_num)
              have hKU9 : 1 ≤ KU ^ 9 ∨ True := Or.inr trivial
              have h16 : (1 : ℝ) ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
              have hKUge : (1 : ℝ) ≤ KU ^ 9 := by
                apply one_le_pow₀
                rw [hKU]; have : 0 ≤ 2 * C₁ * Real.exp (B₁ * A₁ ^ (3 / 2 : ℝ)) := by positivity
                linarith
              calc KV ≤ KV ^ 5 := hKV5
                _ = 1 * 1 * KV ^ 5 := by ring
                _ ≤ Real.exp 16 * KU ^ 9 * KV ^ 5 := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact mul_le_mul h16 hKUge (by norm_num) (by positivity)
            linarith
        _ = (Real.log T) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
        _ ≤ (Real.log T) ^ (15 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  push Not at hbig
  -- o disco
  set c₀ : ℂ := ((1 + w : ℝ) : ℂ) + (t : ℂ) * I with hc₀
  have hball : ∀ z ∈ ball c₀ (2 * w), T - 1 ≤ |z.im| ∧ |z.im| ≤ T + 1 ∧ 1 - w < z.re ∧
      z.re < 1 + 3 * w := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hre := Complex.abs_re_le_norm (z - c₀)
    have him := Complex.abs_im_le_norm (z - c₀)
    simp only [hc₀, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, add_im, mul_im, zero_add] at hre him
    have hre' := abs_lt.mp (lt_of_le_of_lt hre hz)
    have him' := abs_lt.mp (lt_of_le_of_lt him hz)
    have hzt : |z.im - t| < 1 := by rw [abs_lt]; constructor <;> linarith
    refine ⟨?_, ?_, by linarith, by linarith⟩
    · have := abs_sub_abs_le_abs_sub t z.im
      rw [abs_sub_comm] at this
      linarith
    · have := abs_sub_abs_le_abs_sub z.im t
      linarith
  have hdiff : DifferentiableOn ℂ χ.LFunction (ball c₀ (2 * w)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hne0 : ∀ z ∈ ball c₀ (2 * w), χ.LFunction z ≠ 0 := by
    intro z hz
    obtain ⟨h1, h2, h3, _⟩ := hball z hz
    exact hreg_pt z h1 h2 h3
  have hUb : ∀ z ∈ ball c₀ (2 * w), ‖χ.LFunction z‖ ≤ U := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hball z hz
    have hz78 : 7 / 8 ≤ z.re := by linarith
    have hz2 : z.re ≤ 2 := by linarith
    have hzH₀ : H₀ ≤ |z.im| := by linarith
    have hqz : (q : ℝ) ≤ (Real.log |z.im|) ^ (B' + 1) := by
      have hl : Real.log (T - 1) ≤ Real.log |z.im| := Real.log_le_log (by linarith) h1
      exact hq1'.trans (Real.rpow_le_rpow (by linarith) hl (by linarith))
    have hb := hrich q χ hχ z hz78 hz2 hzH₀ hqz
    set Hz : ℝ := max (q : ℝ) (|z.im| + 3)
    have hHz1 : 1 < Hz := lt_of_lt_of_le (by linarith [abs_nonneg z.im]) (le_max_right _ _)
    have hHz_le : Hz ≤ T + 4 := max_le (by linarith) (by linarith)
    have hmax : max 0 (1 - z.re) ≤ w := max_le hw0.le (by linarith)
    have hexp : B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ) ≤ B₁ * A₁ ^ (3 / 2 : ℝ) / Real.log (T + 4) := by
      have hll : 1 ≤ Real.log (Real.log (T + 4)) := by
        have h1' : Real.exp 1 ≤ Real.log (T + 4) := by
          rw [← Real.log_exp (Real.exp 1)]
          exact Real.log_le_log (Real.exp_pos _) (by linarith)
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) h1'
      have hw32 := w_pot_le (y := T + 4) hA₁ hll hlog40
      have h1' : (max 0 (1 - z.re)) ^ (3 / 2 : ℝ) ≤ w ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (le_max_left _ _) hmax (by norm_num)
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hB₁.le
      rw [hw_def] at h1'
      exact h1'.trans hw32
    have hpow : Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) ≤ Real.exp (B₁ * A₁ ^ (3 / 2 : ℝ)) := by
      calc Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ))
          ≤ (T + 4) ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) :=
            Real.rpow_le_rpow (by linarith) hHz_le (by positivity)
        _ ≤ (T + 4) ^ (B₁ * A₁ ^ (3 / 2 : ℝ) / Real.log (T + 4)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        _ = Real.exp (B₁ * A₁ ^ (3 / 2 : ℝ)) := pot_expo_log (by linarith)
    have hlogHz : Real.log Hz ≤ Real.log (T + 4) := Real.log_le_log (by linarith) hHz_le
    have hlogHz0 : 0 ≤ Real.log Hz := Real.log_nonneg hHz1.le
    calc ‖χ.LFunction z‖ ≤ C₁ * Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz := hb
      _ ≤ C₁ * Real.exp (B₁ * A₁ ^ (3 / 2 : ℝ)) * Real.log (T + 4) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₁.le) hlogHz hlogHz0 (by positivity)
      _ ≤ U := by rw [hU_def]; linarith
  have hc₀re : c₀.re = 1 + w := by simp [hc₀]
  have hVc : ‖(χ.LFunction c₀)⁻¹‖ ≤ V := by
    have := DirichletCharacter.inv_norm_LFunction_le χ (s := c₀) (by rw [hc₀re]; linarith)
    rw [hc₀re, show 1 + w - 1 = w by ring] at this
    exact this
  have hs_c : ‖s - c₀‖ ≤ (5 / 4) * w := by
    have e : s - c₀ = ((s.re - (1 + w) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hc₀, ht_def]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hdisco := inv_disco hw0 hU1 hV1 hdiff hne0 hUb hVc hs_c
  -- e^{16} U⁹ V⁵ ≤ (log T)^{15}
  have hfin : Real.exp 16 * U ^ 9 * V ^ 5 ≤ (Real.log T) ^ (15 : ℝ) := by
    have hL1 : 1 ≤ Real.log T := by linarith
    have hU0 : 0 ≤ U := by linarith
    have hV0 : 0 ≤ V := by linarith
    have h1 : U ^ 9 ≤ (KU * Real.log T) ^ 9 := pow_le_pow_left₀ hU0 hUle 9
    have h2 : V ^ 5 ≤ (KV * Real.log T) ^ 5 := pow_le_pow_left₀ hV0 hVle 5
    have h3 : Real.exp 16 * U ^ 9 * V ^ 5 ≤
        Real.exp 16 * (KU * Real.log T) ^ 9 * (KV * Real.log T) ^ 5 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
    have h4 : Real.exp 16 * (KU * Real.log T) ^ 9 * (KV * Real.log T) ^ 5 =
        (Real.exp 16 * KU ^ 9 * KV ^ 5) * (Real.log T) ^ 14 := by ring
    have h5 : (Real.exp 16 * KU ^ 9 * KV ^ 5) * (Real.log T) ^ 14 ≤ Real.log T * (Real.log T) ^ 14 :=
      mul_le_mul_of_nonneg_right hLbig (by positivity)
    have h6 : Real.log T * (Real.log T) ^ 14 = (Real.log T) ^ (15 : ℝ) := by
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    calc Real.exp 16 * U ^ 9 * V ^ 5
        ≤ Real.exp 16 * (KU * Real.log T) ^ 9 * (KV * Real.log T) ^ 5 := h3
      _ = (Real.exp 16 * KU ^ 9 * KV ^ 5) * (Real.log T) ^ 14 := h4
      _ ≤ Real.log T * (Real.log T) ^ 14 := h5
      _ = (Real.log T) ^ (15 : ℝ) := h6
  exact hdisco.trans hfin

end H1Lichtman

#print axioms H1Lichtman.exp_exp_um_lt_16
#print axioms H1Lichtman.pot_expo_log
#print axioms H1Lichtman.lamVK_le_log
#print axioms H1Lichtman.w_pot_le
#print axioms H1Lichtman.inversa_q
