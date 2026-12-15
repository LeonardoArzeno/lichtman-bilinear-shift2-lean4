/-
# Etapa 2: a cadeia dos gêmeos sem a GRH   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). Prova a hipótese
  `RegiaoVKAlta` (H2Grandes): o caso q = 1 (ζ) pela região de Vinogradov–Korobov de ζ da PaperLib,
  e o caso q ≥ 2 por `inversa_q` (H2InversaQ). Com isso a GRH sai da cadeia.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `inversa_zeta`      : há c > 0 e T₄ ≥ 16 tais que, para |Im s| ≥ T₄ e 1 − c/λ(|Im s|) ≤ Re s ≤ 2:
                          ζ(s) ≠ 0 e |1/ζ(s)| ≤ (log |Im s|)^{15}.
  * `regiao_vk_alta`    : `RegiaoVKAlta` (com A = 15).
  * `bilinear_de_A1`    : se 0 < α < β < 1/2, β < ζ < 1, 2/3 < ζ e vale o Lema A.1 de LWW com
                          constante C₁ ≥ 0, então `BilinearLichtman α β ζ` (H1).
  * `gemeos_de_A1`      : se 0 < c < 1/6, vale a EH longa com expoente c (`EHLonga c`), o Lema A.1 de
                          LWW e BV para μ (`BVMoebius`), então para todo M existe primo p ≥ M com
                          p + 2 primo.
  * `assintotica_de_A1` : sob as mesmas hipóteses, Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖·N + o(N).

HIPÓTESES (não provadas aqui)
  * `LemaA1 C₁` (H13LemaA1), `EHLonga c` (eh_longa), `BVMoebius` (cota_vazamento).

DE ONDE VÊM AS HIPÓTESES
  * Lema A.1: Lü–Wang–Wu, arXiv:2610.20242, Apêndice A (preprint, não arbitrado; prova não
    formalizada aqui); EH longa: conjectura (teorema dos mostradores sob a EH longa);
    BV para μ: Bombieri–Vinogradov para a função de Möbius com peso τ₄ (Lichtman, Lema 5.4, de
    Murty–Vatwani; prova não formalizada aqui).
  * A região de Vinogradov–Korobov e o teorema de Siegel vêm da PaperLib (google-deepmind/
    formal-papers, commit 73c76b4), compilados aqui; ver H2Pequenas, H2Richert, H2Blocos,
    H2ZeroFreeQ, H2Bolas, H2RegiaoQ, H2Disco, H2InversaQ.
-/
import H2InversaQ
import H2VK
import Mathlib.Tactic

open Complex Filter Topology Metric
open scoped Real

namespace H1Lichtman

set_option maxHeartbeats 2000000 in
/-- **1/ζ(s) na região de Vinogradov–Korobov, alturas grandes**: há c > 0 e T₄ ≥ 16 tais que,
para |Im s| ≥ T₄ e 1 − c/λ(|Im s|) ≤ Re s ≤ 2: ζ(s) ≠ 0 e |1/ζ(s)| ≤ (log |Im s|)^{15}. -/
theorem inversa_zeta :
    ∃ c T₄ : ℝ, 0 < c ∧ 16 ≤ T₄ ∧
      ∀ s : ℂ, T₄ ≤ |s.im| → 1 - c / lamVK |s.im| ≤ s.re → s.re ≤ 2 →
        riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ (Real.log |s.im|) ^ (15 : ℝ) := by
  obtain ⟨A₁, hA₁, hzf⟩ := RiemannZeta.exists_korobov_vinogradov_zero_free_region
  obtain ⟨B₁, hB₁, C₁, hC₁, hrich⟩ := RiemannZeta.exists_norm_riemannZeta_le_richert
  obtain ⟨B', hB'def⟩ : ∃ B' : ℝ, B' = 1 := ⟨1, rfl⟩
  have hB' : (0 : ℝ) < B' := by rw [hB'def]; exact one_pos
  obtain ⟨T₂, hT₂def⟩ : ∃ T₂ : ℝ, T₂ = 16 := ⟨16, rfl⟩
  have hT₂ : (16 : ℝ) ≤ T₂ := by rw [hT₂def]
  obtain ⟨H₀, hH₀def⟩ : ∃ H₀ : ℝ, H₀ = 16 := ⟨16, rfl⟩
  have hH₀ : (16 : ℝ) ≤ H₀ := by rw [hH₀def]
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
  intro s hsT hre_lo hre_hi
  set t : ℝ := s.im with ht_def
  set T : ℝ := |t| with hT_def
  obtain ⟨hTbig, hlog1, hqpow, hlogT, hTee, hL2, hLbig, hLA, hlamA⟩ := hT₁ T (le_trans (le_max_left _ _) hsT)
  have hT₂T : T₂ + 2 ≤ T := le_trans (le_max_left _ _) hTbig
  have hH₀T : H₀ + 2 ≤ T := le_trans (le_max_right _ _) hTbig
  have hT16 : 16 ≤ T := le_trans (le_max_right _ _) hsT
  have hTpos : 0 < T := by linarith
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
      riemannZeta z ≠ 0 := by
    intro z hz1 hz2 hz3
    have hz3' : 3 ≤ |z.im| := by linarith
    have hmax : max |z.im| 3 = |z.im| := max_eq_left hz3'
    apply hzf z
    show 1 - A₁ / ((Real.log (max |z.im| 3)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (max |z.im| 3))) ^ (1 / 3 : ℝ)) ≤ z.re
    rw [hmax]
    have hmono : lamVK |z.im| ≤ lamVK (T + 4) :=
      lamVK_mono (by linarith [Real.exp_one_lt_d9]) (by linarith)
    have hlz : 0 < lamVK |z.im| := lamVK_pos (by linarith)
    have : w ≤ A₁ / lamVK |z.im| := by
      rw [hw_def]; exact div_le_div_of_nonneg_left hA₁.le hlz hmono
    have e : (Real.log |z.im|) ^ (2 / 3 : ℝ) * (Real.log (Real.log |z.im|)) ^ (1 / 3 : ℝ) =
        lamVK |z.im| := rfl
    rw [e]
    linarith
  have hLs : riemannZeta s ≠ 0 := hreg_pt s (by linarith) (by linarith) (by linarith)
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
  · have hinv := DirichletCharacter.inv_norm_riemannZeta_le (s := s) (by linarith)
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
  have hdiff : DifferentiableOn ℂ riemannZeta (ball c₀ (2 * w)) := by
    intro z hz
    obtain ⟨h1, _, _, _⟩ := hball z hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [h, Complex.one_im, abs_zero] at h1
      linarith
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  have hne0 : ∀ z ∈ ball c₀ (2 * w), riemannZeta z ≠ 0 := by
    intro z hz
    obtain ⟨h1, h2, h3, _⟩ := hball z hz
    exact hreg_pt z h1 h2 h3
  have hUb : ∀ z ∈ ball c₀ (2 * w), ‖riemannZeta z‖ ≤ U := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hball z hz
    have hz78 : 7 / 8 ≤ z.re := by linarith
    have hz2 : z.re ≤ 2 := by linarith
    have hb := hrich z hz78 hz2 (by linarith)
    set Hz : ℝ := |z.im| + 3
    have hHz1 : 1 < Hz := by simp only [Hz]; linarith [abs_nonneg z.im]
    have hHz_le : Hz ≤ T + 4 := by simp only [Hz]; linarith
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
    calc ‖riemannZeta z‖ ≤ C₁ * Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz := hb
      _ ≤ C₁ * Real.exp (B₁ * A₁ ^ (3 / 2 : ℝ)) * Real.log (T + 4) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₁.le) hlogHz hlogHz0 (by positivity)
      _ ≤ U := by rw [hU_def]; linarith
  have hc₀re : c₀.re = 1 + w := by simp [hc₀]
  have hVc : ‖(riemannZeta c₀)⁻¹‖ ≤ V := by
    have := DirichletCharacter.inv_norm_riemannZeta_le (s := c₀) (by rw [hc₀re]; linarith)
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


/-- **A região de Vinogradov–Korobov com a cota de 1/L, provada**: `RegiaoVKAlta`. -/
theorem regiao_vk_alta : RegiaoVKAlta := by
  intro B hB
  obtain ⟨c₁, T₃, hc₁, hT₃, hq⟩ := inversa_q hB
  obtain ⟨c₂, T₄, hc₂, hT₄, hz⟩ := inversa_zeta
  refine ⟨min c₁ c₂, 15, max T₃ T₄, lt_min hc₁ hc₂, by norm_num, le_trans hT₃ (le_max_left _ _), ?_⟩
  intro q _ χ hχ s hsH hqs hre hre2
  have he16 := exp_exp_um_lt_16
  have hT : 16 ≤ |s.im| := le_trans (le_trans hT₃ (le_max_left _ _)) hsH
  have hlam : 0 < lamVK |s.im| := lamVK_pos (by linarith)
  have hre' : 1 - min c₁ c₂ / lamVK |s.im| ≤ s.re := hre
  have hreg : ∀ c' : ℝ, min c₁ c₂ ≤ c' → 1 - c' / lamVK |s.im| ≤ s.re := by
    intro c' hc'
    have : min c₁ c₂ / lamVK |s.im| ≤ c' / lamVK |s.im| :=
      div_le_div_of_nonneg_right hc' hlam.le
    linarith
  by_cases hq1 : q = 1
  · subst hq1
    have hχ1 : χ = 1 := DirichletCharacter.level_one χ
    subst hχ1
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact hz s (le_trans (le_max_right _ _) hsH) (hreg c₂ (min_le_right _ _)) hre2
  · exact hq q χ (ne_one_de_primitivo hχ hq1) s (le_trans (le_max_left _ _) hsH) hqs
      (hreg c₁ (min_le_left _ _)) hre2

/-! ## A cadeia sem a GRH -/

section Cadeia

open MostradoresEHLonga CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- **H1 a partir do Lema A.1 de Lü–Wang–Wu** (0 < α < β < 1/2, β < ζ < 1, 2/3 < ζ). -/
theorem bilinear_de_A1 {α β ζ : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1 / 2)
    (hβζ : β < ζ) (hζ : 2 / 3 < ζ) (hζ1 : ζ < 1) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) :
    BilinearLichtman α β ζ :=
  bilinear_de_VK_A1 hα hαβ hβ hβζ hζ hζ1 regiao_vk_alta hC₁ hA1

/-- **Gêmeos a partir da EH longa, do Lema A.1 de Lü–Wang–Wu e de BV para μ** (0 < c < 1/6). -/
theorem gemeos_de_A1 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) (hBV : BVMoebius) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  gemeos_de_VK_A1 hc hc6 hEH regiao_vk_alta hC₁ hA1 hBV

/-- **A assintótica de Hardy–Littlewood para Λ(n)Λ(n+2)** sob as mesmas hipóteses. -/
theorem assintotica_de_A1 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) (hBV : BVMoebius) (η' : ℝ) (hη' : 0 < η') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2) - SS * N| ≤ η' * N :=
  assintotica_de_VK_A1 hc hc6 hEH regiao_vk_alta hC₁ hA1 hBV η' hη'

end Cadeia

end H1Lichtman

#print axioms H1Lichtman.inversa_zeta
#print axioms H1Lichtman.regiao_vk_alta
#print axioms H1Lichtman.bilinear_de_A1
#print axioms H1Lichtman.gemeos_de_A1
#print axioms H1Lichtman.assintotica_de_A1
