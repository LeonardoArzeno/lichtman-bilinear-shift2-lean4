/-
# Etapa 2.3: a região livre de zeros de Vinogradov–Korobov para módulo q geral   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). Junta a cota de Richert
  para módulo geral (H2Richert, H2Blocos, H2Bolas) com o argumento 3-4-1 com Blaschke
  (H2ZeroFreeQ): L(s, χ) não se anula em Re s > 1 − A₁/((log H)^{2/3}(log log H)^{1/3}),
  H = |Im s| + 3, para |Im s| grande e módulo q ≤ (log |Im s|)^{B'}.

ORIGEM DO CÓDIGO
  A escolha dos parâmetros (R = c_r (log log H/log H)^{2/3}, η = c_η/((log H)^{2/3}(log log H)^{1/3}),
  M = (2C_R/η)(4H)^{B R^{3/2}} log(4H), c_r = B^{−2/3}, c_η = c_r/2000, A₁ = c_η/13) e as contas de
  log M seguem `exists_primitive_primePow_zero_free_nonreal_or_im_ge`
  (PaperLib/NumberTheory/LFunctions/DirichletZeroFree.lean, google-deepmind/formal-papers, commit
  73c76b4, licença Apache-2.0). A constante K₀ passa a depender de q pela soma Σ_{p | q} log p/(p − 1),
  controlada por `soma_fatores_le_log` e pela condição q ≤ (log |Im s|)^{B'}.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `soma_fatores_le_log` : Σ_{p | q} log p/(p − 1) ≤ log q (q ≥ 1).
  * `le_bola_const`       : x ≤ x (4H)^{B R^{3/2}} log(4H) (x, B, R ≥ 0, H ≥ 16).
  * `regiao_q`            : para B' > 0 há A₁ > 0 e T₂ ≥ 16 tais que, para todo χ ≠ 1 mod q, todo s
        com |Im s| ≥ T₂, q ≤ (log |Im s|)^{B'} e
        Re s > 1 − A₁/((log H)^{2/3}(log log H)^{1/3}), H = |Im s| + 3: L(s, χ) ≠ 0.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas. Usa da PaperLib, compilados aqui:
    `RiemannZeta.exists_norm_riemannZeta_le_richert` e
    `DirichletCharacter.exists_neg_re_logDeriv_zeta_real_le`.
-/
import H2Bolas
import Mathlib.Tactic

open Complex Filter Topology Metric Finset
open scoped Real

namespace H1Lichtman

/-- `Σ_{p | q} log p/(p − 1) ≤ log q`. -/
theorem soma_fatores_le_log {q : ℕ} (hq : 1 ≤ q) :
    ∑ p ∈ q.primeFactors, Real.log p / ((p : ℝ) - 1) ≤ Real.log q := by
  have h1 : ∀ p ∈ q.primeFactors, Real.log p / ((p : ℝ) - 1) ≤ Real.log p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_le_self (Real.log_nonneg (by linarith)) (by linarith)
  have hpos : ∀ p ∈ q.primeFactors, (0 : ℝ) < p := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have h2 : ∑ p ∈ q.primeFactors, Real.log p = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
    rw [Real.log_prod]
    intro p hp
    exact (hpos p hp).ne'
  have h3 : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
    have hd : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
    have := Nat.le_of_dvd (by omega) hd
    rw [← Nat.cast_prod]
    exact_mod_cast this
  have h4 : 0 < ∏ p ∈ q.primeFactors, (p : ℝ) := Finset.prod_pos hpos
  calc ∑ p ∈ q.primeFactors, Real.log p / ((p : ℝ) - 1)
      ≤ ∑ p ∈ q.primeFactors, Real.log p := Finset.sum_le_sum h1
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := h2
    _ ≤ Real.log q := Real.log_le_log h4 h3

theorem le_bola_const {x B H R : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (hH : 16 ≤ H) (hR : 0 ≤ R) :
    x ≤ x * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
  have hpow : (1 : ℝ) ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
  have hlog : (1 : ℝ) ≤ Real.log (4 * H) := by
    have h1 : Real.exp 1 ≤ 4 * H := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * H) := Real.log_le_log (Real.exp_pos 1) h1
  calc x ≤ x * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) := le_mul_of_one_le_right hx hpow
    _ ≤ x * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) :=
        le_mul_of_one_le_right (mul_nonneg hx (by linarith)) hlog

set_option maxHeartbeats 2000000 in
/-- **Região de Vinogradov–Korobov para módulo q geral em alturas grandes**: para B' > 0 há
A₁ > 0 e T₂ ≥ 16 tais que, para χ ≠ 1 mod q, |Im s| ≥ T₂, q ≤ (log |Im s|)^{B'} e
Re s > 1 − A₁/((log H)^{2/3}(log log H)^{1/3}), H = |Im s| + 3: L(s, χ) ≠ 0. -/
theorem regiao_q {B' : ℝ} (hB' : 0 < B') :
    ∃ A₁ T₂ : ℝ, 0 < A₁ ∧ 16 ≤ T₂ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ,
        T₂ ≤ |s.im| → (q : ℝ) ≤ (Real.log |s.im|) ^ B' →
        1 - A₁ / ((Real.log (|s.im| + 3)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (|s.im| + 3))) ^ (1 / 3 : ℝ)) < s.re →
        χ.LFunction s ≠ 0 := by
  obtain ⟨B₁, C₁, H₀, hB₁, hC₁, hH₀, hrich⟩ := richert_q_alto (B' := B' + 1) (by linarith)
  obtain ⟨B₂, hB₂, C₂, hC₂, hrichζ⟩ := RiemannZeta.exists_norm_riemannZeta_le_richert
  obtain ⟨C₀, hC₀1, hpole⟩ := DirichletCharacter.exists_neg_re_logDeriv_zeta_real_le
  set B : ℝ := max 1 (max B₁ B₂) with hBdef
  set C_R : ℝ := max 1 (max C₁ C₂) with hCRdef
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_ge1 : B₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_ge2 : B₂ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hCR1 : 1 ≤ C_R := le_max_left _ _
  have hCR_ge1 : C₁ ≤ C_R := (le_max_left _ _).trans (le_max_right _ _)
  have hCR_ge2 : C₂ ≤ C_R := (le_max_right _ _).trans (le_max_right _ _)
  set K₁ : ℝ := 3 * C₀ + 1 with hK₁
  set c_r : ℝ := B ^ (-(2 / 3 : ℝ)) with hc_r
  have hcr_pos : 0 < c_r := by positivity
  have hBcr : B * c_r ^ (3 / 2 : ℝ) = 1 := by
    rw [hc_r, ← Real.rpow_mul (by linarith), show -(2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
    exact mul_inv_cancel₀ (by linarith)
  set c_η : ℝ := c_r / 2000 with hc_η
  have hcη_pos : 0 < c_η := by positivity
  set A₁ : ℝ := c_η / 13 with hA₁
  have hA₁_pos : 0 < A₁ := by positivity
  -- condições eventuais em H
  have hL_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hLL_top : Tendsto (fun H : ℝ ↦ Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hratio0 : Tendsto (fun L : ℝ ↦ Real.log L / L) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
    rw [Real.rpow_one]
  have hR_small : ∀ᶠ H : ℝ in atTop,
      c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ) ≤ 1 / 16 := by
    have hpow0 : Tendsto (fun L : ℝ ↦ (Real.log L / L) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (2 / 3 : ℝ) (Or.inr (by norm_num))
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
        hc.tendsto.comp hratio0
    filter_upwards [(hpow0.comp hL_top).eventually (ge_mem_nhds (by positivity :
      (0 : ℝ) < 1 / (16 * c_r)))] with H hH
    have hH' : (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ) ≤ 1 / (16 * c_r) := hH
    calc c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ)
        ≤ c_r * (1 / (16 * c_r)) := mul_le_mul_of_nonneg_left hH' hcr_pos.le
      _ = 1 / 16 := by field_simp [hcr_pos.ne']
  -- K₁ + B'·LL ≤ 20·L^{2/3}·LL^{1/3}/c_r, eventualmente
  have hK_ev : ∀ᶠ H : ℝ in atTop,
      K₁ + B' * Real.log (Real.log H) ≤
        20 * ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / c_r) := by
    -- u = log H; LL = log u ≤ u^{1/3}·3 e LL ≥ 1
    have hu : ∀ᶠ u : ℝ in atTop, (K₁ + 3 * B') * c_r / 20 * u ^ (1 / 3 : ℝ) ≤ u ^ (2 / 3 : ℝ) := by
      have h := pot_le_exp (α := 1) (b := 1 / 3) one_pos (by norm_num) ((K₁ + 3 * B') * c_r / 20) 1
      -- usamos u ↦ log u e exp: preferimos uma estimativa direta
      have h2 : ∀ᶠ u : ℝ in atTop, (K₁ + 3 * B') * c_r / 20 ≤ u ^ (1 / 3 : ℝ) :=
        (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 3)).eventually_ge_atTop _
      filter_upwards [h2, eventually_gt_atTop (0 : ℝ)] with u hu hu0
      have e : u ^ (1 / 3 : ℝ) * u ^ (1 / 3 : ℝ) = u ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hu0]; norm_num
      calc (K₁ + 3 * B') * c_r / 20 * u ^ (1 / 3 : ℝ) ≤ u ^ (1 / 3 : ℝ) * u ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hu0.le _)
        _ = u ^ (2 / 3 : ℝ) := e
    filter_upwards [hL_top.eventually hu, hLL_top.eventually_ge_atTop (1 : ℝ),
      hL_top.eventually_gt_atTop (1 : ℝ)] with H hHu hLL1 hL1
    set u := Real.log H
    have hu0 : 0 < u := by linarith
    have hlogu : Real.log u ≤ 3 * u ^ (1 / 3 : ℝ) := by
      have := Real.log_le_rpow_div hu0.le (by norm_num : (0:ℝ) < 1 / 3)
      calc Real.log u ≤ u ^ (1 / 3 : ℝ) / (1 / 3) := this
        _ = 3 * u ^ (1 / 3 : ℝ) := by ring
    have hLL13 : (1 : ℝ) ≤ (Real.log u) ^ (1 / 3 : ℝ) := Real.one_le_rpow hLL1 (by norm_num)
    have hLLle : Real.log u ≤ 3 * u ^ (1 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hLL13 (by positivity : (0:ℝ) ≤ 3 * u ^ (1 / 3 : ℝ))
      linarith
    have hK1u : K₁ ≤ K₁ * u ^ (1 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ) := by
      have hK0 : 0 ≤ K₁ := by rw [hK₁]; linarith
      have h1 : (1 : ℝ) ≤ u ^ (1 / 3 : ℝ) := Real.one_le_rpow hL1.le (by norm_num)
      have h2 : (1 : ℝ) ≤ u ^ (1 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ) := by nlinarith
      nlinarith
    have hsum : K₁ + B' * Real.log u ≤ (K₁ + 3 * B') * (u ^ (1 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hLLle hB'.le
      nlinarith
    have hfin : (K₁ + 3 * B') * (u ^ (1 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ)) ≤
        20 * (u ^ (2 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ) / c_r) := by
      have h1 : (K₁ + 3 * B') * u ^ (1 / 3 : ℝ) ≤ 20 / c_r * u ^ (2 / 3 : ℝ) := by
        have := hHu
        rw [show (K₁ + 3 * B') * c_r / 20 * u ^ (1 / 3 : ℝ) =
          c_r / 20 * ((K₁ + 3 * B') * u ^ (1 / 3 : ℝ)) by ring] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ hcr_pos]
        nlinarith
      have hLLn : 0 ≤ (Real.log u) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
      calc (K₁ + 3 * B') * (u ^ (1 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ))
          = ((K₁ + 3 * B') * u ^ (1 / 3 : ℝ)) * (Real.log u) ^ (1 / 3 : ℝ) := by ring
        _ ≤ (20 / c_r * u ^ (2 / 3 : ℝ)) * (Real.log u) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hLLn
        _ = 20 * (u ^ (2 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ) / c_r) := by ring
    linarith
  have hev : ∀ᶠ H : ℝ in atTop,
      (16 : ℝ) ≤ Real.log H ∧ (2 : ℝ) ≤ Real.log (Real.log H) ∧
      c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ) ≤ 1 / 16 ∧
      Real.log (2 * C_R / c_η) + Real.log 2 + Real.log 4 ≤ Real.log (Real.log H) ∧
      K₁ + B' * Real.log (Real.log H) ≤
        20 * ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / c_r) := by
    filter_upwards [hL_top.eventually_ge_atTop (16 : ℝ), hLL_top.eventually_ge_atTop (2 : ℝ),
      hR_small, hLL_top.eventually_ge_atTop (Real.log (2 * C_R / c_η) + Real.log 2 + Real.log 4),
      hK_ev] with H h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  -- condições eventuais em T = |t|
  have hevT : ∀ᶠ T : ℝ in atTop, H₀ + 1 ≤ T ∧ 1 ≤ Real.log (T - 1) ∧
      (Real.log T) ^ B' ≤ (Real.log (T - 1)) ^ (B' + 1) ∧ (Real.log T) ^ B' ≤ T := by
    have hb := pot_le_exp (α := 1) (b := 1) one_pos one_pos 1 B'
    have hlogm : Tendsto (fun T : ℝ ↦ Real.log (T - 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    filter_upwards [eventually_ge_atTop (H₀ + 1), hlogm.eventually_ge_atTop (2 ^ (B' + 1)),
      hlogm.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually hb,
      eventually_ge_atTop (2 : ℝ)] with T h1 h2 h3 h4 h5
    refine ⟨h1, h3, ?_, ?_⟩
    · -- log T ≤ 2·log(T − 1)
      have hT1 : 1 ≤ T - 1 := by linarith
      have hlT : Real.log T ≤ 2 * Real.log (T - 1) := by
        have hsq : T ≤ (T - 1) ^ 2 := by nlinarith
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
        _ = (Real.log (T - 1)) ^ (B' + 1) := by
            rw [Real.rpow_add hlm, Real.rpow_one]; ring
    · rw [one_mul, Real.rpow_one, one_mul, Real.exp_log (by linarith)] at h4
      exact h4
  obtain ⟨H₂, hH₂⟩ := eventually_atTop.mp hev
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hevT
  refine ⟨A₁, max (max T₁ H₂) 16, hA₁_pos, le_max_right _ _, ?_⟩
  intro q _ χ hχ s hsT hqs hre_lo
  set t : ℝ := s.im with ht_def
  have hT16 : 16 ≤ |t| := le_trans (le_max_right _ _) hsT
  obtain ⟨hTH₀, hlog1, hqpow, hlogT⟩ := hT₁ |t| (le_trans (le_trans (le_max_left _ _)
    (le_max_left _ _)) hsT)
  set H : ℝ := |t| + 3 with hHdef
  obtain ⟨hL16, hLL2, hR_16, hlog_dom, hK_bd⟩ := hH₂ H (by
    have : H₂ ≤ |t| := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsT
    linarith)
  have hH16 : 16 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  set L : ℝ := Real.log H with hLdef
  set LL : ℝ := Real.log L with hLLdef
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  -- K₀ do módulo q
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlogq : Real.log q ≤ B' * LL := by
    have hlt0 : 0 < Real.log |t| := Real.log_pos (by linarith)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have h1 : Real.log q ≤ Real.log ((Real.log |t|) ^ B') := Real.log_le_log hq0 hqs
    have h2 : Real.log ((Real.log |t|) ^ B') = B' * Real.log (Real.log |t|) := Real.log_rpow hlt0 B'
    have h3 : Real.log (Real.log |t|) ≤ LL := by
      apply Real.log_le_log hlt0
      exact Real.log_le_log (by linarith) (by linarith)
    rw [h2] at h1
    nlinarith
  have hsoma := soma_fatores_le_log hq1
  set K₀ : ℝ := 3 * C₀ + ∑ p ∈ q.primeFactors, Real.log p / ((p : ℝ) - 1) + 1 with hK₀def
  have hK₀_le : K₀ ≤ K₁ + B' * LL := by rw [hK₀def, hK₁]; linarith
  -- parâmetros
  set R : ℝ := c_r * (LL / L) ^ (2 / 3 : ℝ) with hRdef
  set η : ℝ := c_η / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) with hηdef
  have hR_pos : 0 < R := by positivity
  have hη_pos : 0 < η := by positivity
  have hη_le_R8 : η ≤ R / 8 := by
    have hL23_pos : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    have hLL_div : (LL / L) ^ (2 / 3 : ℝ) = LL ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) :=
      Real.div_rpow hLL_pos.le hL_pos.le _
    have hLL_ge1 : (1 : ℝ) ≤ LL ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hLL_pos]; norm_num; linarith
    have h1 : 1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) ≤ (LL / L) ^ (2 / 3 : ℝ) := by
      rw [hLL_div, div_le_div_iff₀ (by positivity) hL23_pos]
      have : L ^ (2 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * (LL ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) :=
        le_mul_of_one_le_right hL23_pos.le hLL_ge1
      linarith
    calc η = (c_r / 2000) * (1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))) := by
          rw [hηdef, hc_η]; ring
      _ ≤ (c_r / 2000) * (LL / L) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (c_r / 8) * (LL / L) ^ (2 / 3 : ℝ) := by gcongr; norm_num
      _ = R / 8 := by rw [hRdef]; ring
  have hη_half : η ≤ 1 / 2 := by linarith
  have h1mβ_le : 1 - s.re ≤ (1 / 13 : ℝ) * η := by
    have : A₁ / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) = (1 / 13 : ℝ) * η := by
      rw [hA₁, hηdef]; ring
    linarith
  set M : ℝ := (2 * C_R / η) * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) with hMdef
  have hM_ge2 : 2 ≤ M := by
    have h1 : 2 ≤ 2 * C_R / η := by rw [le_div_iff₀ hη_pos]; nlinarith
    exact h1.trans (le_bola_const (by linarith) (by linarith) hH16 hR_pos.le)
  have hBR32 : B * R ^ (3 / 2 : ℝ) = LL / L := by
    have h1 : ((LL / L) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = LL / L := by
      rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    calc B * R ^ (3 / 2 : ℝ)
        = B * (c_r ^ (3 / 2 : ℝ) * ((LL / L) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := by
          rw [hRdef, Real.mul_rpow hcr_pos.le (by positivity)]
      _ = (B * c_r ^ (3 / 2 : ℝ)) * (LL / L) := by rw [h1]; ring
      _ = LL / L := by rw [hBcr, one_mul]
  have hlogM_le : Real.log M ≤ 5 * LL := by
    have h4H_pos : 0 < 4 * H := by positivity
    have hlog4H_pos : 0 < Real.log (4 * H) := Real.log_pos (by linarith)
    have hlog4H_le : Real.log (4 * H) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) hHpos.ne']
      have h4L : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlog_log4H : Real.log (Real.log (4 * H)) ≤ Real.log 2 + LL :=
      calc Real.log (Real.log (4 * H)) ≤ Real.log (2 * L) := Real.log_le_log hlog4H_pos hlog4H_le
        _ = Real.log 2 + LL := Real.log_mul (by norm_num) hL_pos.ne'
    have hlog_invη : Real.log (2 * C_R / η) ≤ Real.log (2 * C_R / c_η) + LL := by
      have hrew : 2 * C_R / η = (2 * C_R / c_η) * (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by
        rw [hηdef]; field_simp [hcη_pos.ne']
      rw [hrew, Real.log_mul (by positivity) (by positivity)]
      have hLL_le_L' : LL ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
      have hpow_le : L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) ≤ L :=
        calc L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLL_pos.le hLL_le_L' (by norm_num))
                (by positivity)
          _ = L ^ (1 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
          _ = L := Real.rpow_one L
      linarith [Real.log_le_log (by positivity) hpow_le]
    have hterm2 : (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) ≤ 2 * LL := by
      rw [hBR32]
      calc (LL / L) * Real.log (4 * H) ≤ (LL / L) * (2 * L) :=
            mul_le_mul_of_nonneg_left hlog4H_le (by positivity)
        _ = 2 * LL := by field_simp [hL_pos.ne']
    rw [hMdef, Real.log_mul (by positivity) hlog4H_pos.ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos h4H_pos _).ne',
      Real.log_rpow h4H_pos]
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  set T_term : ℝ := L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) / c_r with hTdef
  have hlogM_div : 40 * Real.log M / R ≤ 200 * T_term := by
    have hR_rew : R = c_r * LL ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) := by
      rw [hRdef, Real.div_rpow hLL_pos.le hL_pos.le]; ring
    have hLL_div : LL / LL ^ (2 / 3 : ℝ) = LL ^ (1 / 3 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hLL_pos _).ne', ← Real.rpow_add hLL_pos]; norm_num
    calc 40 * Real.log M / R ≤ 40 * (5 * LL) / R :=
          div_le_div_of_nonneg_right (by linarith) hR_pos.le
      _ = 200 * (L ^ (2 / 3 : ℝ) * (LL / LL ^ (2 / 3 : ℝ)) / c_r) := by
          rw [hR_rew]
          have hL23 : L ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
          have hLL23 : LL ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLL_pos _).ne'
          field_simp [hcr_pos.ne', hL23, hLL23]; ring
      _ = 200 * T_term := by rw [hLL_div]
  have h1_4η : 1 / (4 * η) = 500 * T_term := by
    rw [hηdef, hc_η, hTdef]
    have hL23 : L ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
    have hLL13 : LL ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLL_pos _).ne'
    field_simp [hcr_pos.ne', hL23, hLL13]; ring
  have hT_nn : 0 ≤ T_term := by positivity
  have hkey : K₀ + 40 * Real.log M / R ≤ 1 / (4 * η) := by
    have : K₁ + B' * LL ≤ 20 * T_term := hK_bd
    linarith
  -- as bolas
  have hqH : (q : ℝ) ≤ 4 * H := by
    have := hqs.trans hlogT
    linarith [abs_nonneg t]
  have hq1' : (q : ℝ) ≤ (Real.log (|t| - 1)) ^ (B' + 1) := hqs.trans hqpow
  have hball1 := bola_q (ψ := χ) (t₀ := t) (B := B) (C_R := C_R) (H := H) (R := R) (η := η)
    (hrich q χ hχ) hB₁ hB_ge1 hCR_ge1 hC₁ (by linarith) hH₀ hH16 hR_pos hR_16 hη_pos hη_half
    hTH₀ hq1' hlog1 (by linarith) hqH
  have h2t : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hball2 : χ ^ 2 ≠ 1 → ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I) R,
      ‖(χ ^ 2).LFunction z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
    intro hsq
    have hmono : Real.log (|t| - 1) ≤ Real.log (|2 * t| - 1) :=
      Real.log_le_log (by linarith) (by rw [h2t]; linarith)
    have hlogpos : 0 ≤ Real.log (|t| - 1) := by linarith
    exact bola_q (ψ := χ ^ 2) (t₀ := 2 * t) (hrich q (χ ^ 2) hsq) hB₁ hB_ge1 hCR_ge1 hC₁
      (by linarith) hH₀ hH16 hR_pos hR_16 hη_pos hη_half (by rw [h2t]; linarith)
      (hq1'.trans (Real.rpow_le_rpow hlogpos hmono (by linarith))) (by linarith)
      (by rw [h2t]; linarith) hqH
  have hballζ : 1 ≤ |t| → ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I) R,
      ‖riemannZeta z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
    intro _
    exact bola_zeta (t₀ := 2 * t) (fun z h1 h2 h3 => hrichζ z h1 h2 h3) hB₂ hB_ge2 hCR_ge2 hC₂ hH16
      hR_pos hR_16 hη_pos hη_half (by rw [h2t]; linarith) (by rw [h2t]; linarith)
  exact DirichletCharacter.zero_free_of_params_q hχ hCR1 hH16 hR_pos hR_16 hη_pos hη_le_R8
    hM_ge2 rfl (by rw [hK₀def]; linarith) hkey hpole hball1 hball2 hballζ
    (Or.inr (by linarith)) h1mβ_le

end H1Lichtman

#print axioms H1Lichtman.soma_fatores_le_log
#print axioms H1Lichtman.le_bola_const
#print axioms H1Lichtman.regiao_q
