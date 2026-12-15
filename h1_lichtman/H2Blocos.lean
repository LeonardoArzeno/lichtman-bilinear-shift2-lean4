/-
# Etapa 2.3: a cota de blocos das somas de caracteres para módulo pequeno   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). A cota de Richert para
  módulo q geral (H2Richert) pede a cota de Postnikov–Korobov para os blocos
  Σ_{N<n≤M} χ(n) n^{−it}, exp((log H)^{2/3}) ≤ N ≤ 4H³. Aqui ela é provada para q ≤ (log |t|)^B e
  |t| grande, a partir das somas da PaperLib.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `norm_chi_cpow_le_um`, `bloco_trivial` : |χ(n) n^{−it}| ≤ 1; |Σ_{N<n≤M}| ≤ N para M ≤ 2N.
  * `condicoes_T` : as condições assintóticas em T = |t| (via `pot_le_exp`).
  * `faixa1` : N < exp(C₁ (log|t|)^{2/3}): a cota trivial basta (c₀ C₁³ ≤ 1, C₀ ≥ 3).
  * `faixa2` : exp(C₁ (log|t|)^{2/3}) ≤ N ≤ |t|^{7/10}: a cota de Vinogradov–Korobov da PaperLib
               (com log |t| ≤ log H).
  * `faixa3` : N > |t|^{7/10}: a cota de Weyl por classes de resíduo da PaperLib dá
               6q + 34N|t|^{−1/10}(1 + log|t|) ≤ C₀ N H^{−1/20}.
  * `blocos_q` : para B > 0 há c₀, C₀ > 0 e H₀ ≥ 16 tais que, para todo caráter χ mod q com
                 |t| ≥ H₀ e q ≤ (log|t|)^B, H = max(q, |t| + 3), exp((log H)^{2/3}) ≤ N ≤ 4H³ e
                 N < M ≤ 2N: |Σ_{N<n≤M} χ(n) n^{−it}| ≤ C₀ N exp(−c₀ (log N)³/(log H)²).
                 (c₀ = min(c₀', 1/C₁³, 1/1280), C₀ = C₂ + 3.)

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas. As somas de caracteres vêm da PaperLib, compiladas aqui:
    `DirichletCharacter.exists_norm_sum_mul_cpow_neg_I_le_large_t` (Vinogradov–Korobov, módulo
    geral) e `DirichletCharacter.norm_sum_mul_cpow_neg_I_le_residue_weyl` (Weyl por resíduos).
-/
import H2Richert
import H1Assintotica
import PaperLib.NumberTheory.LFunctions.PostnikovBounds
import PaperLib.NumberTheory.LFunctions.PostnikovLargeN
import Mathlib.Tactic

open Complex Filter
open scoped Real

namespace H1Lichtman

/-- `‖χ(n)·n^{−it}‖ ≤ 1`. -/
theorem norm_chi_cpow_le_um {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) :
    ‖χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤ 1 := by
  rw [norm_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ((0 : ℕ) : ℂ) ^ (-(I * (t : ℂ))) = 0 ∨ ((0 : ℕ) : ℂ) ^ (-(I * (t : ℂ))) = 1 := by
      by_cases ht : -(I * (t : ℂ)) = 0
      · right; rw [ht, Complex.cpow_zero]
      · left; rw [Nat.cast_zero, Complex.zero_cpow ht]
    rcases h0 with h | h <;> rw [h] <;> simp [DirichletCharacter.norm_le_one]
  · rw [Complex.norm_natCast_cpow_of_pos hn]
    have hre : (-(I * (t : ℂ))).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    exact DirichletCharacter.norm_le_one χ _

/-- A cota trivial do bloco: `‖Σ_{N<n≤M} χ(n) n^{−it}‖ ≤ N` para `M ≤ 2N`. -/
theorem bloco_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {N M : ℕ} (hM : M ≤ 2 * N) :
    ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc (N + 1) M, ‖χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖
      ≤ ∑ n ∈ Finset.Icc (N + 1) M, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => norm_chi_cpow_le_um χ n t
    _ = ((Finset.Icc (N + 1) M).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ N := by
        rw [Nat.card_Icc]
        have : M + 1 - (N + 1) ≤ N := by omega
        exact_mod_cast this

/-- As condições assintóticas em T = |t|. -/
theorem condicoes_T {B C₁ C₀ : ℝ} (hB : 0 < B) (hC₁ : 0 < C₁) (hC₀ : 0 < C₀) :
    ∀ᶠ T : ℝ in atTop,
      (Real.log T) ^ B ≤ Real.exp ((C₁ / 2) * (Real.log T) ^ (2 / 3 : ℝ)) ∧
      2 * (Real.log T) ^ B ≤ T ^ (1 / 10 : ℝ) ∧
      24 / C₀ * (Real.log T) ^ B ≤ T ^ (13 / 20 : ℝ) ∧
      272 / C₀ * Real.log T ≤ T ^ (1 / 20 : ℝ) ∧
      (Real.log T) ^ B ≤ T ∧ 1 ≤ Real.log T := by
  have hT : ∀ {T a : ℝ}, 0 < T → Real.exp (a * (Real.log T) ^ (1 : ℝ)) = T ^ a := by
    intro T a hT0
    rw [Real.rpow_one, Real.rpow_def_of_pos hT0, mul_comm]
  have u1 := pot_le_exp (α := 2 / 3) (b := C₁ / 2) (by norm_num) (by positivity) 1 B
  have u2 := pot_le_exp (α := 1) (b := 1 / 10) one_pos (by norm_num) 2 B
  have u3 := pot_le_exp (α := 1) (b := 13 / 20) one_pos (by norm_num) (24 / C₀) B
  have u4 := pot_le_exp (α := 1) (b := 1 / 20) one_pos (by norm_num) (272 / C₀) 1
  have u5 := pot_le_exp (α := 1) (b := 1) one_pos one_pos 1 B
  have u6 : ∀ᶠ u : ℝ in atTop, 1 ≤ u := eventually_ge_atTop 1
  filter_upwards [Real.tendsto_log_atTop.eventually (u1.and (u2.and (u3.and (u4.and (u5.and u6))))),
    eventually_gt_atTop 0] with T hT' hT0
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT'
  rw [one_mul] at h1 h5
  rw [Real.rpow_one] at h4
  refine ⟨h1, ?_, ?_, ?_, ?_, h6⟩
  · rw [← hT hT0]; exact h2
  · rw [← hT hT0]; exact h3
  · rw [← hT hT0]; rw [Real.rpow_one] at *; exact h4
  · rw [Real.rpow_one, one_mul, Real.exp_log hT0] at h5
    exact h5

/-- Faixa 1 (N pequeno): a cota trivial basta. -/
theorem faixa1 {c₀ C₀ C₁ N H T : ℝ} (hc₀ : 0 ≤ c₀) (hc₀C : c₀ * C₁ ^ 3 ≤ 1) (hC₀ : 3 ≤ C₀)
    (hC₁ : 0 < C₁) (hN1 : 1 ≤ N) (hlogN : Real.log N ≤ C₁ * (Real.log T) ^ (2 / 3 : ℝ))
    (hT : 1 ≤ Real.log T) (hTH : Real.log T ≤ Real.log H) :
    N ≤ C₀ * N * Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2) := by
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlH : 1 ≤ Real.log H := le_trans hT hTH
  have hlH0 : 0 < Real.log H := by linarith
  have h1 : (Real.log T) ^ (2 / 3 : ℝ) ≤ (Real.log H) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hTH (by norm_num)
  have h2 : Real.log N ≤ C₁ * (Real.log H) ^ (2 / 3 : ℝ) :=
    hlogN.trans (mul_le_mul_of_nonneg_left h1 hC₁.le)
  have h3 : (Real.log N) ^ 3 ≤ (C₁ * (Real.log H) ^ (2 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ hlN h2 3
  have h4 : (C₁ * (Real.log H) ^ (2 / 3 : ℝ)) ^ 3 = C₁ ^ 3 * (Real.log H) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((Real.log H) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hlH0.le]
    norm_num
  have h5 : c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc c₀ * (Real.log N) ^ 3 ≤ c₀ * (C₁ ^ 3 * (Real.log H) ^ 2) := by
          rw [← h4]; exact mul_le_mul_of_nonneg_left h3 hc₀
      _ = (c₀ * C₁ ^ 3) * (Real.log H) ^ 2 := by ring
      _ ≤ 1 * (Real.log H) ^ 2 := mul_le_mul_of_nonneg_right hc₀C (by positivity)
      _ = (Real.log H) ^ 2 := one_mul _
  have h6 : Real.exp (-1) ≤ Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_div]
    linarith
  have h7 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hN0 : 0 ≤ N := by linarith
  calc N = 3 * N * (1 / 3) := by ring
    _ ≤ C₀ * N * Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hC₀ hN0) (h7.trans h6) (by norm_num)
        positivity

/-- Faixa 2: a cota de Vinogradov–Korobov da PaperLib (com log|t| no lugar de log H). -/
theorem faixa2 {c₀ c₀' C₀ C₂ N H T S : ℝ} (hc₀ : 0 ≤ c₀) (hcc : c₀ ≤ c₀') (hCC : C₂ ≤ C₀)
    (hC₀ : 0 ≤ C₀)
    (hN0 : 0 ≤ N) (hN1 : 1 ≤ N) (hT : 1 ≤ Real.log T) (hTH : Real.log T ≤ Real.log H)
    (hS : S ≤ C₂ * N * Real.exp (-c₀' * (Real.log N) ^ 3 / (Real.log T) ^ 2)) :
    S ≤ C₀ * N * Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2) := by
  have hlN : 0 ≤ (Real.log N) ^ 3 := pow_nonneg (Real.log_nonneg hN1) 3
  have hT0 : 0 < (Real.log T) ^ 2 := by positivity
  have hTH2 : (Real.log T) ^ 2 ≤ (Real.log H) ^ 2 := pow_le_pow_left₀ (by linarith) hTH 2
  have he : c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2 ≤ c₀' * (Real.log N) ^ 3 / (Real.log T) ^ 2 := by
    calc c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2 ≤ c₀ * (Real.log N) ^ 3 / (Real.log T) ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hc₀ hlN) hT0 hTH2
      _ ≤ c₀' * (Real.log N) ^ 3 / (Real.log T) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hlN) hT0.le
  have hexp : Real.exp (-c₀' * (Real.log N) ^ 3 / (Real.log T) ^ 2) ≤
      Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_div, neg_mul, neg_div]
    linarith
  calc S ≤ C₂ * N * Real.exp (-c₀' * (Real.log N) ^ 3 / (Real.log T) ^ 2) := hS
    _ ≤ C₀ * N * Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hCC hN0) hexp (Real.exp_pos _).le
          (mul_nonneg hC₀ hN0)

/-- Faixa 3 (N grande): a cota de Weyl por classes de resíduo da PaperLib. -/
theorem faixa3 {c₀ C₀ N T q B S : ℝ} (hc₀ : 0 ≤ c₀) (hc₀' : c₀ ≤ 1 / 1280) (hC₀ : 0 < C₀)
    (hT32 : 32 ≤ T) (hN : T ^ (7 / 10 : ℝ) < N) (hNH : N ≤ 4 * (T + 3) ^ 3)
    (hq : q ≤ (Real.log T) ^ B) (hd1 : 24 / C₀ * (Real.log T) ^ B ≤ T ^ (13 / 20 : ℝ))
    (hd2 : 272 / C₀ * Real.log T ≤ T ^ (1 / 20 : ℝ)) (hu1 : 1 ≤ Real.log T)
    (hS : S ≤ 6 * q + 34 * N * T ^ (-(1 / 10 : ℝ)) * (1 + Real.log T)) :
    S ≤ C₀ * N * Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log (T + 3)) ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hH0 : 0 < T + 3 := by linarith
  have hTp : 0 < T ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos hT0 _
  have hN0 : 0 < N := lt_trans hTp hN
  have hT1 : 1 ≤ T ^ (7 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hN1 : 1 ≤ N := by linarith
  have hlogH : 0 < Real.log (T + 3) := Real.log_pos (by linarith)
  -- (A) log N ≤ 4 log H
  have hA : Real.log N ≤ 4 * Real.log (T + 3) := by
    have h1 : N ≤ (T + 3) ^ 4 := by
      have : 4 * (T + 3) ^ 3 ≤ (T + 3) * (T + 3) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc N ≤ 4 * (T + 3) ^ 3 := hNH
        _ ≤ (T + 3) * (T + 3) ^ 3 := this
        _ = (T + 3) ^ 4 := by ring
    calc Real.log N ≤ Real.log ((T + 3) ^ 4) := Real.log_le_log hN0 h1
      _ = 4 * Real.log (T + 3) := by rw [Real.log_pow]; norm_num
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  -- (B) o expoente
  have hB : c₀ * (Real.log N) ^ 3 / (Real.log (T + 3)) ^ 2 ≤ (1 / 20) * Real.log (T + 3) := by
    have h1 : (Real.log N) ^ 3 ≤ (4 * Real.log (T + 3)) ^ 3 := pow_le_pow_left₀ hlN hA 3
    rw [div_le_iff₀ (by positivity)]
    calc c₀ * (Real.log N) ^ 3 ≤ c₀ * (4 * Real.log (T + 3)) ^ 3 := mul_le_mul_of_nonneg_left h1 hc₀
      _ = (64 * c₀) * Real.log (T + 3) * (Real.log (T + 3)) ^ 2 := by ring
      _ ≤ (1 / 20) * Real.log (T + 3) * (Real.log (T + 3)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hlogH.le
          linarith
  -- (C) exp(−…) ≥ H^{−1/20}
  have hC : (T + 3) ^ (-(1 / 20 : ℝ)) ≤ Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log (T + 3)) ^ 2) := by
    rw [Real.rpow_def_of_pos hH0]
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_div]
    linarith
  -- (D) H^{−1/20} ≥ T^{−1/20}/2
  have hD : T ^ (-(1 / 20 : ℝ)) / 2 ≤ (T + 3) ^ (-(1 / 20 : ℝ)) := by
    have h1 : (2 * T) ^ (-(1 / 20 : ℝ)) ≤ (T + 3) ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hH0 (by linarith) (by norm_num)
    have h2 : (2 * T) ^ (-(1 / 20 : ℝ)) = (2 : ℝ) ^ (-(1 / 20 : ℝ)) * T ^ (-(1 / 20 : ℝ)) :=
      Real.mul_rpow (by norm_num) hT0.le
    have h3 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), one_div]
      apply inv_anti₀ (by positivity)
      calc (2 : ℝ) ^ (1 / 20 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h4 : 0 ≤ T ^ (-(1 / 20 : ℝ)) := Real.rpow_nonneg hT0.le _
    have : T ^ (-(1 / 20 : ℝ)) / 2 ≤ (2 * T) ^ (-(1 / 20 : ℝ)) := by
      rw [h2]; nlinarith
    linarith
  -- potências de T
  have hTa : T ^ (-(1 / 20 : ℝ)) * T ^ (-(1 / 20 : ℝ)) = T ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_add hT0]; norm_num
  have hTb : T ^ (7 / 10 : ℝ) * T ^ (-(1 / 20 : ℝ)) = T ^ (13 / 20 : ℝ) := by
    rw [← Real.rpow_add hT0]; norm_num
  have hTc : T ^ (1 / 20 : ℝ) * T ^ (-(1 / 20 : ℝ)) = 1 := by
    rw [← Real.rpow_add hT0]; norm_num
  have hm0 : 0 < T ^ (-(1 / 20 : ℝ)) := Real.rpow_pos_of_pos hT0 _
  -- (E), (F)
  have hE : T ^ (13 / 20 : ℝ) ≤ N * T ^ (-(1 / 20 : ℝ)) := by
    rw [← hTb]; exact mul_le_mul_of_nonneg_right hN.le hm0.le
  have hF : 6 * q ≤ C₀ / 4 * (N * T ^ (-(1 / 20 : ℝ))) := by
    have h1 : 6 * (Real.log T) ^ B = C₀ / 4 * (24 / C₀ * (Real.log T) ^ B) := by
      field_simp; ring
    calc 6 * q ≤ 6 * (Real.log T) ^ B := by linarith
      _ = C₀ / 4 * (24 / C₀ * (Real.log T) ^ B) := h1
      _ ≤ C₀ / 4 * T ^ (13 / 20 : ℝ) := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ ≤ C₀ / 4 * (N * T ^ (-(1 / 20 : ℝ))) := mul_le_mul_of_nonneg_left hE (by positivity)
  -- (G)
  have hG : 34 * N * T ^ (-(1 / 10 : ℝ)) * (1 + Real.log T) ≤ C₀ / 4 * (N * T ^ (-(1 / 20 : ℝ))) := by
    have h1 : 68 * Real.log T ≤ C₀ / 4 * T ^ (1 / 20 : ℝ) := by
      have e : 68 * Real.log T = C₀ / 4 * (272 / C₀ * Real.log T) := by field_simp; ring
      rw [e]; exact mul_le_mul_of_nonneg_left hd2 (by positivity)
    have h2 : 34 * (1 + Real.log T) ≤ C₀ / 4 * T ^ (1 / 20 : ℝ) := by linarith
    calc 34 * N * T ^ (-(1 / 10 : ℝ)) * (1 + Real.log T)
        = N * T ^ (-(1 / 20 : ℝ)) * (T ^ (-(1 / 20 : ℝ)) * (34 * (1 + Real.log T))) := by
          rw [← hTa]; ring
      _ ≤ N * T ^ (-(1 / 20 : ℝ)) * (T ^ (-(1 / 20 : ℝ)) * (C₀ / 4 * T ^ (1 / 20 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left h2 hm0.le
      _ = C₀ / 4 * (N * T ^ (-(1 / 20 : ℝ))) := by
          rw [show T ^ (-(1 / 20 : ℝ)) * (C₀ / 4 * T ^ (1 / 20 : ℝ)) =
            C₀ / 4 * (T ^ (1 / 20 : ℝ) * T ^ (-(1 / 20 : ℝ))) by ring, hTc]
          ring
  -- junta
  have hfin : C₀ / 2 * (N * T ^ (-(1 / 20 : ℝ))) ≤
      C₀ * N * Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log (T + 3)) ^ 2) := by
    have h1 : C₀ / 2 * (N * T ^ (-(1 / 20 : ℝ))) = C₀ * N * (T ^ (-(1 / 20 : ℝ)) / 2) := by ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left (hD.trans hC) (by positivity)
  linarith

/-- **A cota de blocos para módulo pequeno diante da altura** (hipótese de
`DirichletCharacter.norm_LFunction_le_richert_q`): para B > 0 há c₀, C₀ > 0 e H₀ ≥ 16 tais que,
para todo caráter χ mod q com |t| ≥ H₀ e q ≤ (log |t|)^B, com H = max(q, |t| + 3),
exp((log H)^{2/3}) ≤ N ≤ 4H³ e N < M ≤ 2N:
|Σ_{N<n≤M} χ(n) n^{−it}| ≤ C₀ N exp(−c₀ (log N)³/(log H)²). -/
theorem blocos_q {B : ℝ} (hB : 0 < B) :
    ∃ c₀ C₀ H₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 16 ≤ H₀ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ), H₀ ≤ |t| →
        (q : ℝ) ≤ (Real.log |t|) ^ B →
        ∀ N M : ℕ, Real.exp ((Real.log (max (q : ℝ) (|t| + 3))) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) →
          (N : ℝ) ≤ 4 * (max (q : ℝ) (|t| + 3)) ^ 3 → N < M → M ≤ 2 * N →
          ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
            C₀ * (N : ℝ) *
              Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log (max (q : ℝ) (|t| + 3))) ^ 2) := by
  obtain ⟨T₀, C₁, C₂, c₀', hT₀, hC₁, hC₂, hc₀', hP1⟩ :=
    DirichletCharacter.exists_norm_sum_mul_cpow_neg_I_le_large_t
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = C₂ + 3 := ⟨_, rfl⟩
  have hC₀ : 0 < C₀ := by rw [hC₀def]; linarith
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = min c₀' (min (1 / C₁ ^ 3) (1 / 1280)) := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by rw [hc₀def]; positivity
  have hc₀a : c₀ ≤ c₀' := by rw [hc₀def]; exact min_le_left _ _
  have hc₀b : c₀ ≤ 1 / C₁ ^ 3 := by rw [hc₀def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc₀c : c₀ ≤ 1 / 1280 := by rw [hc₀def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hc₀C : c₀ * C₁ ^ 3 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hc₀b (by positivity : (0:ℝ) ≤ C₁ ^ 3)
    rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (condicoes_T hB hC₁ hC₀)
  refine ⟨c₀, C₀, max (max T₀ T₁) 32, hc₀, hC₀, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro q _ χ t ht hqB N M hNlo hNhi hNM hM2N
  have hT32 : 32 ≤ |t| := le_trans (le_max_right _ _) ht
  have hTT₀ : T₀ ≤ |t| := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have hTT₁ : T₁ ≤ |t| := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  obtain ⟨hb, hc, hd1, hd2, he, hu1⟩ := hT₁ |t| hTT₁
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqT : (q : ℝ) ≤ |t| := le_trans hqB he
  have hH : max (q : ℝ) (|t| + 3) = |t| + 3 := max_eq_right (by linarith)
  rw [hH] at hNlo hNhi ⊢
  have hlogTH : Real.log |t| ≤ Real.log (|t| + 3) := Real.log_le_log (by linarith) (by linarith)
  have hN1 : (1 : ℝ) ≤ N :=
    le_trans (Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)) hNlo
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set S := ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ with hSdef
  by_cases h1 : (N : ℝ) < Real.exp (C₁ * (Real.log |t|) ^ (2 / 3 : ℝ))
  · -- faixa 1
    have hS : S ≤ N := bloco_trivial χ t hM2N
    have hlogN : Real.log N ≤ C₁ * (Real.log |t|) ^ (2 / 3 : ℝ) := by
      have := Real.log_lt_log (by linarith) h1
      rw [Real.log_exp] at this; exact this.le
    exact hS.trans (faixa1 hc₀.le hc₀C (by rw [hC₀def]; linarith) hC₁ hN1 hlogN hu1 hlogTH)
  push Not at h1
  by_cases h2 : (N : ℝ) ≤ |t| ^ (7 / 10 : ℝ)
  · -- faixa 2
    have hqN : (q : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have e : Real.exp ((C₁ / 2) * (Real.log |t|) ^ (2 / 3 : ℝ)) =
          (Real.exp (C₁ * (Real.log |t|) ^ (2 / 3 : ℝ))) ^ (1 / 2 : ℝ) := by
        rw [← Real.exp_mul]; ring_nf
      calc (q : ℝ) ≤ (Real.log |t|) ^ B := hqB
        _ ≤ Real.exp ((C₁ / 2) * (Real.log |t|) ^ (2 / 3 : ℝ)) := hb
        _ = (Real.exp (C₁ * (Real.log |t|) ^ (2 / 3 : ℝ))) ^ (1 / 2 : ℝ) := e
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le h1 (by norm_num)
    have hS := hP1 q hq1 χ t N M hTT₀ h1 h2 hqN hNM hM2N
    exact faixa2 hc₀.le hc₀a (by rw [hC₀def]; linarith) hC₀.le hN0 hN1 hu1 hlogTH hS
  · -- faixa 3
    push Not at h2
    have hNlo' : 2 * (q : ℝ) * |t| ^ (3 / 5 : ℝ) ≤ (N : ℝ) := by
      have hTp : 0 < |t| := by linarith
      have e : |t| ^ (1 / 10 : ℝ) * |t| ^ (3 / 5 : ℝ) = |t| ^ (7 / 10 : ℝ) := by
        rw [← Real.rpow_add hTp]; norm_num
      have h3 : 2 * (q : ℝ) ≤ |t| ^ (1 / 10 : ℝ) := by linarith
      calc 2 * (q : ℝ) * |t| ^ (3 / 5 : ℝ) ≤ |t| ^ (1 / 10 : ℝ) * |t| ^ (3 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hTp.le _)
        _ = |t| ^ (7 / 10 : ℝ) := e
        _ ≤ N := h2.le
    have hS := DirichletCharacter.norm_sum_mul_cpow_neg_I_le_residue_weyl χ hT32 hNlo' hNM hM2N
    exact faixa3 hc₀.le hc₀c hC₀ hT32 h2 hNhi hqB hd1 hd2 hu1 hS

end H1Lichtman

#print axioms H1Lichtman.bloco_trivial
#print axioms H1Lichtman.condicoes_T
#print axioms H1Lichtman.faixa1
#print axioms H1Lichtman.faixa2
#print axioms H1Lichtman.faixa3
#print axioms H1Lichtman.blocos_q
