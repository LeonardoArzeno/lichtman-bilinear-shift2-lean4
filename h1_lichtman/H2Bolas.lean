/-
# Etapa 2.3: cotas de L(s, χ) e de ζ nas bolas, em alturas grandes   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). O argumento 3-4-1 com
  Blaschke (H2ZeroFreeQ) pede cotas de |L| nas bolas de raio R ≤ 1/16 em torno de 1 + η + it₀.

ORIGEM DO CÓDIGO
  `bola_q` e `bola_zeta` seguem o caso "altura grande" de `richert_ball_bound_prim` e
  `richert_ball_bound_zeta` (PaperLib/NumberTheory/LFunctions/DirichletZeroFree.lean,
  google-deepmind/formal-papers, commit 73c76b4, licença Apache-2.0).

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `richert_q_alto` : para B' > 0 há B₁, C₁ > 0 e H₀ ≥ 16 tais que, para ψ ≠ 1 mod q,
        7/8 ≤ Re z ≤ 2, |Im z| ≥ H₀ e q ≤ (log |Im z|)^{B'}:
        |L(z, ψ)| ≤ C₁·Hz^{B₁·max(0, 1 − Re z)^{3/2}}·log Hz, Hz = max(q, |Im z| + 3)
        (H2Richert com H2Blocos; sem hipótese externa).
  * `bola_q`    : da cota acima, |L(z, ψ)| ≤ C_R (4H)^{B R^{3/2}} log(4H) na bola fechada de raio R
                  em 1 + η + it₀, se |t₀| ≥ H₀ + 1, q ≤ (log(|t₀| − 1))^{B'}, |t₀| + 4 ≤ 4H, q ≤ 4H.
  * `bola_zeta` : o mesmo para ζ, a partir de uma cota de Richert para ζ, com |t₀| ≥ 2.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * a cota de Richert para ζ é `RiemannZeta.exists_norm_riemannZeta_le_richert` (PaperLib).
-/
import H2ZeroFreeQ
import PaperLib.NumberTheory.LFunctions.KorobovZeroFree
import Mathlib.Tactic

open Complex Filter Topology Metric
open scoped Real

namespace H1Lichtman

/-- **Richert para módulo q geral em alturas grandes**: para B' > 0 há B₁, C₁ > 0 e H₀ ≥ 16
tais que, para ψ ≠ 1 mod q, 7/8 ≤ Re z ≤ 2, |Im z| ≥ H₀ e q ≤ (log |Im z|)^{B'}:
|L(z, ψ)| ≤ C₁·Hz^{B₁·max(0, 1 − Re z)^{3/2}}·log Hz, Hz = max(q, |Im z| + 3). -/
theorem richert_q_alto {B' : ℝ} (hB' : 0 < B') :
    ∃ B₁ C₁ H₀ : ℝ, 0 < B₁ ∧ 0 < C₁ ∧ 16 ≤ H₀ ∧
      ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → ∀ z : ℂ,
        7 / 8 ≤ z.re → z.re ≤ 2 → H₀ ≤ |z.im| → (q : ℝ) ≤ (Real.log |z.im|) ^ B' →
        ‖ψ.LFunction z‖ ≤ C₁ * (max (q : ℝ) (|z.im| + 3)) ^
          (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log (max (q : ℝ) (|z.im| + 3)) := by
  obtain ⟨c₀, C₀, H₀, hc₀, hC₀, hH₀, hblk⟩ := blocos_q hB'
  refine ⟨max 1 (c₀ ^ (-(1 / 2 : ℝ))), 20 + 10 * C₀, H₀, by positivity, by positivity, hH₀, ?_⟩
  intro q _ ψ hψ z hz1 hz2 hzH hqz
  have hH16 : 16 ≤ max (q : ℝ) (|z.im| + 3) :=
    le_trans (by linarith) (le_max_right _ _)
  exact DirichletCharacter.norm_LFunction_le_richert_q hc₀ hC₀ hψ hz1 hz2 hH16
    (fun N M h1 h2 h3 h4 => hblk q ψ z.im hzH hqz N M h1 h2 h3 h4)

/-- A cota na bola a partir de Richert (alturas grandes; caráter mod q). -/
theorem bola_q {B' B₁ C₁ H₀ B C_R H R η t₀ : ℝ} {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hrich : ∀ z : ℂ, 7 / 8 ≤ z.re → z.re ≤ 2 → H₀ ≤ |z.im| → (q : ℝ) ≤ (Real.log |z.im|) ^ B' →
        ‖ψ.LFunction z‖ ≤ C₁ * (max (q : ℝ) (|z.im| + 3)) ^
          (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log (max (q : ℝ) (|z.im| + 3)))
    (hB₁ : 0 < B₁) (hBB : B₁ ≤ B) (hCC : C₁ ≤ C_R) (hC₁ : 0 < C₁) (hB' : 0 < B')
    (hH₀ : 16 ≤ H₀) (hH16 : 16 ≤ H) (hR : 0 < R) (hR16 : R ≤ 1 / 16) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (ht₀ : H₀ + 1 ≤ |t₀|) (hq1 : (q : ℝ) ≤ (Real.log (|t₀| - 1)) ^ B') (hlog1 : 1 ≤ Real.log (|t₀| - 1))
    (ht₀H : |t₀| + 4 ≤ 4 * H) (hqH : (q : ℝ) ≤ 4 * H) :
    ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R,
      ‖ψ.LFunction z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
  intro z hz
  set c₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I
  have hdist : ‖z - c₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hre_d : |z.re - (1 + η)| ≤ R := by
    have := Complex.abs_re_le_norm (z - c₀)
    simpa only [c₀, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero] using this.trans hdist
  have him_d : |z.im - t₀| ≤ R := by
    have := Complex.abs_im_le_norm (z - c₀)
    simpa only [c₀, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, zero_add, add_zero] using this.trans hdist
  have hz_lo : (7 / 8 : ℝ) ≤ z.re := by linarith [(abs_le.mp hre_d).1]
  have hz_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_d).2]
  have hzim_lo : |t₀| - 1 ≤ |z.im| := by
    have h1 := abs_sub_abs_le_abs_sub t₀ z.im
    rw [abs_sub_comm] at h1
    linarith [(abs_le.mp him_d).2]
  have hzim_hi : |z.im| ≤ |t₀| + 1 := by
    have h1 := abs_sub_abs_le_abs_sub z.im t₀
    linarith [(abs_le.mp him_d).2]
  have hzH₀ : H₀ ≤ |z.im| := by linarith
  have hqz : (q : ℝ) ≤ (Real.log |z.im|) ^ B' := by
    have h1 : Real.log (|t₀| - 1) ≤ Real.log |z.im| :=
      Real.log_le_log (by linarith) hzim_lo
    exact hq1.trans (Real.rpow_le_rpow (by linarith) h1 hB'.le)
  have hbd := hrich z hz_lo hz_hi hzH₀ hqz
  set Hz : ℝ := max (q : ℝ) (|z.im| + 3)
  have hHz_ge3 : (3 : ℝ) ≤ Hz := le_trans (by linarith [abs_nonneg z.im]) (le_max_right _ _)
  have hHz_le : Hz ≤ 4 * H := max_le hqH (by linarith)
  have h1m_le : max 0 (1 - z.re) ≤ R := max_le hR.le (by linarith [(abs_le.mp hre_d).1])
  have hexp_le : B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ) ≤ B * R ^ (3 / 2 : ℝ) :=
    mul_le_mul hBB (Real.rpow_le_rpow (le_max_left _ _) h1m_le (by norm_num))
      (by positivity) (by linarith)
  have hpow_le : Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) ≤
      (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
    calc Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ))
        ≤ (4 * H) ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) :=
          Real.rpow_le_rpow (by linarith) hHz_le (by positivity)
      _ ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
  have hlog_le : Real.log Hz ≤ Real.log (4 * H) := Real.log_le_log (by linarith) hHz_le
  have h4H_nn : 0 ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hlogHz_nn : 0 ≤ Real.log Hz := Real.log_nonneg (by linarith)
  have hHzpow_nn : 0 ≤ Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc ‖ψ.LFunction z‖
      ≤ C₁ * Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz := hbd
    _ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
        apply mul_le_mul (mul_le_mul hCC hpow_le hHzpow_nn (by linarith)) hlog_le hlogHz_nn
        exact mul_nonneg (by linarith) h4H_nn

/-- A cota na bola para ζ (alturas ≥ 2). -/
theorem bola_zeta {B₂ C₂ B C_R H R η t₀ : ℝ}
    (hrich : ∀ z : ℂ, 7 / 8 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
        ‖riemannZeta z‖ ≤ C₂ * (|z.im| + 3) ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) *
          Real.log (|z.im| + 3))
    (hB₂ : 0 < B₂) (hBB : B₂ ≤ B) (hCC : C₂ ≤ C_R) (hC₂ : 0 < C₂)
    (hH16 : 16 ≤ H) (hR : 0 < R) (hR16 : R ≤ 1 / 16) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (ht₀ : 2 ≤ |t₀|) (ht₀H : |t₀| + 4 ≤ 4 * H) :
    ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R,
      ‖riemannZeta z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
  intro z hz
  set c₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I
  have hdist : ‖z - c₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hre_d : |z.re - (1 + η)| ≤ R := by
    have := Complex.abs_re_le_norm (z - c₀)
    simpa only [c₀, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero] using this.trans hdist
  have him_d : |z.im - t₀| ≤ R := by
    have := Complex.abs_im_le_norm (z - c₀)
    simpa only [c₀, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, zero_add, add_zero] using this.trans hdist
  have hz_lo : (7 / 8 : ℝ) ≤ z.re := by linarith [(abs_le.mp hre_d).1]
  have hz_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_d).2]
  have hzim_lo : |t₀| - 1 ≤ |z.im| := by
    have h1 := abs_sub_abs_le_abs_sub t₀ z.im
    rw [abs_sub_comm] at h1
    linarith [(abs_le.mp him_d).2]
  have hzim_hi : |z.im| ≤ |t₀| + 1 := by
    have h1 := abs_sub_abs_le_abs_sub z.im t₀
    linarith [(abs_le.mp him_d).2]
  have hbd := hrich z hz_lo hz_hi (by linarith)
  set Hz : ℝ := |z.im| + 3
  have hHz_ge3 : (3 : ℝ) ≤ Hz := by simp only [Hz]; linarith [abs_nonneg z.im]
  have hHz_le : Hz ≤ 4 * H := by simp only [Hz]; linarith
  have h1m_le : max 0 (1 - z.re) ≤ R := max_le hR.le (by linarith [(abs_le.mp hre_d).1])
  have hexp_le : B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ) ≤ B * R ^ (3 / 2 : ℝ) :=
    mul_le_mul hBB (Real.rpow_le_rpow (le_max_left _ _) h1m_le (by norm_num))
      (by positivity) (by linarith)
  have hpow_le : Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) ≤
      (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
    calc Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ))
        ≤ (4 * H) ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) :=
          Real.rpow_le_rpow (by linarith) hHz_le (by positivity)
      _ ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
  have hlog_le : Real.log Hz ≤ Real.log (4 * H) := Real.log_le_log (by linarith) hHz_le
  have h4H_nn : 0 ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hlogHz_nn : 0 ≤ Real.log Hz := Real.log_nonneg (by linarith)
  have hHzpow_nn : 0 ≤ Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc ‖riemannZeta z‖
      ≤ C₂ * Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz := hbd
    _ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
        apply mul_le_mul (mul_le_mul hCC hpow_le hHzpow_nn (by linarith)) hlog_le hlogHz_nn
        exact mul_nonneg (by linarith) h4H_nn

end H1Lichtman

#print axioms H1Lichtman.richert_q_alto
#print axioms H1Lichtman.bola_q
#print axioms H1Lichtman.bola_zeta
