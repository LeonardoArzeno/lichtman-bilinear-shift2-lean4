/-
# Separação de variáveis pelo núcleo de Fourier de ψ₁   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo faz o papel de (5.13)–(5.14) de
  Lü–Wang–Wu (arXiv 2610.20242): o núcleo Φ_ω(s − s') = ψ₁(s − s')·e(ω(s − s')) é separado pela
  transformada de Fourier de ψ₁ (uma variável), e a integral em ξ é controlada por janelas
  unitárias com o decaimento |ψ̂₁(ξ)| ≤ Cpsi/(1 + ξ²).

DEFINIÇÕES
  Phi ω v = ψ₁(v)·e(ωv).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `separacao`       : Σ_{i,k} W_i W'_k Φ_ω(s_i − s'_k) = ∫ ψ̂₁(ξ)·C(ξ)·D(ξ) dξ, com
                        C(ξ) = Σ_i W_i e((ξ + ω)s_i), D(ξ) = Σ_k W'_k e(−(ξ + ω)s'_k).
  * `separacao_cota`  : para λ > 0, |Σ_{i,k} W_i W'_k Φ_ω(s_i − s'_k)|
                        ≤ (λ/2)∫|ψ̂₁||C|² + (1/(2λ))∫|ψ̂₁||D|².
  * `psiHat_janelas`  : F ≥ 0 contínua e limitada, ∫_j^{j+1} F ≤ V para |j| ≤ J₀ e ≤ V' para todo j
                        ⟹ ∫ |ψ̂₁|·F ≤ Cpsi·(24V + 16V'/(J₀ + 1)).
  * `janela_xi`       : ∫_j^{j+1} |Cd(−2πa(ξ + ω))|² dξ = (2πa)⁻¹·∫ de |Cd|² numa janela de comprimento 2πa.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1Fourier
import H1Janela
import H1Contagem
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

open Finset MeasureTheory Filter

namespace H1Lichtman

/-! ## 1. O núcleo e a identidade -/

/-- `Φ_ω(v) = ψ₁(v)·e(ωv)`. -/
noncomputable def Phi (ω v : ℝ) : ℂ := (psi1 v : ℂ) * ee (ω * v)

theorem ee_add (a b : ℝ) : ee (a + b) = ee a * ee b := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_Phi_le (ω v : ℝ) : ‖Phi ω v‖ ≤ 1 := by
  unfold Phi; rw [norm_mul, norm_ee, mul_one]; exact norm_psi1_le v

theorem integravel_psiHat_mul {f : ℝ → ℂ} (hf : Continuous f) {c : ℝ}
    (hc : ∀ ξ, ‖f ξ‖ ≤ c) : Integrable (fun ξ => psiHat ξ * f ξ) := by
  refine Integrable.mono' (psiHat_integravel.norm.mul_const c)
    (continuous_psiHat.mul hf).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hc ξ) (norm_nonneg _)

theorem integravel_normPsi_mul {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (hc : ∀ ξ, |f ξ| ≤ c) : Integrable (fun ξ => ‖psiHat ξ‖ * f ξ) := by
  refine Integrable.mono' (psiHat_integravel.norm.mul_const c)
    (continuous_psiHat.norm.mul hf).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_norm, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hc ξ) (norm_nonneg _)

/-- **Separação de variáveis.** -/
theorem separacao {ι κ : Type*} (U : Finset ι) (U' : Finset κ) (W : ι → ℂ) (W' : κ → ℂ)
    (s : ι → ℝ) (s' : κ → ℝ) (ω : ℝ) :
    ∑ i ∈ U, ∑ k ∈ U', W i * W' k * Phi ω (s i - s' k)
      = ∫ ξ, psiHat ξ * ((∑ i ∈ U, W i * ee ((ξ + ω) * s i)) *
          (∑ k ∈ U', W' k * ee (-((ξ + ω) * s' k)))) := by
  have h1 : ∀ i k, Phi ω (s i - s' k)
      = ∫ ξ, psiHat ξ * (ee ((ξ + ω) * s i) * ee (-((ξ + ω) * s' k))) := by
    intro i k
    rw [Phi, Phi_inversao]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rw [← ee_add]
    congr 2
    ring
  have hint : ∀ i k, Integrable (fun ξ => W i * W' k *
      (psiHat ξ * (ee ((ξ + ω) * s i) * ee (-((ξ + ω) * s' k))))) := by
    intro i k
    have hc : Continuous (fun ξ : ℝ => ee ((ξ + ω) * s i) * ee (-((ξ + ω) * s' k))) := by
      have := continuous_ee
      fun_prop
    have := integravel_psiHat_mul hc (c := 1) (fun ξ => by rw [norm_mul, norm_ee, norm_ee, mul_one])
    exact this.const_mul (W i * W' k)
  calc ∑ i ∈ U, ∑ k ∈ U', W i * W' k * Phi ω (s i - s' k)
      = ∑ i ∈ U, ∑ k ∈ U', ∫ ξ, W i * W' k *
          (psiHat ξ * (ee ((ξ + ω) * s i) * ee (-((ξ + ω) * s' k)))) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
        rw [h1, integral_const_mul]
    _ = ∑ i ∈ U, ∫ ξ, ∑ k ∈ U', W i * W' k *
          (psiHat ξ * (ee ((ξ + ω) * s i) * ee (-((ξ + ω) * s' k)))) := by
        refine sum_congr rfl fun i _ => ?_
        exact (integral_finsetSum _ (fun k _ => hint i k)).symm
    _ = ∫ ξ, ∑ i ∈ U, ∑ k ∈ U', W i * W' k *
          (psiHat ξ * (ee ((ξ + ω) * s i) * ee (-((ξ + ω) * s' k)))) :=
        (integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hint i k))).symm
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        simp only
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        ring

/-! ## 2. A cota por AM-GM -/

/-- **Cota da forma separada.** -/
theorem separacao_cota {C D : ℝ → ℂ} (hC : Continuous C) (hD : Continuous D) {cC cD : ℝ}
    (hCb : ∀ ξ, ‖C ξ‖ ≤ cC) (hDb : ∀ ξ, ‖D ξ‖ ≤ cD) {lam : ℝ} (hlam : 0 < lam) :
    ‖∫ ξ, psiHat ξ * (C ξ * D ξ)‖
      ≤ (lam / 2) * (∫ ξ, ‖psiHat ξ‖ * ‖C ξ‖ ^ 2)
        + (lam⁻¹ / 2) * (∫ ξ, ‖psiHat ξ‖ * ‖D ξ‖ ^ 2) := by
  have hcC : 0 ≤ cC := le_trans (norm_nonneg _) (hCb 0)
  have hcD : 0 ≤ cD := le_trans (norm_nonneg _) (hDb 0)
  have i1 : Integrable (fun ξ => ‖psiHat ξ‖ * ‖C ξ‖ ^ 2) :=
    integravel_normPsi_mul (hC.norm.pow 2) (c := cC ^ 2) (fun ξ => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hCb ξ) 2)
  have i2 : Integrable (fun ξ => ‖psiHat ξ‖ * ‖D ξ‖ ^ 2) :=
    integravel_normPsi_mul (hD.norm.pow 2) (c := cD ^ 2) (fun ξ => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hDb ξ) 2)
  have i3 : Integrable (fun ξ => ‖psiHat ξ‖ * (‖C ξ‖ * ‖D ξ‖)) :=
    integravel_normPsi_mul (hC.norm.mul hD.norm) (c := cC * cD) (fun ξ => by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (hCb ξ) (hDb ξ) (norm_nonneg _) hcC)
  have e : ∫ ξ, ‖psiHat ξ * (C ξ * D ξ)‖ = ∫ ξ, ‖psiHat ξ‖ * (‖C ξ‖ * ‖D ξ‖) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rw [norm_mul, norm_mul]
  have hpt : ∀ ξ, ‖psiHat ξ‖ * (‖C ξ‖ * ‖D ξ‖)
      ≤ (lam / 2) * (‖psiHat ξ‖ * ‖C ξ‖ ^ 2) + (lam⁻¹ / 2) * (‖psiHat ξ‖ * ‖D ξ‖ ^ 2) := by
    intro ξ
    have h := amgm_peso (ρ := lam) (x := ‖C ξ‖) (y := ‖D ξ‖) hlam
    have hp := norm_nonneg (psiHat ξ)
    have := mul_le_mul_of_nonneg_left h hp
    calc ‖psiHat ξ‖ * (‖C ξ‖ * ‖D ξ‖)
        ≤ ‖psiHat ξ‖ * ((lam * ‖C ξ‖ ^ 2 + lam⁻¹ * ‖D ξ‖ ^ 2) / 2) := this
      _ = _ := by ring
  have i4 : Integrable (fun ξ => (lam / 2) * (‖psiHat ξ‖ * ‖C ξ‖ ^ 2)
      + (lam⁻¹ / 2) * (‖psiHat ξ‖ * ‖D ξ‖ ^ 2)) := (i1.const_mul _).add (i2.const_mul _)
  have hmono : ∫ ξ, ‖psiHat ξ‖ * (‖C ξ‖ * ‖D ξ‖)
      ≤ ∫ ξ, ((lam / 2) * (‖psiHat ξ‖ * ‖C ξ‖ ^ 2) + (lam⁻¹ / 2) * (‖psiHat ξ‖ * ‖D ξ‖ ^ 2)) :=
    integral_mono i3 i4 hpt
  have hadd : ∫ ξ, ((lam / 2) * (‖psiHat ξ‖ * ‖C ξ‖ ^ 2) + (lam⁻¹ / 2) * (‖psiHat ξ‖ * ‖D ξ‖ ^ 2))
      = (lam / 2) * (∫ ξ, ‖psiHat ξ‖ * ‖C ξ‖ ^ 2) + (lam⁻¹ / 2) * (∫ ξ, ‖psiHat ξ‖ * ‖D ξ‖ ^ 2) := by
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  calc ‖∫ ξ, psiHat ξ * (C ξ * D ξ)‖ ≤ ∫ ξ, ‖psiHat ξ * (C ξ * D ξ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ξ, ‖psiHat ξ‖ * (‖C ξ‖ * ‖D ξ‖) := e
    _ ≤ _ := hmono
    _ = _ := hadd

/-! ## 3. A integral em ξ por janelas unitárias -/

theorem psiHat_le_janela (j : ℤ) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (j : ℝ) (j + 1)) :
    ‖psiHat ξ‖ ≤ 4 * Cpsi / (1 + (j : ℝ) ^ 2) := by
  have h1 := psiHat_decai ξ
  have hC := Cpsi_nonneg
  have hle : (1 + (j : ℝ) ^ 2) / 4 ≤ 1 + ξ ^ 2 := by
    rcases le_or_gt 0 j with hj | hj
    · have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [hξ.1]
    · have hj' : (j : ℝ) + 1 ≤ 0 := by
        have : j + 1 ≤ 0 := by omega
        exact_mod_cast this
      have hξ2 : ((j : ℝ) + 1) ^ 2 ≤ ξ ^ 2 := by
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith [hξ.2] : ξ - ((j : ℝ) + 1) ≤ 0)
          (by linarith [hξ.2] : ξ + ((j : ℝ) + 1) ≤ 0)]
      nlinarith [sq_nonneg (3 * (j : ℝ) + 4)]
  calc ‖psiHat ξ‖ ≤ Cpsi / (1 + ξ ^ 2) := h1
    _ ≤ Cpsi / ((1 + (j : ℝ) ^ 2) / 4) :=
        div_le_div_of_nonneg_left hC (by positivity) hle
    _ = 4 * Cpsi / (1 + (j : ℝ) ^ 2) := by field_simp

/-- `Σ_{j ∈ S} h(|j|) ≤ 2·Σ_{m ∈ |S|} h(m)`. -/
theorem soma_abs_le (S : Finset ℤ) (h : ℕ → ℝ) (h0 : ∀ m, 0 ≤ h m) :
    ∑ j ∈ S, h j.natAbs ≤ 2 * ∑ m ∈ S.image Int.natAbs, h m := by
  rw [← sum_fiberwise_of_maps_to (g := Int.natAbs) (t := S.image Int.natAbs)
    (fun j hj => mem_image_of_mem _ hj), mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2]), sum_const, nsmul_eq_mul]
  have hcard : (S.filter (fun j => j.natAbs = m)).card ≤ 2 := by
    have hsub : S.filter (fun j => j.natAbs = m) ⊆ {(m : ℤ), -(m : ℤ)} := by
      intro j hj
      rw [mem_filter] at hj
      rw [mem_insert, mem_singleton]
      have := Int.natAbs_eq j
      rw [hj.2] at this
      exact this
    exact (card_le_card hsub).trans (card_insert_le _ _)
  have : ((S.filter (fun j => j.natAbs = m)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  nlinarith [h0 m]

theorem soma_inv_quad_aux (M : ℕ) :
    ∑ i ∈ range M, (1 : ℝ) / (1 + ((i : ℝ) + 1) ^ 2) ≤ 2 - 2 / ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have key : (1 : ℝ) / (1 + ((M : ℝ) + 1) ^ 2) ≤ 2 / ((M : ℝ) + 1) - 2 / ((M : ℝ) + 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast
    have e : (2 : ℝ) - 2 / ((M : ℝ) + 1 + 1) = 2 - 2 / ((M : ℝ) + 1) + (2 / ((M : ℝ) + 1) - 2 / ((M : ℝ) + 2)) := by
      ring_nf
    rw [e]
    linarith

theorem soma_inv_quad_le (M : ℕ) : ∑ m ∈ range (M + 1), (1 : ℝ) / (1 + (m : ℝ) ^ 2) ≤ 3 := by
  rw [sum_range_succ']
  have h := soma_inv_quad_aux M
  have e : ∑ i ∈ range M, (1 : ℝ) / (1 + ((i + 1 : ℕ) : ℝ) ^ 2)
      = ∑ i ∈ range M, (1 : ℝ) / (1 + ((i : ℝ) + 1) ^ 2) := by
    refine sum_congr rfl fun i _ => ?_; push_cast; ring
  rw [e]
  have hM : (0 : ℝ) ≤ 2 / ((M : ℝ) + 1) := by positivity
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    div_one]
  linarith

theorem soma_inv_quad_cauda (J₀ n : ℕ) (S : Finset ℕ) (hS : ∀ m ∈ S, J₀ < m ∧ m < n) :
    ∑ m ∈ S, (1 : ℝ) / (1 + (m : ℝ) ^ 2) ≤ (2 : ℝ) / ((J₀ : ℝ) + 1) := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) J₀ n
  have hsub : S ⊆ Ioo J₀ n := by
    intro m hm; rw [mem_Ioo]; exact hS m hm
  calc ∑ m ∈ S, (1 : ℝ) / (1 + (m : ℝ) ^ 2) ≤ ∑ m ∈ S, ((m : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum fun m hm => ?_
        have hm1 : (1 : ℝ) ≤ m := by
          have := (hS m hm).1
          exact_mod_cast (show 1 ≤ m by omega)
        rw [one_div]; apply inv_anti₀ (by positivity); linarith
    _ ≤ ∑ m ∈ Ioo J₀ n, ((m : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (2 : ℝ) / ((J₀ : ℝ) + 1) := h

/-- **A integral em ξ por janelas unitárias.** -/
theorem psiHat_janelas {F : ℝ → ℝ} (hFc : Continuous F) (hF0 : ∀ ξ, 0 ≤ F ξ) {Fm : ℝ}
    (hFm : ∀ ξ, F ξ ≤ Fm) {V V' : ℝ} (J₀ : ℕ)
    (hV : ∀ j : ℤ, j.natAbs ≤ J₀ → ∫ ξ in (j : ℝ)..(j + 1), F ξ ≤ V)
    (hV' : ∀ j : ℤ, ∫ ξ in (j : ℝ)..(j + 1), F ξ ≤ V') :
    ∫ ξ, ‖psiHat ξ‖ * F ξ ≤ Cpsi * (24 * V + 16 / ((J₀ : ℝ) + 1) * V') := by
  have hC := Cpsi_nonneg
  have hcont : Continuous (fun ξ => ‖psiHat ξ‖ * F ξ) := continuous_psiHat.norm.mul hFc
  have hint : Integrable (fun ξ => ‖psiHat ξ‖ * F ξ) :=
    integravel_normPsi_mul hFc (c := Fm) (fun ξ => by rw [abs_of_nonneg (hF0 ξ)]; exact hFm ξ)
  have hW0 : ∀ j : ℤ, 0 ≤ ∫ ξ in (j : ℝ)..(j + 1), F ξ :=
    fun j => intervalIntegral.integral_nonneg (by linarith) fun ξ _ => hF0 ξ
  have hV0 : 0 ≤ V := le_trans (hW0 0) (hV 0 (by simp))
  have hV'0 : 0 ≤ V' := le_trans (hW0 0) (hV' 0)
  have hlim := intervalIntegral_tendsto_integral (μ := volume) hint
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  refine le_of_tendsto' hlim fun n => ?_
  simp only [Function.comp]
  -- os pesos
  set w : ℤ → ℝ := fun j => (1 : ℝ) / (1 + ((j.natAbs : ℕ) : ℝ) ^ 2) with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => by rw [hw]; positivity
  -- cada janela unitária
  have hcada : ∀ j : ℤ, ∫ ξ in (j : ℝ)..(j + 1), ‖psiHat ξ‖ * F ξ
      ≤ 4 * Cpsi * w j * ∫ ξ in (j : ℝ)..(j + 1), F ξ := by
    intro j
    have hj2 : ((j.natAbs : ℕ) : ℝ) ^ 2 = (j : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
      ((continuous_const.mul hFc).intervalIntegrable _ _)
    intro ξ hξ
    have h1 := psiHat_le_janela j hξ
    have h2 : 4 * Cpsi * w j = 4 * Cpsi / (1 + (j : ℝ) ^ 2) := by
      rw [hw]; simp only; rw [hj2]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (hF0 ξ)
  -- a integral de −n a n como soma de janelas
  set a : ℕ → ℝ := fun i => -(n : ℝ) + i with ha
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a) (n := 2 * n)
    (f := fun ξ => ‖psiHat ξ‖ * F ξ) (fun i _ => hcont.intervalIntegrable _ _)
  have ha0 : a 0 = -(n : ℝ) := by simp [ha]
  have ha2 : a (2 * n) = (n : ℝ) := by simp [ha]; ring
  rw [ha0, ha2] at hadj
  rw [← hadj]
  have haj : ∀ i : ℕ, a i = (((-(n : ℤ) + i : ℤ)) : ℝ) := by intro i; rw [ha]; push_cast; ring
  have haj1 : ∀ i : ℕ, a (i + 1) = (((-(n : ℤ) + i : ℤ)) : ℝ) + 1 := by
    intro i; rw [ha]; push_cast; ring
  have hcada' : ∀ i ∈ range (2 * n), ∫ ξ in a i..a (i + 1), ‖psiHat ξ‖ * F ξ
      ≤ 4 * Cpsi * w (-(n : ℤ) + i) * ∫ ξ in (((-(n : ℤ) + i : ℤ)) : ℝ)..((((-(n : ℤ) + i : ℤ)) : ℝ) + 1), F ξ := by
    intro i _
    rw [haj, haj1]
    exact hcada _
  refine (sum_le_sum hcada').trans ?_
  -- reindexa por j = −n + i
  set S : Finset ℤ := (range (2 * n)).image (fun i : ℕ => -(n : ℤ) + i) with hS
  have hinjS : Set.InjOn (fun i : ℕ => -(n : ℤ) + i) (range (2 * n)) := by
    intro i _ i' _ h; simp only at h; omega
  have hreind : ∑ i ∈ range (2 * n), 4 * Cpsi * w (-(n : ℤ) + i) *
        ∫ ξ in (((-(n : ℤ) + i : ℤ)) : ℝ)..((((-(n : ℤ) + i : ℤ)) : ℝ) + 1), F ξ
      = ∑ j ∈ S, 4 * Cpsi * w j * ∫ ξ in (j : ℝ)..(j + 1), F ξ := by
    rw [hS, sum_image (f := fun j : ℤ => 4 * Cpsi * w j * ∫ ξ in (j : ℝ)..(j + 1), F ξ) hinjS]
  rw [hreind, ← sum_filter_add_sum_filter_not S (fun j => j.natAbs ≤ J₀)]
  have p1 : ∑ j ∈ S.filter (fun j => j.natAbs ≤ J₀), 4 * Cpsi * w j * ∫ ξ in (j : ℝ)..(j + 1), F ξ
      ≤ 4 * Cpsi * V * ∑ j ∈ S.filter (fun j => j.natAbs ≤ J₀), w j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have := hV j (mem_filter.mp hj).2
    have h4 : 0 ≤ 4 * Cpsi * w j := by have := hw0 j; positivity
    calc 4 * Cpsi * w j * ∫ ξ in (j : ℝ)..(j + 1), F ξ ≤ 4 * Cpsi * w j * V :=
          mul_le_mul_of_nonneg_left this h4
      _ = 4 * Cpsi * V * w j := by ring
  have p2 : ∑ j ∈ S.filter (fun j => ¬ j.natAbs ≤ J₀), 4 * Cpsi * w j * ∫ ξ in (j : ℝ)..(j + 1), F ξ
      ≤ 4 * Cpsi * V' * ∑ j ∈ S.filter (fun j => ¬ j.natAbs ≤ J₀), w j := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := hV' j
    have h4 : 0 ≤ 4 * Cpsi * w j := by have := hw0 j; positivity
    calc 4 * Cpsi * w j * ∫ ξ in (j : ℝ)..(j + 1), F ξ ≤ 4 * Cpsi * w j * V' :=
          mul_le_mul_of_nonneg_left this h4
      _ = 4 * Cpsi * V' * w j := by ring
  have s1 : ∑ j ∈ S.filter (fun j => j.natAbs ≤ J₀), w j ≤ 6 := by
    have h1 := soma_abs_le (S.filter (fun j => j.natAbs ≤ J₀)) (fun m => (1 : ℝ) / (1 + (m : ℝ) ^ 2))
      (fun m => by positivity)
    have hsub : (S.filter (fun j => j.natAbs ≤ J₀)).image Int.natAbs ⊆ range (J₀ + 1) := by
      intro m hm
      rw [mem_image] at hm
      obtain ⟨j, hj, rfl⟩ := hm
      rw [mem_range]; have := (mem_filter.mp hj).2; omega
    have h2 := (sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)).trans
      (soma_inv_quad_le J₀)
    have e : ∑ j ∈ S.filter (fun j => j.natAbs ≤ J₀), w j
        = ∑ j ∈ S.filter (fun j => j.natAbs ≤ J₀), (1 : ℝ) / (1 + ((j.natAbs : ℕ) : ℝ) ^ 2) := rfl
    rw [e]
    linarith
  have s2 : ∑ j ∈ S.filter (fun j => ¬ j.natAbs ≤ J₀), w j ≤ 4 / ((J₀ : ℝ) + 1) := by
    have h1 := soma_abs_le (S.filter (fun j => ¬ j.natAbs ≤ J₀))
      (fun m => (1 : ℝ) / (1 + (m : ℝ) ^ 2)) (fun m => by positivity)
    have h2 := soma_inv_quad_cauda J₀ (n + 1) ((S.filter (fun j => ¬ j.natAbs ≤ J₀)).image Int.natAbs)
      (by
        intro m hm
        rw [mem_image] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        rw [mem_filter] at hj
        refine ⟨by omega, ?_⟩
        have hjS := hj.1
        rw [hS, mem_image] at hjS
        obtain ⟨i, hi, rfl⟩ := hjS
        rw [mem_range] at hi
        omega)
    have e : ∑ j ∈ S.filter (fun j => ¬ j.natAbs ≤ J₀), w j
        = ∑ j ∈ S.filter (fun j => ¬ j.natAbs ≤ J₀), (1 : ℝ) / (1 + ((j.natAbs : ℕ) : ℝ) ^ 2) := rfl
    rw [e]
    have h3 : (2 : ℝ) * (2 / ((J₀ : ℝ) + 1)) = 4 / ((J₀ : ℝ) + 1) := by ring
    linarith
  have a1 : 4 * Cpsi * V * ∑ j ∈ S.filter (fun j => j.natAbs ≤ J₀), w j ≤ 4 * Cpsi * V * 6 :=
    mul_le_mul_of_nonneg_left s1 (by positivity)
  have a2 : 4 * Cpsi * V' * ∑ j ∈ S.filter (fun j => ¬ j.natAbs ≤ J₀), w j
      ≤ 4 * Cpsi * V' * (4 / ((J₀ : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left s2 (by positivity)
  have e : 4 * Cpsi * V * 6 + 4 * Cpsi * V' * (4 / ((J₀ : ℝ) + 1))
      = Cpsi * (24 * V + 16 / ((J₀ : ℝ) + 1) * V') := by ring
  linarith

/-! ## 4. A troca de variável numa janela -/

theorem janela_xi (Cd : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (ω : ℝ) (j : ℤ) :
    ∫ ξ in (j : ℝ)..(j + 1), ‖Cd (-(2 * Real.pi * a) * (ξ + ω))‖ ^ 2
      = (2 * Real.pi * a)⁻¹ *
          ∫ t in (-(2 * Real.pi * a) * ((j : ℝ) + 1 + ω))..(-(2 * Real.pi * a) * ((j : ℝ) + ω)),
            ‖Cd t‖ ^ 2 := by
  have hc : (2 * Real.pi * a) ≠ 0 := by positivity
  have e : ∀ ξ, -(2 * Real.pi * a) * (ξ + ω) = (-(2 * Real.pi * a)) * ξ + (-(2 * Real.pi * a) * ω) := by
    intro ξ; ring
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_add (fun t => ‖Cd t‖ ^ 2) (neg_ne_zero.mpr hc)]
  rw [intervalIntegral.integral_symm, smul_eq_mul]
  have e1 : -(2 * Real.pi * a) * (j : ℝ) + -(2 * Real.pi * a) * ω = -(2 * Real.pi * a) * ((j : ℝ) + ω) := by
    ring
  have e2 : -(2 * Real.pi * a) * ((j : ℝ) + 1) + -(2 * Real.pi * a) * ω
      = -(2 * Real.pi * a) * ((j : ℝ) + 1 + ω) := by ring
  rw [e1, e2, inv_neg]
  ring

end H1Lichtman

#print axioms H1Lichtman.separacao
#print axioms H1Lichtman.separacao_cota
#print axioms H1Lichtman.psiHat_janelas
#print axioms H1Lichtman.janela_xi
