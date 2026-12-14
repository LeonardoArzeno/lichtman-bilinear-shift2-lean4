/-
# O deslocamento da reta de integração num retângulo   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "use a GRH da openai para provar a Prop81". Este arquivo leva a integral da
  soma suavizada da reta Re s = 2 para a reta Re s = σ₀ (σ₀ > 1/2), pelo teorema de Cauchy no
  retângulo [σ₀, 2] × [−T, T], e dá a cota da soma suavizada em termos do máximo M de |G| no
  retângulo, onde G é a continuação holomorfa da série de Dirichlet.

DEFINIÇÕES
  Nenhuma nova (usa `peso`, `pesoM` de H1GRHMellin).

O QUE ESTÁ PROVADO
  * `arctan_le_self'`       : arctan x ≤ x para x ≥ 0.
  * `integral_inv_um_mais_sq`: ∫_a^b (1+x²)^{−1} dx = arctan b − arctan a.
  * `soma_suave_le`         : se |a| ≤ 1, G é holomorfa em Re s > 1/2, G = L(a, ·) em Re s > 1,
                              2 ≤ M, |G| ≤ M no retângulo [σ₀, 2] × [−T, T] (1/2 < σ₀ ≤ 2, T ≥ 1),
                              1 ≤ U, 0 < h, U + h ≤ V − h, então
                              |Σ_n a(n) w(n)| ≤ 8 M V^{σ₀+1}/h + 32 M V³/(h T).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; o teorema de Cauchy no retângulo é
    `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` do Mathlib.
-/
import H1GRHMellin
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

open Complex MeasureTheory
open scoped Real

namespace H1Lichtman

theorem arctan_le_self' {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have h1 : 0 ≤ Real.arctan x := Real.arctan_nonneg.mpr hx
  have h2 := Real.le_tan h1 (Real.arctan_lt_pi_div_two x)
  rwa [Real.tan_arctan] at h2

theorem integral_inv_um_mais_sq (a b : ℝ) :
    ∫ x in a..b, (1 + x ^ 2)⁻¹ = Real.arctan b - Real.arctan a := by
  simpa using integral_inv_one_add_sq (a := a) (b := b)

/-- `π − 2·arctan T ≤ 2/T` para `T > 0`. -/
theorem cauda_arctan {T : ℝ} (hT : 0 < T) : π - (Real.arctan T - Real.arctan (-T)) ≤ 2 * T⁻¹ := by
  rw [Real.arctan_neg]
  have h1 := Real.arctan_inv_of_pos hT
  have h2 := arctan_le_self' (inv_nonneg.mpr hT.le)
  linarith

/-- **A cota da soma suavizada pelo deslocamento da reta.** -/
theorem soma_suave_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {G : ℂ → ℂ} {σ₀ M T : ℝ}
    (hσ₀ : 1 / 2 < σ₀) (hσ₀2 : σ₀ ≤ 2)
    (hGd : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hGa : ∀ s : ℂ, 1 < s.re → G s = LSeries a s)
    (hM2 : 2 ≤ M)
    (hM : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → ‖G s‖ ≤ M)
    (hT : 1 ≤ T) {U V h : ℝ} (hU : 1 ≤ U) (hh : 0 < h) (hUV : U + h ≤ V - h) :
    ‖∑' n : ℕ, a n * ((peso U V h n : ℝ) : ℂ)‖ ≤
      8 * M * V ^ (σ₀ + 1) / h + 32 * M * V ^ 3 / (h * T) := by
  have hU0 : 0 < U := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hT0 : 0 < T := by linarith
  have hM0 : 0 ≤ M := by linarith
  set f : ℂ → ℂ := fun s => pesoM U V h s * G s with hf
  have hfd : DifferentiableOn ℂ f {s : ℂ | 1 / 2 < s.re} := by
    have hP := (differentiableOn_pesoM hU0 hh hUV).mono
      (show {s : ℂ | 1 / 2 < s.re} ⊆ {s : ℂ | 0 < s.re} from fun s hs => by
        have : 1 / 2 < s.re := hs
        show 0 < s.re
        linarith)
    exact hP.mul hGd
  have hfc : ContinuousOn f {s : ℂ | 1 / 2 < s.re} := hfd.continuousOn
  have hlinha_c : ∀ σ : ℝ, 1 / 2 < σ → Continuous (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * I)) := by
    intro σ hσ
    have hc : Continuous (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) := by fun_prop
    refine hfc.comp_continuous hc (fun y => ?_)
    show 1 / 2 < ((σ : ℂ) + (y : ℂ) * I).re
    rw [linha_re]; exact hσ
  -- as constantes
  set c₃ : ℝ := 16 * V ^ 3 / h with hc₃
  have hc₃0 : 0 ≤ c₃ := div_nonneg (by positivity) hh.le
  have hV3 : ∀ x : ℝ, x ≤ 2 → V ^ (x + 1) ≤ V ^ 3 := by
    intro x hx
    have := Real.rpow_le_rpow_of_exponent_le hV1 (show x + 1 ≤ ((3 : ℕ) : ℝ) by push_cast; linarith)
    rwa [Real.rpow_natCast] at this
  -- a reta Re s = 2
  have hb2 : ∀ y : ℝ, ‖f ((2 : ℝ) + (y : ℂ) * I)‖ ≤ M * c₃ * (1 + y ^ 2)⁻¹ := by
    intro y
    simp only [hf, norm_mul]
    have h1 := norm_pesoM_le hU0 hh hUV (s := ((2 : ℝ) : ℂ) + (y : ℂ) * I)
      (by rw [linha_re]; norm_num)
    rw [linha_re, linha_im] at h1
    have h1' : ‖pesoM U V h (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ c₃ * (1 + y ^ 2)⁻¹ := by
      refine h1.trans ?_
      rw [hc₃]
      have := hV3 2 le_rfl
      have hy : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
      have : 16 * V ^ ((2 : ℝ) + 1) / h ≤ 16 * V ^ 3 / h :=
        div_le_div_of_nonneg_right (by linarith) hh.le
      exact mul_le_mul_of_nonneg_right this hy
    have h2 : ‖G (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M := by
      rw [hGa _ (by rw [linha_re]; norm_num)]
      have := norm_LSeries_le ha (s := ((2 : ℝ) : ℂ) + (y : ℂ) * I) (by rw [linha_re]; norm_num)
      rw [linha_re] at this
      have e : (1 : ℝ) + 1 / (2 - 1) = 2 := by norm_num
      linarith
    calc ‖pesoM U V h (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖ * ‖G (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (c₃ * (1 + y ^ 2)⁻¹) * M :=
          mul_le_mul h1' h2 (norm_nonneg _) (mul_nonneg hc₃0 (by positivity))
      _ = M * c₃ * (1 + y ^ 2)⁻¹ := by ring
  have hg : Integrable (fun y : ℝ => M * c₃ * (1 + y ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  have hint2 : Integrable (fun y : ℝ => f ((2 : ℝ) + (y : ℂ) * I)) :=
    Integrable.mono' hg (hlinha_c 2 (by norm_num)).aestronglyMeasurable
      (Filter.Eventually.of_forall hb2)
  -- representação
  have hrep := representacao ha hU0 hh hUV (σ := 2) (by norm_num)
  have hline : ∀ y : ℝ, LSeries a (((2 : ℝ) : ℂ) + (y : ℂ) * I) *
      pesoM U V h (((2 : ℝ) : ℂ) + (y : ℂ) * I) = f (((2 : ℝ) : ℂ) + (y : ℂ) * I) := by
    intro y
    simp only [hf]
    rw [hGa _ (by rw [linha_re]; norm_num)]
    ring
  simp_rw [hline] at hrep
  -- separa a reta em [−T, T] e o resto
  have hsplit := integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) hint2
  rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at hsplit
  -- o retângulo
  have hrectD : DifferentiableOn ℂ f
      (Set.uIcc (⟨σ₀, -T⟩ : ℂ).re (⟨2, T⟩ : ℂ).re ×ℂ
        Set.uIcc (⟨σ₀, -T⟩ : ℂ).im (⟨2, T⟩ : ℂ).im) := by
    refine hfd.mono fun s hs => ?_
    rw [Complex.mem_reProdIm] at hs
    have h1 : s.re ∈ Set.uIcc σ₀ 2 := hs.1
    rw [Set.uIcc_of_le hσ₀2] at h1
    show 1 / 2 < s.re
    linarith [h1.1]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨σ₀, -T⟩ : ℂ) (⟨2, T⟩ : ℂ) hrectD
  dsimp only at hrect
  set Bt := ∫ x : ℝ in σ₀..2, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) with hBt
  set Tp := ∫ x : ℝ in σ₀..2, f ((x : ℂ) + ((T : ℝ) : ℂ) * I) with hTp
  set R := ∫ y : ℝ in (-T)..T, f (((2 : ℝ) : ℂ) + (y : ℂ) * I) with hR
  set L := ∫ y : ℝ in (-T)..T, f ((σ₀ : ℂ) + (y : ℂ) * I) with hL
  have hRle : ‖R‖ ≤ ‖L‖ + ‖Bt‖ + ‖Tp‖ := by
    have e : I * R = I * L - Bt + Tp := by
      rw [smul_eq_mul, smul_eq_mul] at hrect
      linear_combination hrect
    have h1 : ‖R‖ = ‖I * R‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    rw [h1, e]
    calc ‖I * L - Bt + Tp‖ ≤ ‖I * L - Bt‖ + ‖Tp‖ := norm_add_le _ _
      _ ≤ ‖I * L‖ + ‖Bt‖ + ‖Tp‖ := by linarith [norm_sub_le (I * L) Bt]
      _ = ‖L‖ + ‖Bt‖ + ‖Tp‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  -- a reta Re s = σ₀
  have hLle : ‖L‖ ≤ M * (16 * V ^ (σ₀ + 1) / h) * π := by
    have hb : ∀ y : ℝ, y ∈ Set.Ioc (-T) T →
        ‖f ((σ₀ : ℂ) + (y : ℂ) * I)‖ ≤ M * (16 * V ^ (σ₀ + 1) / h) * (1 + y ^ 2)⁻¹ := by
      intro y hy
      simp only [hf, norm_mul]
      have h1 := norm_pesoM_le hU0 hh hUV (s := (σ₀ : ℂ) + (y : ℂ) * I)
        (by rw [linha_re]; linarith)
      rw [linha_re, linha_im] at h1
      have h2 := hM ((σ₀ : ℂ) + (y : ℂ) * I) (by rw [linha_re]) (by rw [linha_re]; exact hσ₀2)
        (by rw [linha_im]; exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
      calc ‖pesoM U V h ((σ₀ : ℂ) + (y : ℂ) * I)‖ * ‖G ((σ₀ : ℂ) + (y : ℂ) * I)‖
          ≤ (16 * V ^ (σ₀ + 1) / h * (1 + y ^ 2)⁻¹) * M :=
            mul_le_mul h1 h2 (norm_nonneg _)
              (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hV0.le _)) hh.le)
                (by positivity))
        _ = M * (16 * V ^ (σ₀ + 1) / h) * (1 + y ^ 2)⁻¹ := by ring
    have hgi : IntervalIntegrable (fun y : ℝ => M * (16 * V ^ (σ₀ + 1) / h) * (1 + y ^ 2)⁻¹)
        volume (-T) T := (integrable_inv_one_add_sq.const_mul _).intervalIntegrable
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
      (Filter.Eventually.of_forall hb) hgi
    rw [intervalIntegral.integral_const_mul, integral_inv_um_mais_sq, Real.arctan_neg] at h1
    have hat := Real.arctan_lt_pi_div_two T
    have hK : 0 ≤ M * (16 * V ^ (σ₀ + 1) / h) :=
      mul_nonneg hM0 (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hV0.le _)) hh.le)
    calc ‖L‖ ≤ M * (16 * V ^ (σ₀ + 1) / h) * (Real.arctan T - -Real.arctan T) := h1
      _ ≤ M * (16 * V ^ (σ₀ + 1) / h) * π := mul_le_mul_of_nonneg_left (by linarith) hK
  -- os lados horizontais
  have hhor : ∀ τ : ℝ, |τ| = T →
      ‖∫ x : ℝ in σ₀..2, f ((x : ℂ) + (τ : ℂ) * I)‖ ≤ M * c₃ * T⁻¹ * 2 := by
    intro τ hτ
    have hb : ∀ x ∈ Set.uIoc σ₀ 2, ‖f ((x : ℂ) + (τ : ℂ) * I)‖ ≤ M * c₃ * T⁻¹ := by
      intro x hx
      rw [Set.uIoc_of_le hσ₀2] at hx
      simp only [hf, norm_mul]
      have h1 := norm_pesoM_le hU0 hh hUV (s := (x : ℂ) + (τ : ℂ) * I)
        (by rw [linha_re]; linarith [hx.1])
      rw [linha_re, linha_im] at h1
      have h2 := hM ((x : ℂ) + (τ : ℂ) * I) (by rw [linha_re]; exact hx.1.le)
        (by rw [linha_re]; exact hx.2) (by rw [linha_im]; exact hτ.le)
      have hτ2 : (1 + τ ^ 2)⁻¹ ≤ T⁻¹ := by
        have : τ ^ 2 = T ^ 2 := by rw [← sq_abs, hτ]
        rw [this]
        exact inv_anti₀ hT0 (by nlinarith)
      have h1' : ‖pesoM U V h ((x : ℂ) + (τ : ℂ) * I)‖ ≤ c₃ * T⁻¹ := by
        refine h1.trans ?_
        rw [hc₃]
        have hv := hV3 x hx.2
        have a1 : 16 * V ^ (x + 1) / h ≤ 16 * V ^ 3 / h :=
          div_le_div_of_nonneg_right (by linarith) hh.le
        have a2 : 0 ≤ 16 * V ^ (x + 1) / h :=
          div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hV0.le _)) hh.le
        calc 16 * V ^ (x + 1) / h * (1 + τ ^ 2)⁻¹ ≤ 16 * V ^ 3 / h * T⁻¹ :=
              mul_le_mul a1 hτ2 (by positivity) (by rw [← hc₃]; exact hc₃0)
          _ = 16 * V ^ 3 / h * T⁻¹ := rfl
      calc ‖pesoM U V h ((x : ℂ) + (τ : ℂ) * I)‖ * ‖G ((x : ℂ) + (τ : ℂ) * I)‖
          ≤ (c₃ * T⁻¹) * M := mul_le_mul h1' h2 (norm_nonneg _)
              (mul_nonneg hc₃0 (inv_nonneg.mpr hT0.le))
        _ = M * c₃ * T⁻¹ := by ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    have h2 : |2 - σ₀| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hK : 0 ≤ M * c₃ * T⁻¹ := mul_nonneg (mul_nonneg hM0 hc₃0) (inv_nonneg.mpr hT0.le)
    calc _ ≤ M * c₃ * T⁻¹ * |2 - σ₀| := h1
      _ ≤ M * c₃ * T⁻¹ * 2 := mul_le_mul_of_nonneg_left h2 hK
  have hBle : ‖Bt‖ ≤ M * c₃ * T⁻¹ * 2 := hhor (-T) (by rw [abs_neg, abs_of_pos hT0])
  have hTle : ‖Tp‖ ≤ M * c₃ * T⁻¹ * 2 := hhor T (abs_of_pos hT0)
  -- a cauda
  have htail : ‖∫ y in (Set.Ioc (-T) T)ᶜ, f (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      M * c₃ * (2 * T⁻¹) := by
    have hcompl : ∫ y in (Set.Ioc (-T) T)ᶜ, (1 + y ^ 2)⁻¹ =
        π - (Real.arctan T - Real.arctan (-T)) := by
      have := integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) integrable_inv_one_add_sq
      rw [integral_univ_inv_one_add_sq, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
        integral_inv_um_mais_sq] at this
      linarith
    calc ‖∫ y in (Set.Ioc (-T) T)ᶜ, f (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y in (Set.Ioc (-T) T)ᶜ, ‖f (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in (Set.Ioc (-T) T)ᶜ, M * c₃ * (1 + y ^ 2)⁻¹ :=
          setIntegral_mono hint2.norm.integrableOn hg.integrableOn hb2
      _ = M * c₃ * (π - (Real.arctan T - Real.arctan (-T))) := by
          rw [integral_const_mul, hcompl]
      _ ≤ M * c₃ * (2 * T⁻¹) :=
          mul_le_mul_of_nonneg_left (cauda_arctan hT0) (mul_nonneg hM0 hc₃0)
  -- junta
  have htot : 2 * π * ‖∑' n : ℕ, a n * ((peso U V h n : ℝ) : ℂ)‖ ≤
      M * (16 * V ^ (σ₀ + 1) / h) * π + 6 * (M * c₃ * T⁻¹) := by
    have e1 : 2 * π * ‖∑' n : ℕ, a n * ((peso U V h n : ℝ) : ℂ)‖ =
        ‖2 * (π : ℂ) * ∑' n : ℕ, a n * ((peso U V h n : ℝ) : ℂ)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [e1, hrep, ← hsplit]
    calc ‖R + ∫ y in (Set.Ioc (-T) T)ᶜ, f (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ ‖R‖ + ‖∫ y in (Set.Ioc (-T) T)ᶜ, f (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ M * (16 * V ^ (σ₀ + 1) / h) * π + 6 * (M * c₃ * T⁻¹) := by
          nlinarith [hRle, hLle, hBle, hTle, htail]
  -- divide por 2π
  have hpi3 := Real.pi_gt_three
  have hP : 0 ≤ M * V ^ (σ₀ + 1) / h :=
    div_nonneg (mul_nonneg hM0 (Real.rpow_nonneg hV0.le _)) hh.le
  have hQ : 0 ≤ M * V ^ 3 / (h * T) := div_nonneg (mul_nonneg hM0 (by positivity))
    (mul_nonneg hh.le hT0.le)
  have eP : M * (16 * V ^ (σ₀ + 1) / h) * π = 16 * π * (M * V ^ (σ₀ + 1) / h) := by ring
  have eQ : 6 * (M * c₃ * T⁻¹) = 96 * (M * V ^ 3 / (h * T)) := by
    rw [hc₃]; field_simp; ring
  rw [eP, eQ] at htot
  have e2 : 8 * M * V ^ (σ₀ + 1) / h + 32 * M * V ^ 3 / (h * T) =
      8 * (M * V ^ (σ₀ + 1) / h) + 32 * (M * V ^ 3 / (h * T)) := by ring
  rw [e2]
  set S := ‖∑' n : ℕ, a n * ((peso U V h n : ℝ) : ℂ)‖
  set P := M * V ^ (σ₀ + 1) / h
  set Q := M * V ^ 3 / (h * T)
  nlinarith [mul_nonneg (sub_nonneg.mpr hpi3.le) hQ, Real.pi_pos, norm_nonneg
    (∑' n : ℕ, a n * ((peso U V h n : ℝ) : ℂ))]

end H1Lichtman

#print axioms H1Lichtman.soma_suave_le
