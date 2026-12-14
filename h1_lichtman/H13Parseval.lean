/-
# Fourier no produto: Parseval, Bessel e a redução da aresta limpa   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". Passo da norma assinada da aresta (Lichtman (11.11),
  Lü–Wang–Wu (4.45)–(4.46)): a transformação de Fourier na variável do produto reduz o operador da aresta
  limpa às matrizes de posição c(k,ℓ)·e(θ·n(k,ℓ)), θ nos arcos menores.

DEFINIÇÕES
  nenhuma nova (usa ee(t) = e^{2πit} de H1Nucleos).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `parseval_trig` : ∫₀¹ |Σ_{a∈F} φ(a)·e(θka)|² dθ = Σ_{a∈F} |φ(a)|²   (k ≠ 0).
  * `bessel_trig` : para s mensurável e g contínua,
        Σ_{b∈G} |∫₀¹ 𝟙_s(θ)·e(θkb)·g(θ) dθ|² ≤ ∫₀¹ 𝟙_s(θ)·|g(θ)|² dθ   (k ≠ 0).
  * `reducao_fourier` : se, para todo θ ∈ s, Σ_k |Σ_ℓ c(k,ℓ)e(θ n(k,ℓ))u(ℓ)|² ≤ Λ²Σ_ℓ|u(ℓ)|², então
        Σ_k Σ_{b∈G} |Σ_ℓ Σ_{a∈F} c(k,ℓ)·∫₀¹ 𝟙_s(θ)e(θ(n(k,ℓ) + 2b − 2a))dθ·f(ℓ,a)|² ≤ Λ²·Σ_ℓ Σ_{a∈F}|f(ℓ,a)|².

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * a cota por θ vem de `aresta_limpa2` (H13LimpaFina) na caixa do reticulado.
-/
import H1Separacao
import H13Hermitiano
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

/-! ## 1. Integrabilidade -/

theorem intInd_cont {E : Type*} [NormedAddCommGroup E] {s : Set ℝ} (hs : MeasurableSet s)
    {g : ℝ → E} (hg : Continuous g) : IntervalIntegrable (s.indicator g) volume 0 1 := by
  have h := hg.intervalIntegrable (μ := volume) 0 1
  exact ⟨h.1.indicator hs, h.2.indicator hs⟩

theorem norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem integral_re_01 {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) :
    ∫ θ in (0 : ℝ)..1, (f θ).re = (∫ θ in (0 : ℝ)..1, f θ).re := by
  have h := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hf
  simpa using h

/-! ## 2. Parseval para polinômios trigonométricos -/

/-- **Parseval** com frequências `k·a` (`a ∈ F`, `k ≠ 0`). -/
theorem parseval_trig (F : Finset ℤ) (φ : ℤ → ℂ) {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..1, ‖∑ a ∈ F, φ a * ee (θ * ((k : ℝ) * a))‖ ^ 2 = ∑ a ∈ F, ‖φ a‖ ^ 2 := by
  have hpt : ∀ θ : ℝ, ‖∑ a ∈ F, φ a * ee (θ * ((k : ℝ) * a))‖ ^ 2 =
      (∑ a ∈ F, ∑ a' ∈ F, φ a * (starRingEnd ℂ) (φ a') *
        ee (θ * ((k * (a - a') : ℤ) : ℝ))).re := by
    intro θ
    rw [norm_sq_eq_re, map_sum, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    rw [map_mul, conj_ee]
    have e : θ * ((k * (a - a') : ℤ) : ℝ) = θ * ((k : ℝ) * a) + -(θ * ((k : ℝ) * a')) := by
      push_cast; ring
    rw [e, ee_add]
    ring
  have hint : ∀ a a' : ℤ, IntervalIntegrable
      (fun θ : ℝ => φ a * (starRingEnd ℂ) (φ a') * ee (θ * ((k * (a - a') : ℤ) : ℝ))) volume 0 1 :=
    fun a a' => (continuous_const.mul (continuous_ee.comp (by fun_prop))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun θ : ℝ => ∑ a ∈ F, ∑ a' ∈ F, φ a * (starRingEnd ℂ) (φ a') *
      ee (θ * ((k * (a - a') : ℤ) : ℝ))) volume 0 1 :=
    (continuous_finsetSum _ (fun a _ => continuous_finsetSum _ (fun a' _ =>
      continuous_const.mul (continuous_ee.comp (by fun_prop))))).intervalIntegrable 0 1
  simp_rw [hpt]
  rw [integral_re_01 hint2, intervalIntegral.integral_finsetSum
    (f := fun a θ => ∑ a' ∈ F, φ a * (starRingEnd ℂ) (φ a') * ee (θ * ((k * (a - a') : ℤ) : ℝ)))
    (fun a _ =>
    (continuous_finsetSum _ (fun a' _ => continuous_const.mul
      (continuous_ee.comp (by fun_prop)))).intervalIntegrable 0 1)]
  have hcada : ∀ a ∈ F, ∫ θ in (0 : ℝ)..1, ∑ a' ∈ F, φ a * (starRingEnd ℂ) (φ a') *
      ee (θ * ((k * (a - a') : ℤ) : ℝ)) = φ a * (starRingEnd ℂ) (φ a) := by
    intro a ha
    rw [intervalIntegral.integral_finsetSum (fun a' _ => hint a a')]
    have e2 : ∀ a' ∈ F, ∫ θ in (0 : ℝ)..1, φ a * (starRingEnd ℂ) (φ a') *
        ee (θ * ((k * (a - a') : ℤ) : ℝ)) = if a = a' then φ a * (starRingEnd ℂ) (φ a') else 0 := by
      intro a' _
      rw [intervalIntegral.integral_const_mul, integral_ee_int]
      by_cases h : a = a'
      · rw [if_pos (by rw [h, sub_self, mul_zero]), if_pos h, mul_one]
      · have : k * (a - a') ≠ 0 := mul_ne_zero hk (sub_ne_zero.mpr h)
        rw [if_neg this, if_neg h, mul_zero]
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq F a (fun a' => φ a * (starRingEnd ℂ) (φ a')),
      if_pos ha]
  rw [Finset.sum_congr rfl hcada, Complex.re_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [norm_sq_eq_re]

/-! ## 3. Bessel com um indicador -/

/-- **Bessel**: as frequências `k·b` (`b ∈ G`, `k ≠ 0`) de `𝟙_s·g` têm energia ≤ ∫_s |g|². -/
theorem bessel_trig {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℂ} (hg : Continuous g)
    (G : Finset ℤ) {k : ℤ} (hk : k ≠ 0) :
    ∑ b ∈ G, ‖∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * ((k : ℝ) * b)) * g θ) θ‖ ^ 2
      ≤ ∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ‖g θ‖ ^ 2) θ := by
  set β : ℤ → ℂ := fun b => ∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * ((k : ℝ) * b)) * g θ) θ
    with hβ
  set T : ℝ → ℂ := fun θ => ∑ b ∈ G, (starRingEnd ℂ) (β b) * ee (θ * ((k : ℝ) * b)) with hT
  have hTc : Continuous T := continuous_finsetSum _ (fun b _ =>
    continuous_const.mul (continuous_ee.comp (by fun_prop)))
  have hcont_b : ∀ b : ℤ, Continuous (fun θ : ℝ => ee (θ * ((k : ℝ) * b)) * g θ) :=
    fun b => (continuous_ee.comp (by fun_prop)).mul hg
  -- B como integral
  have hB : ((∑ b ∈ G, ‖β b‖ ^ 2 : ℝ) : ℂ) =
      ∫ θ in (0 : ℝ)..1, s.indicator (fun θ => g θ * T θ) θ := by
    have hpt : ∀ θ : ℝ, s.indicator (fun θ => g θ * T θ) θ =
        ∑ b ∈ G, (starRingEnd ℂ) (β b) * s.indicator (fun θ => ee (θ * ((k : ℝ) * b)) * g θ) θ := by
      intro θ
      by_cases hθ : θ ∈ s
      · simp only [Set.indicator_of_mem hθ, hT, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        ring
      · simp only [Set.indicator_of_notMem hθ, mul_zero, Finset.sum_const_zero]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (fun b _ =>
      (intInd_cont hs (hcont_b b)).const_mul _)]
    push_cast
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [intervalIntegral.integral_const_mul, Complex.conj_mul']
  -- parte real
  have hRe : (∑ b ∈ G, ‖β b‖ ^ 2 : ℝ) =
      ∫ θ in (0 : ℝ)..1, s.indicator (fun θ => (g θ * T θ).re) θ := by
    have h1 := congrArg Complex.re hB
    rw [Complex.ofReal_re] at h1
    rw [h1, ← integral_re_01 (f := fun θ => s.indicator (fun θ => g θ * T θ) θ)
      (intInd_cont hs (hg.mul hTc))]
    congr 1
    funext θ
    by_cases hθ : θ ∈ s
    · simp only [Set.indicator_of_mem hθ]
    · simp only [Set.indicator_of_notMem hθ, Complex.zero_re]
  -- Parseval para T
  have hTT : ∫ θ in (0 : ℝ)..1, ‖T θ‖ ^ 2 = ∑ b ∈ G, ‖β b‖ ^ 2 := by
    have := parseval_trig G (fun b => (starRingEnd ℂ) (β b)) hk
    simp only [Complex.norm_conj] at this
    exact this
  -- a desigualdade pontual
  have hle : ∀ θ ∈ Set.Icc (0 : ℝ) 1, s.indicator (fun θ => (g θ * T θ).re) θ ≤
      s.indicator (fun θ => ‖g θ‖ ^ 2) θ / 2 + ‖T θ‖ ^ 2 / 2 := by
    intro θ _
    by_cases hθ : θ ∈ s
    · simp only [Set.indicator_of_mem hθ]
      have h1 : (g θ * T θ).re ≤ ‖g θ * T θ‖ := Complex.re_le_norm _
      rw [norm_mul] at h1
      nlinarith [sq_nonneg (‖g θ‖ - ‖T θ‖)]
    · simp only [Set.indicator_of_notMem hθ]
      positivity
  have hi1 : IntervalIntegrable (fun θ => s.indicator (fun θ => (g θ * T θ).re) θ) volume 0 1 :=
    intInd_cont hs (Complex.continuous_re.comp (hg.mul hTc))
  have hi2 : IntervalIntegrable (fun θ => s.indicator (fun θ => ‖g θ‖ ^ 2) θ) volume 0 1 :=
    intInd_cont hs (hg.norm.pow 2)
  have hi3 : IntervalIntegrable (fun θ => ‖T θ‖ ^ 2) volume 0 1 :=
    (hTc.norm.pow 2).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hi1
    ((hi2.div_const 2).add (hi3.div_const 2)) hle
  rw [intervalIntegral.integral_add (hi2.div_const 2) (hi3.div_const 2),
    intervalIntegral.integral_div, intervalIntegral.integral_div, hTT, ← hRe] at hmono
  linarith

/-! ## 4. A redução de Fourier no produto -/

/-- **Fourier no produto** (LWW (4.45)–(4.46), deslocamento 2): o operador com núcleo
`c(k,ℓ)·∫_s e(θ(n(k,ℓ) + 2b − 2a)) dθ` em `(posição, produto)` tem norma ≤ Λ se as matrizes
`c(k,ℓ)·e(θ n(k,ℓ))` têm norma ≤ Λ para todo θ ∈ s. -/
theorem reducao_fourier {ι κ : Type*} [Fintype ι] [Fintype κ] {s : Set ℝ} (hs : MeasurableSet s)
    (c : ι → κ → ℂ) (n : ι → κ → ℤ) (G F : Finset ℤ) {Λ : ℝ}
    (hΛ : ∀ θ ∈ s, ∀ u : κ → ℂ,
      ∑ k, ‖∑ ℓ, c k ℓ * ee (θ * n k ℓ) * u ℓ‖ ^ 2 ≤ Λ ^ 2 * ∑ ℓ, ‖u ℓ‖ ^ 2)
    (f : κ → ℤ → ℂ) :
    ∑ k, ∑ b ∈ G, ‖∑ ℓ, ∑ a ∈ F, c k ℓ *
        (∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) *
        f ℓ a‖ ^ 2
      ≤ Λ ^ 2 * ∑ ℓ, ∑ a ∈ F, ‖f ℓ a‖ ^ 2 := by
  set u : ℝ → κ → ℂ := fun θ ℓ => ∑ a ∈ F, f ℓ a * ee (θ * (((-2 : ℤ) : ℝ) * a)) with hu
  set g : ι → ℝ → ℂ := fun k θ => ∑ ℓ, c k ℓ * ee (θ * n k ℓ) * u θ ℓ with hg
  have hucont : ∀ ℓ, Continuous (fun θ => u θ ℓ) := fun ℓ =>
    continuous_finsetSum _ (fun a _ => continuous_const.mul (continuous_ee.comp (by fun_prop)))
  have hgcont : ∀ k, Continuous (g k) := fun k =>
    continuous_finsetSum _ (fun ℓ _ =>
      (continuous_const.mul (continuous_ee.comp (by fun_prop))).mul (hucont ℓ))
  -- (i) a soma interna é uma integral
  have hint : ∀ k (b : ℤ), ∑ ℓ, ∑ a ∈ F, c k ℓ *
      (∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) *
      f ℓ a = ∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * (((2 : ℤ) : ℝ) * b)) * g k θ) θ := by
    intro k b
    have hpt : ∀ θ : ℝ, s.indicator (fun θ => ee (θ * (((2 : ℤ) : ℝ) * b)) * g k θ) θ =
        ∑ ℓ, ∑ a ∈ F, c k ℓ * f ℓ a *
          s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ := by
      intro θ
      by_cases hθ : θ ∈ s
      · simp only [Set.indicator_of_mem hθ, hg, hu, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ℓ _ => Finset.sum_congr rfl (fun a _ => ?_))
        have e : θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ) =
            θ * (((2 : ℤ) : ℝ) * b) + (θ * n k ℓ + θ * (((-2 : ℤ) : ℝ) * a)) := by
          push_cast; ring
        rw [e, ee_add, ee_add]
        ring
      · simp only [Set.indicator_of_notMem hθ, mul_zero, Finset.sum_const_zero]
    simp_rw [hpt]
    have hcI : ∀ (ℓ : κ) (a : ℤ), IntervalIntegrable (fun θ => c k ℓ * f ℓ a *
        s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) volume 0 1 :=
      fun ℓ a => (intInd_cont hs (continuous_ee.comp (by fun_prop))).const_mul _
    have hcI2 : ∀ ℓ : κ, IntervalIntegrable (fun θ => ∑ a ∈ F, c k ℓ * f ℓ a *
        s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) volume 0 1 := by
      intro ℓ
      have heq : (fun θ => ∑ a ∈ F, c k ℓ * f ℓ a *
          s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) =
          s.indicator (fun θ => ∑ a ∈ F, c k ℓ * f ℓ a *
            ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) := by
        funext θ
        by_cases hθ : θ ∈ s
        · simp only [Set.indicator_of_mem hθ]
        · simp only [Set.indicator_of_notMem hθ, mul_zero, Finset.sum_const_zero]
      rw [heq]
      exact intInd_cont hs (continuous_finsetSum _ (fun a _ =>
        continuous_const.mul (continuous_ee.comp (by fun_prop))))
    rw [intervalIntegral.integral_finsetSum (fun ℓ _ => hcI2 ℓ)]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun a _ => hcI ℓ a)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [intervalIntegral.integral_const_mul]
    ring
  -- (ii) Bessel para cada k
  have hbes : ∀ k, ∑ b ∈ G, ‖∑ ℓ, ∑ a ∈ F, c k ℓ *
      (∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) *
      f ℓ a‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ‖g k θ‖ ^ 2) θ := by
    intro k
    simp_rw [hint k]
    exact bessel_trig hs (hgcont k) G (by norm_num)
  -- (iii) soma em k, a cota pontual e Parseval
  have hsumI : ∑ k, ∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ‖g k θ‖ ^ 2) θ =
      ∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ∑ k, ‖g k θ‖ ^ 2) θ := by
    rw [← intervalIntegral.integral_finsetSum (f := fun k θ => s.indicator (fun θ => ‖g k θ‖ ^ 2) θ)
      (fun k _ => intInd_cont hs ((hgcont k).norm.pow 2))]
    congr 1
    funext θ
    by_cases hθ : θ ∈ s
    · simp only [Set.indicator_of_mem hθ]
    · simp only [Set.indicator_of_notMem hθ, Finset.sum_const_zero]
  have hpt2 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, s.indicator (fun θ => ∑ k, ‖g k θ‖ ^ 2) θ ≤
      Λ ^ 2 * ∑ ℓ, ‖u θ ℓ‖ ^ 2 := by
    intro θ _
    by_cases hθ : θ ∈ s
    · simp only [Set.indicator_of_mem hθ, hg]
      exact hΛ θ hθ (u θ)
    · simp only [Set.indicator_of_notMem hθ]
      positivity
  have hiL : IntervalIntegrable (fun θ => s.indicator (fun θ => ∑ k, ‖g k θ‖ ^ 2) θ) volume 0 1 :=
    intInd_cont hs (continuous_finsetSum _ (fun k _ => (hgcont k).norm.pow 2))
  have hiR : IntervalIntegrable (fun θ => Λ ^ 2 * ∑ ℓ, ‖u θ ℓ‖ ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_finsetSum _ (fun ℓ _ => (hucont ℓ).norm.pow 2))).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hiL hiR hpt2
  have hpars : ∫ θ in (0 : ℝ)..1, Λ ^ 2 * ∑ ℓ, ‖u θ ℓ‖ ^ 2 = Λ ^ 2 * ∑ ℓ, ∑ a ∈ F, ‖f ℓ a‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (f := fun ℓ θ => ‖u θ ℓ‖ ^ 2) (fun ℓ _ => ((hucont ℓ).norm.pow 2).intervalIntegrable 0 1)]
    congr 1
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    exact parseval_trig F (f ℓ) (by norm_num)
  calc ∑ k, ∑ b ∈ G, ‖∑ ℓ, ∑ a ∈ F, c k ℓ *
        (∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) *
        f ℓ a‖ ^ 2
      ≤ ∑ k, ∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ‖g k θ‖ ^ 2) θ :=
        Finset.sum_le_sum (fun k _ => hbes k)
    _ = _ := hsumI
    _ ≤ _ := hmono
    _ = _ := hpars

end H1Lichtman

#print axioms H1Lichtman.parseval_trig
#print axioms H1Lichtman.bessel_trig
#print axioms H1Lichtman.reducao_fourier
