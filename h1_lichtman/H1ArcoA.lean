/-
# Os arcos maiores: Smaj como integral em θ   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo escreve a soma dos arcos maiores
  Smaj (definida na sub-etapa 1.1, `H1Decomposicao`) como ∫₀¹ 1_𝔐(θ)·I(θ) dθ, limita |Smaj| por
  med(𝔐 ∩ [0,1])·sup_𝔐 |I|.

DEFINIÇÕES
  Iθ θ        = Σ_{f,g,P,P'} pp·ψ₁(t/Y)·e(θ·fase),  t = a_g·mn − a_f·rs, fase = t + 2a_g − 2a_f.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `Smaj_integral` : Smaj = ∫₀¹ 1_𝔐(θ)·Iθ(θ) dθ.
  * `norm_Smaj_le`  : |Iθ| ≤ B em 𝔐 ∩ [0, 1] ⟹ |Smaj| ≤ B·med(𝔐 ∩ [0, 1]).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1LadoC
import H1Decomposicao
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

namespace Dados

variable (D : Dados)

/-- A integranda em θ dos arcos maiores. -/
noncomputable def Iθ (θ : ℝ) : ℂ :=
  ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
    D.pp f g P P' * ((psi1 ((D.tdet f g P P' : ℝ) / D.Y) : ℂ) *
      ee (θ * (fase (D.tdet f g P P') (aProd f) (aProd g) : ℝ)))

end Dados

theorem intInd_contA {S : Set ℝ} (hS : MeasurableSet S) {F : ℝ → ℂ} (hF : Continuous F) :
    IntervalIntegrable (S.indicator F) volume 0 1 := by
  have h := hF.intervalIntegrable (μ := volume) 0 1
  exact ⟨h.1.indicator hS, h.2.indicator hS⟩

theorem intInt_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, IntervalIntegrable (F i) volume 0 1) :
    IntervalIntegrable (fun θ => ∑ i ∈ s, F i θ) volume 0 1 := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  ext θ
  simp [Finset.sum_apply]

theorem cont_Iθ (D : Dados) : Continuous D.Iθ := by
  unfold Dados.Iθ
  refine continuous_finsetSum _ fun f _ => continuous_finsetSum _ fun g _ =>
    continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun P' _ => ?_
  refine continuous_const.mul (continuous_const.mul ?_)
  exact continuous_ee.comp (by fun_prop)

/-- **Smaj como integral em θ.** -/
theorem Smaj_integral (D : Dados) :
    D.Smaj = ∫ θ in (0 : ℝ)..1, (arcoMaior D.L D.A₀ D.Y).indicator D.Iθ θ := by
  set S := arcoMaior D.L D.A₀ D.Y with hS
  have hSm : MeasurableSet S := arcoMaior_mens _ _ _
  -- cada termo
  have hterm : ∀ f g P P', D.pp f g P P' * D.hmaj f g P P'
      = ∫ θ in (0 : ℝ)..1, S.indicator (fun θ => D.pp f g P P' *
          ((psi1 ((D.tdet f g P P' : ℝ) / D.Y) : ℂ) *
            ee (θ * (fase (D.tdet f g P P') (aProd f) (aProd g) : ℝ)))) θ := by
    intro f g P P'
    unfold Dados.hmaj Hmaj
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Set.indicator]
    split_ifs <;> simp [mul_assoc]
  have hcont : ∀ f g P P', Continuous (fun θ : ℝ => D.pp f g P P' *
      ((psi1 ((D.tdet f g P P' : ℝ) / D.Y) : ℂ) *
        ee (θ * (fase (D.tdet f g P P') (aProd f) (aProd g) : ℝ)))) := by
    intro f g P P'
    exact continuous_const.mul (continuous_const.mul (continuous_ee.comp (by fun_prop)))
  unfold Dados.Smaj
  simp_rw [hterm]
  -- junta as integrais
  have hI : ∀ f g P, IntervalIntegrable (fun θ => ∑ P' ∈ D.caixa, S.indicator (fun θ => D.pp f g P P' *
      ((psi1 ((D.tdet f g P P' : ℝ) / D.Y) : ℂ) *
        ee (θ * (fase (D.tdet f g P P') (aProd f) (aProd g) : ℝ)))) θ) volume 0 1 := by
    intro f g P
    exact intInt_sum _ fun P' _ => intInd_contA hSm (hcont f g P P')
  simp_rw [← intervalIntegral.integral_finsetSum (fun P' _ => intInd_contA hSm (hcont _ _ _ P'))]
  simp_rw [← intervalIntegral.integral_finsetSum (fun P _ => hI _ _ P)]
  have hI2 : ∀ f g, IntervalIntegrable (fun θ => ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
      S.indicator (fun θ => D.pp f g P P' * ((psi1 ((D.tdet f g P P' : ℝ) / D.Y) : ℂ) *
        ee (θ * (fase (D.tdet f g P P') (aProd f) (aProd g) : ℝ)))) θ) volume 0 1 := by
    intro f g
    exact intInt_sum _ fun P _ => hI f g P
  simp_rw [← intervalIntegral.integral_finsetSum (fun g _ => hI2 _ g)]
  have hI3 : ∀ f, IntervalIntegrable (fun θ => ∑ g ∈ Afam D.α D.x D.J, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
      S.indicator (fun θ => D.pp f g P P' * ((psi1 ((D.tdet f g P P' : ℝ) / D.Y) : ℂ) *
        ee (θ * (fase (D.tdet f g P P') (aProd f) (aProd g) : ℝ)))) θ) volume 0 1 := by
    intro f
    exact intInt_sum _ fun g _ => hI2 f g
  rw [← intervalIntegral.integral_finsetSum (fun f _ => hI3 f)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  by_cases h : θ ∈ S
  · simp only [Set.indicator_of_mem h]; rfl
  · simp only [Set.indicator_of_notMem h, Finset.sum_const_zero]

/-- **|Smaj| ≤ B·med(𝔐 ∩ [0,1])**. -/
theorem norm_Smaj_le (D : Dados) {B : ℝ} (hB : 0 ≤ B)
    (hsup : ∀ θ ∈ arcoMaior D.L D.A₀ D.Y, θ ∈ Set.Icc (0 : ℝ) 1 → ‖D.Iθ θ‖ ≤ B) :
    ‖D.Smaj‖ ≤ B * (volume (arcoMaior D.L D.A₀ D.Y ∩ Set.Icc 0 1)).toReal := by
  set S := arcoMaior D.L D.A₀ D.Y with hS
  have hSm : MeasurableSet S := arcoMaior_mens _ _ _
  rw [Smaj_integral]
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := S.indicator D.Iθ) (zero_le_one : (0 : ℝ) ≤ 1)
  refine h1.trans ?_
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖S.indicator D.Iθ θ‖ ≤ S.indicator (fun _ => B) θ := by
    intro θ hθ
    by_cases h : θ ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; exact hsup θ h hθ
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero]
  have hint1 : IntervalIntegrable (fun θ => ‖S.indicator D.Iθ θ‖) volume 0 1 :=
    (intInd_contA hSm (cont_Iθ D)).norm
  have hint2 : IntervalIntegrable (S.indicator (fun _ => B)) volume 0 1 := by
    have h := (continuous_const (y := B)).intervalIntegrable (μ := volume) 0 1
    exact ⟨h.1.indicator hSm, h.2.indicator hSm⟩
  refine (intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hpt).trans ?_
  have hR : ∫ θ in (0 : ℝ)..1, S.indicator (fun _ => B) θ
      = (volume (Set.Ioc (0 : ℝ) 1 ∩ S)).toReal * B := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hSm, setIntegral_const]
    simp [Measure.real]
  rw [hR, mul_comm B]
  apply mul_le_mul_of_nonneg_right _ hB
  have hsub : Set.Ioc (0 : ℝ) 1 ∩ S ⊆ S ∩ Set.Icc 0 1 := by
    intro θ ⟨h1, h2⟩; exact ⟨h2, Set.Ioc_subset_Icc_self h1⟩
  have hfin : volume (S ∩ Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  exact ENNReal.toReal_mono hfin (measure_mono hsub)

end H1Lichtman

#print axioms H1Lichtman.Smaj_integral
#print axioms H1Lichtman.norm_Smaj_le
