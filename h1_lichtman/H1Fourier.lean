/-
# A transformada de Fourier do corte ψ₁   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Este arquivo é a
  peça de Fourier da sub-etapa 1.2 (Proposição 8.2 de Lichtman, arXiv 2611.28392, a partir da
  Proposição 8.1): inversão de Fourier do corte ψ₁ de (6.15), com decaimento quadrático.

DEFINIÇÕES
  psiC u   = ψ₁(u) como número complexo.
  psiHat   = 𝓕 psiC, com 𝓕 f(ξ) = ∫ e(−vξ) f(v) dv (convenção do Mathlib).
  Cpsi     = ∫|ψ₁| + (2π)⁻²·∫|ψ₁''|.

O QUE ESTÁ PROVADO (sem hipótese)
  * `contDiff_psi1`     : ψ₁ é de classe C^n para todo n.
  * `psiHat_decai`      : |ψ̂₁(ξ)| ≤ Cpsi/(1 + ξ²).
  * `psiHat_integravel` : ψ̂₁ é integrável.
  * `psi1_inversao`     : ψ₁(v) = ∫ ψ̂₁(ξ)·e(ξv) dξ.
  * `Phi_inversao`      : ψ₁(v)·e(ωv) = ∫ ψ̂₁(ξ)·e((ξ + ω)v) dξ.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses.
-/
import H1Nucleos
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

open MeasureTheory FourierTransform

namespace H1Lichtman

/-! ## 1. ψ₁ é suave e tem suporte compacto -/

/-- ψ₁ como função complexa. -/
noncomputable def psiC (u : ℝ) : ℂ := (psi1 u : ℂ)

theorem psi1_local_um {x : ℝ} (hx : |x| < 8) : psi1 =ᶠ[nhds x] fun _ => (1 : ℝ) := by
  have h : {y : ℝ | |y| < 8} ∈ nhds x :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  filter_upwards [h] with y hy
  exact psi1_eq_one (le_of_lt hy)

theorem contDiff_psi1 {n : ℕ∞} : ContDiff ℝ n psi1 := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (psi1_local_um (by simp))
  · show ContDiffAt ℝ n (fun u => Real.smoothTransition (9 - |u|)) x
    exact Real.smoothTransition.contDiffAt.comp x (contDiffAt_const.sub (contDiffAt_abs hx))

theorem contDiff_psiC {n : ℕ∞} : ContDiff ℝ n psiC := by
  show ContDiff ℝ n (fun u => Complex.ofRealCLM (psi1 u))
  exact Complex.ofRealCLM.contDiff.comp contDiff_psi1

theorem continuous_psiC : Continuous psiC := (contDiff_psiC (n := 0)).continuous

theorem psiC_suporte : HasCompactSupport psiC := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-9 : ℝ)) (b := 9)) ?_
  intro x hx
  have h9 : 9 ≤ |x| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  simp [psiC, psi1_eq_zero h9]

theorem psiC_iter_suporte (k : ℕ) : HasCompactSupport (iteratedDeriv k psiC) := by
  have h := psiC_suporte.iteratedFDeriv (𝕜 := ℝ) k
  have e : iteratedDeriv k psiC = (fun L => L (fun _ => (1 : ℝ))) ∘ iteratedFDeriv ℝ k psiC := by
    ext x; simp [iteratedDeriv_eq_iteratedFDeriv]
  rw [e]
  exact h.comp_left (by simp)

theorem psiC_iter_integravel (k : ℕ) : Integrable (iteratedDeriv k psiC) :=
  ((contDiff_psiC (n := (k : ℕ∞))).continuous_iteratedDeriv' k).integrable_of_hasCompactSupport
    (psiC_iter_suporte k)

theorem psiC_integravel : Integrable psiC := by
  simpa using psiC_iter_integravel 0

/-! ## 2. A transformada e seu decaimento -/

/-- `ψ̂₁ = 𝓕 ψ₁`. -/
noncomputable def psiHat : ℝ → ℂ := 𝓕 psiC

/-- A constante do decaimento. -/
noncomputable def Cpsi : ℝ :=
  (∫ v, ‖psiC v‖) + ((2 * Real.pi) ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 psiC v‖

theorem Cpsi_nonneg : 0 ≤ Cpsi := by
  unfold Cpsi
  have h1 : 0 ≤ ∫ v, ‖psiC v‖ := integral_nonneg fun _ => norm_nonneg _
  have h2 : 0 ≤ ∫ v, ‖iteratedDeriv 2 psiC v‖ := integral_nonneg fun _ => norm_nonneg _
  positivity

theorem psiHat_decai (ξ : ℝ) : ‖psiHat ξ‖ ≤ Cpsi / (1 + ξ ^ 2) := by
  have h := Real.one_add_pow_mul_norm_fourier_le (f := psiC) (n := 2) contDiff_psiC
    (fun k _ => psiC_iter_integravel k) ξ
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  rw [le_div_iff₀ hpos, mul_comm]
  simpa [sq_abs, psiHat, Cpsi] using h

theorem continuous_psiHat : Continuous psiHat :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) psiC_integravel

theorem psiHat_integravel : Integrable psiHat := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul Cpsi)
    continuous_psiHat.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  rw [← div_eq_mul_inv]
  exact psiHat_decai ξ

/-! ## 3. A inversão -/

theorem ee_eq_fourierChar (t : ℝ) : ee t = ((Real.fourierChar t : Circle) : ℂ) := by
  rw [Real.fourierChar_apply, ee]
  congr 1
  push_cast
  ring

/-- **Inversão de Fourier para ψ₁.** -/
theorem psi1_inversao (v : ℝ) : (psi1 v : ℂ) = ∫ ξ, psiHat ξ * ee (ξ * v) := by
  have h := continuous_psiC.fourierInv_fourier_eq psiC_integravel psiHat_integravel
  have hv := congrFun h v
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq] at hv
  rw [show (psi1 v : ℂ) = psiC v from rfl, ← hv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  rw [ee_eq_fourierChar, mul_comm]
  congr 3
  ring

/-- **O núcleo modulado** `Φ_ω(v) = ψ₁(v)·e(ωv)`. -/
theorem Phi_inversao (ω v : ℝ) :
    (psi1 v : ℂ) * ee (ω * v) = ∫ ξ, psiHat ξ * ee ((ξ + ω) * v) := by
  rw [psi1_inversao v, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  rw [mul_assoc]
  congr 1
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end H1Lichtman

#print axioms H1Lichtman.contDiff_psi1
#print axioms H1Lichtman.psiHat_decai
#print axioms H1Lichtman.psiHat_integravel
#print axioms H1Lichtman.psi1_inversao
#print axioms H1Lichtman.Phi_inversao
