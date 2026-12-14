/-
# A aresta limpa: a forma bilinear do determinante com o corte ψ₁   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean". Sub-etapa 1.3.1 (ferramentas): a economia das arestas
  limpas de Lü–Wang–Wu (arXiv 2610.20242), (4.45)–(4.46): o núcleo ψ₁(det(k,ℓ)/Y)·e(φ·det(k,ℓ)) numa
  caixa [−A, A] × [−B, B], com φ longe das frações de denominador ≤ Q.

DEFINIÇÕES
  LongeRac Q δ φ = para todo 1 ≤ q ≤ Q e todo j ∈ ℤ, |φ − j/q| > δ.
  gramBom A B Q N = (2A+1) + 2(2B/(Q+1) + 1)(3(2A+1) + N(1 + log N)).
  Chat = ∫ |ψ̂₁|.

O QUE ESTÁ PROVADO
  * `denominador_grande`: LongeRac Q δ φ, |ξ| ≤ Ξ, 1/(N+1) + Ξ/Y ≤ δ ⟹ φ + ξ/Y tem aproximação c/d
    reduzida com Q < d ≤ N e |φ + ξ/Y − c/d| ≤ 1/d² (aproximação de Dirichlet).
  * `gramZ_longe`  : nessas condições, gramZ A B (φ + ξ/Y) ≤ gramBom A B Q N.
  * `gramZ_trivial`: gramZ A B ζ ≤ (4B + 1)(2A + 1).
  * `aresta_limpa` : |Σ_{k,ℓ∈R} x(k)y(ℓ)ψ₁(det(k,ℓ)/Y)e(φ det(k,ℓ))|
                       ≤ (Chat·gramBom + (4B+1)(2A+1)·2Cpsi/Ξ)·‖x‖₂‖y‖₂.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; a aproximação de Dirichlet é `Real.exists_rat_abs_sub_le_and_den_le`
    do Mathlib.
-/
import H13Determinante
import H1Fourier
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

open Finset MeasureTheory CircleMethod
open scoped Real

namespace H1Lichtman

theorem ee_eq_stdExp (t : ℝ) : ee t = stdExp t := rfl

/-! ## 1. Denominadores grandes -/

/-- `φ` longe das frações de denominador ≤ Q. -/
def LongeRac (Q : ℕ) (δ φ : ℝ) : Prop := ∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ j : ℤ, δ < |φ - j / q|

theorem denominador_grande {Q N : ℕ} (hN : 1 ≤ N) {δ Ξ Y φ ξ : ℝ} (hY : 0 < Y)
    (hφ : LongeRac Q δ φ) (hξ : |ξ| ≤ Ξ) (hδ : 1 / ((N : ℝ) + 1) + Ξ / Y ≤ δ) :
    ∃ c : ℤ, ∃ d : ℕ, Q < d ∧ d ≤ N ∧ Nat.Coprime c.natAbs d ∧
      |(φ + ξ / Y) - (c : ℝ) / (d : ℝ)| ≤ 1 / (d : ℝ) ^ 2 := by
  obtain ⟨q, hq1, hq2⟩ := Real.exists_rat_abs_sub_le_and_den_le (φ + ξ / Y) (by omega : 0 < N)
  have hd1 : 1 ≤ q.den := q.den_pos
  have hd0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hqcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hqcast] at hq1
  refine ⟨q.num, q.den, ?_, hq2, q.reduced, ?_⟩
  · by_contra hle
    push Not at hle
    have h1 := hφ q.den hd1 hle q.num
    have h2 : |φ - (q.num : ℝ) / q.den| ≤ |(φ + ξ / Y) - (q.num : ℝ) / q.den| + |ξ / Y| := by
      have := abs_sub_le (φ) (φ + ξ / Y) ((q.num : ℝ) / q.den)
      rw [show φ - (φ + ξ / Y) = -(ξ / Y) by ring, abs_neg] at this
      linarith
    have h3 : |(φ + ξ / Y) - (q.num : ℝ) / q.den| ≤ 1 / ((N : ℝ) + 1) := by
      refine hq1.trans ?_
      have hd1r : (1 : ℝ) ≤ q.den := by exact_mod_cast hd1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : |ξ / Y| ≤ Ξ / Y := by
      rw [abs_div, abs_of_pos hY]
      exact div_le_div_of_nonneg_right hξ hY.le
    linarith
  · refine hq1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, sq]
    have : (q.den : ℝ) ≤ N := by exact_mod_cast hq2
    nlinarith

/-! ## 2. Cotas de gramZ -/

/-- `gramBom A B Q N = (2A+1) + 2(2B/(Q+1) + 1)(3(2A+1) + N(1 + log N))`. -/
noncomputable def gramBom (A B Q N : ℕ) : ℝ :=
  (2 * A + 1 : ℝ) + 2 * (((2 * B : ℕ) : ℝ) / ((Q : ℝ) + 1) + 1) *
    (3 * ((2 * A + 1 : ℕ) : ℝ) + N * (1 + Real.log N))

theorem gramZ_longe (A B : ℕ) {Q N : ℕ} (hN : 1 ≤ N) {δ Ξ Y φ ξ : ℝ} (hY : 0 < Y)
    (hφ : LongeRac Q δ φ) (hξ : |ξ| ≤ Ξ) (hδ : 1 / ((N : ℝ) + 1) + Ξ / Y ≤ δ) :
    gramZ A B (φ + ξ / Y) ≤ gramBom A B Q N := by
  obtain ⟨c, d, hQd, hdN, hcop, hap⟩ := denominador_grande hN hY hφ hξ hδ
  have hd1 : 1 ≤ d := by omega
  refine (gramZ_le A B hd1 hcop hap).trans ?_
  unfold gramBom
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hQd' : (Q : ℝ) + 1 ≤ d := by exact_mod_cast hQd
  have hdN' : (d : ℝ) ≤ N := by exact_mod_cast hdN
  have h1 : ((2 * B : ℕ) : ℝ) / d ≤ ((2 * B : ℕ) : ℝ) / ((Q : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hQd'
  have hlog : Real.log d ≤ Real.log N := Real.log_le_log hd0 hdN'
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have h2 : (d : ℝ) * (1 + Real.log d) ≤ N * (1 + Real.log N) :=
    mul_le_mul hdN' (by linarith) (by linarith) (by positivity)
  have h3 : 0 ≤ 3 * ((2 * A + 1 : ℕ) : ℝ) + d * (1 + Real.log d) := by positivity
  have h4 : 0 ≤ ((2 * B : ℕ) : ℝ) / ((Q : ℝ) + 1) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h4, mul_le_mul_of_nonneg_right h1 h3]

theorem gramZ_trivial (A B : ℕ) (ζ : ℝ) :
    gramZ A B ζ ≤ ((4 * B + 1 : ℕ) : ℝ) * ((2 * A + 1 : ℕ) : ℝ) := by
  unfold gramZ
  have hcard : (intervaloZ (2 * B)).card = 4 * B + 1 := by
    unfold intervaloZ
    rw [Int.card_Ico]
    have : (((2 * B : ℕ) : ℤ) + 1 - -((2 * B : ℕ) : ℤ)) = ((4 * B + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, Int.toNat_natCast]
  calc ∑ j ∈ intervaloZ (2 * B), Real.linearExpBound (2 * A + 1) (ζ * j)
      ≤ ∑ j ∈ intervaloZ (2 * B), ((2 * A + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun j _ => Real.linearExpBound_le _ _
    _ = ((4 * B + 1 : ℕ) : ℝ) * ((2 * A + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-! ## 3. A cauda de ψ̂₁ -/

theorem arctan_le_self'' {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have h1 : 0 ≤ Real.arctan x := Real.arctan_nonneg.mpr hx
  have h2 := Real.le_tan h1 (Real.arctan_lt_pi_div_two x)
  rwa [Real.tan_arctan] at h2

theorem integral_inv_um_mais_sq' (a b : ℝ) :
    ∫ x in a..b, (1 + x ^ 2)⁻¹ = Real.arctan b - Real.arctan a := by
  simpa using integral_inv_one_add_sq (a := a) (b := b)

theorem cauda_inv_um_mais_sq {Ξ : ℝ} (hΞ : 0 < Ξ) :
    ∫ ξ in (Set.Icc (-Ξ) Ξ)ᶜ, (1 + ξ ^ 2)⁻¹ ≤ 2 / Ξ := by
  have hsplit := integral_add_compl (measurableSet_Icc (a := -Ξ) (b := Ξ))
    integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -Ξ ≤ Ξ), integral_inv_um_mais_sq',
    Real.arctan_neg] at hsplit
  have h1 := Real.arctan_inv_of_pos hΞ
  have h2 := arctan_le_self'' (inv_nonneg.mpr hΞ.le)
  have h3 : 2 / Ξ = 2 * Ξ⁻¹ := by ring
  linarith

/-- `Chat = ∫ |ψ̂₁|`. -/
noncomputable def Chat : ℝ := ∫ ξ, ‖psiHat ξ‖

theorem cauda_psiHat {Ξ : ℝ} (hΞ : 0 < Ξ) :
    ∫ ξ in (Set.Icc (-Ξ) Ξ)ᶜ, ‖psiHat ξ‖ ≤ Cpsi * (2 / Ξ) := by
  have hint : IntegrableOn (fun ξ : ℝ => Cpsi * (1 + ξ ^ 2)⁻¹) (Set.Icc (-Ξ) Ξ)ᶜ :=
    (integrable_inv_one_add_sq.const_mul Cpsi).integrableOn
  calc ∫ ξ in (Set.Icc (-Ξ) Ξ)ᶜ, ‖psiHat ξ‖
      ≤ ∫ ξ in (Set.Icc (-Ξ) Ξ)ᶜ, Cpsi * (1 + ξ ^ 2)⁻¹ := by
        refine setIntegral_mono psiHat_integravel.norm.integrableOn hint fun ξ => ?_
        have := psiHat_decai ξ
        rw [div_eq_mul_inv] at this
        exact this
    _ = Cpsi * ∫ ξ in (Set.Icc (-Ξ) Ξ)ᶜ, (1 + ξ ^ 2)⁻¹ := integral_const_mul _ _
    _ ≤ Cpsi * (2 / Ξ) := mul_le_mul_of_nonneg_left (cauda_inv_um_mais_sq hΞ) Cpsi_nonneg

/-! ## 4. A aresta limpa -/

/-- O núcleo aberto pela inversão de Fourier de ψ₁. -/
theorem nucleo_fourier {Y : ℝ} (hY : 0 < Y) (φ : ℝ) (t : ℤ) :
    (psi1 ((t : ℝ) / Y) : ℂ) * stdExp (φ * t) =
      ∫ ξ, psiHat ξ * stdExp ((φ + ξ / Y) * t) := by
  have h := Phi_inversao (φ * Y) ((t : ℝ) / Y)
  rw [show φ * Y * ((t : ℝ) / Y) = φ * t by field_simp] at h
  rw [← ee_eq_stdExp, h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  rw [ee_eq_stdExp]
  congr 2
  field_simp
  ring

theorem integravel_termo {Y : ℝ} (φ : ℝ) (t : ℤ) (c : ℂ) :
    Integrable (fun ξ : ℝ => c * (psiHat ξ * stdExp ((φ + ξ / Y) * t))) := by
  refine Integrable.const_mul ?_ c
  refine Integrable.mul_bdd (c := 1) psiHat_integravel ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (continuous_stdExp.comp (by fun_prop)).aestronglyMeasurable
  · rw [norm_stdExp]

/-- A soma com o núcleo ψ₁ como integral de somas exponenciais. -/
theorem soma_fourier (R : Finset (ℤ × ℤ)) (x y : ℤ × ℤ → ℂ) {Y : ℝ} (hY : 0 < Y) (φ : ℝ) :
    ∑ k ∈ R, ∑ ℓ ∈ R, x k * y ℓ * ((psi1 ((detZ k ℓ : ℝ) / Y) : ℂ) * stdExp (φ * detZ k ℓ)) =
      ∫ ξ, psiHat ξ * ∑ k ∈ R, ∑ ℓ ∈ R, x k * y ℓ * stdExp ((φ + ξ / Y) * detZ k ℓ) := by
  have h1 : ∀ k ℓ, x k * y ℓ * ((psi1 ((detZ k ℓ : ℝ) / Y) : ℂ) * stdExp (φ * detZ k ℓ)) =
      ∫ ξ, x k * y ℓ * (psiHat ξ * stdExp ((φ + ξ / Y) * detZ k ℓ)) := by
    intro k ℓ
    rw [nucleo_fourier hY φ (detZ k ℓ), integral_const_mul]
  simp_rw [h1]
  have h2 : ∀ k ∈ R, ∑ ℓ ∈ R, ∫ ξ, x k * y ℓ * (psiHat ξ * stdExp ((φ + ξ / Y) * detZ k ℓ)) =
      ∫ ξ, ∑ ℓ ∈ R, x k * y ℓ * (psiHat ξ * stdExp ((φ + ξ / Y) * detZ k ℓ)) := fun k _ =>
    (integral_finsetSum R fun ℓ _ => integravel_termo φ (detZ k ℓ) (x k * y ℓ)).symm
  rw [Finset.sum_congr rfl h2, ← integral_finsetSum R fun k _ =>
    integrable_finsetSum R fun ℓ _ => integravel_termo φ (detZ k ℓ) (x k * y ℓ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ _ => ?_
  ring

/-- A cota de `gramZ` em `φ + ξ/Y`, com a cauda separada pelo indicador de `|ξ| > Ξ`. -/
theorem gramZ_indicador (A B : ℕ) {Y : ℝ} (hY : 0 < Y) {Q N : ℕ} (hN : 1 ≤ N) {δ Ξ : ℝ}
    (hδ : 1 / ((N : ℝ) + 1) + Ξ / Y ≤ δ) {φ : ℝ} (hφ : LongeRac Q δ φ) (hGb : 0 ≤ gramBom A B Q N)
    (ξ : ℝ) :
    gramZ A B (φ + ξ / Y) ≤ gramBom A B Q N +
      ((4 * B + 1 : ℕ) : ℝ) * ((2 * A + 1 : ℕ) : ℝ) *
        (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun _ => (1 : ℝ)) ξ := by
  by_cases hξ : ξ ∈ (Set.Icc (-Ξ) Ξ)ᶜ
  · rw [Set.indicator_of_mem hξ, mul_one]
    have := gramZ_trivial A B (φ + ξ / Y)
    linarith
  · rw [Set.indicator_of_notMem hξ, mul_zero, add_zero]
    have hξ' : |ξ| ≤ Ξ := by
      simp only [Set.mem_compl_iff, not_not, Set.mem_Icc] at hξ
      exact abs_le.mpr hξ
    exact gramZ_longe A B hN hY hφ hξ' hδ

theorem gramBom_nonneg (A B Q N : ℕ) : 0 ≤ gramBom A B Q N := by
  unfold gramBom
  have hN : 0 ≤ (N : ℝ) * (1 + Real.log N) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · exact mul_nonneg (Nat.cast_nonneg _) (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast h); linarith)
  positivity

/-- **A aresta limpa** ((4.45)–(4.46) de LWW): a forma bilinear com núcleo
`ψ₁(det/Y)·e(φ·det)` é pequena quando `φ` está longe das frações de denominador ≤ Q. -/
theorem aresta_limpa (A B : ℕ) {Y : ℝ} (hY : 0 < Y) {Q N : ℕ} (hN : 1 ≤ N) {δ Ξ : ℝ}
    (hΞ : 0 < Ξ) (hδ : 1 / ((N : ℝ) + 1) + Ξ / Y ≤ δ) {φ : ℝ} (hφ : LongeRac Q δ φ)
    (x y : ℤ × ℤ → ℂ) :
    ‖∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B,
        x k * y ℓ * ((psi1 ((detZ k ℓ : ℝ) / Y) : ℂ) * stdExp (φ * detZ k ℓ))‖ ≤
      (Chat * gramBom A B Q N +
          ((4 * B + 1 : ℕ) : ℝ) * ((2 * A + 1 : ℕ) : ℝ) * (Cpsi * (2 / Ξ))) *
        Real.sqrt (∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2) *
        Real.sqrt (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2) := by
  rw [soma_fourier _ x y hY φ]
  have hnx := Real.sqrt_nonneg (∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2)
  have hny := Real.sqrt_nonneg (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2)
  have hGb0 := gramBom_nonneg A B Q N
  have hsm : MeasurableSet (Set.Icc (-Ξ) Ξ)ᶜ := measurableSet_Icc.compl
  obtain ⟨cx, hcx⟩ : ∃ c, c = Real.sqrt (∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2) *
      Real.sqrt (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2) := ⟨_, rfl⟩
  have hcx0 : 0 ≤ cx := by rw [hcx]; exact mul_nonneg hnx hny
  obtain ⟨Gt, hGt⟩ : ∃ G : ℝ, G = ((4 * B + 1 : ℕ) : ℝ) * ((2 * A + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hGt0 : 0 ≤ Gt := by rw [hGt]; positivity
  have hgint : Integrable (fun ξ => (gramBom A B Q N * cx) * ‖psiHat ξ‖ +
      (Gt * cx) * (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun ξ => ‖psiHat ξ‖) ξ) :=
    (psiHat_integravel.norm.const_mul _).add
      ((psiHat_integravel.norm.indicator hsm).const_mul _)
  have hpont : ∀ ξ, ‖psiHat ξ * ∑ k ∈ intervaloZ A ×ˢ intervaloZ B,
      ∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, x k * y ℓ * stdExp ((φ + ξ / Y) * detZ k ℓ)‖ ≤
      (gramBom A B Q N * cx) * ‖psiHat ξ‖ +
        (Gt * cx) * (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun ξ => ‖psiHat ξ‖) ξ := by
    intro ξ
    rw [norm_mul]
    have hbil := bilinear_det_le A B (φ + ξ / Y) x y
    have hgz := gramZ_indicador A B hY hN hδ hφ hGb0 ξ
    rw [← hGt] at hgz
    have hS : ‖∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B,
        x k * y ℓ * stdExp ((φ + ξ / Y) * detZ k ℓ)‖ ≤
        (gramBom A B Q N + Gt * (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun _ => (1 : ℝ)) ξ) * cx := by
      refine hbil.trans ?_
      rw [hcx, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgz hnx) hny
    have hind : (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun ξ => ‖psiHat ξ‖) ξ =
        ‖psiHat ξ‖ * (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun _ => (1 : ℝ)) ξ := by
      by_cases h : ξ ∈ (Set.Icc (-Ξ) Ξ)ᶜ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [hind]
    calc ‖psiHat ξ‖ * ‖∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B,
          x k * y ℓ * stdExp ((φ + ξ / Y) * detZ k ℓ)‖
        ≤ ‖psiHat ξ‖ *
            ((gramBom A B Q N + Gt * (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun _ => (1 : ℝ)) ξ) * cx) :=
          mul_le_mul_of_nonneg_left hS (norm_nonneg _)
      _ = _ := by ring
  have hint := norm_integral_le_of_norm_le hgint (Filter.Eventually.of_forall hpont)
  have hval : ∫ ξ, ((gramBom A B Q N * cx) * ‖psiHat ξ‖ +
      (Gt * cx) * (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun ξ => ‖psiHat ξ‖) ξ) =
      (gramBom A B Q N * cx) * Chat + (Gt * cx) * ∫ ξ in (Set.Icc (-Ξ) Ξ)ᶜ, ‖psiHat ξ‖ := by
    rw [integral_add (psiHat_integravel.norm.const_mul _)
      ((psiHat_integravel.norm.indicator hsm).const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator hsm]
    rfl
  have hcauda := cauda_psiHat hΞ
  have hGtnn : 0 ≤ Gt * cx := mul_nonneg hGt0 hcx0
  have hfin : (gramBom A B Q N * cx) * Chat + (Gt * cx) * ∫ ξ in (Set.Icc (-Ξ) Ξ)ᶜ, ‖psiHat ξ‖ ≤
      (Chat * gramBom A B Q N + Gt * (Cpsi * (2 / Ξ))) * cx := by
    have := mul_le_mul_of_nonneg_left hcauda hGtnn
    nlinarith [this]
  rw [hGt, hcx] at hfin
  rw [hcx] at hint hval
  rw [hGt] at hint hval
  calc _ ≤ _ := hint
    _ = _ := hval
    _ ≤ _ := hfin
    _ = _ := by ring

end H1Lichtman

#print axioms H1Lichtman.denominador_grande
#print axioms H1Lichtman.gramZ_longe
#print axioms H1Lichtman.aresta_limpa
