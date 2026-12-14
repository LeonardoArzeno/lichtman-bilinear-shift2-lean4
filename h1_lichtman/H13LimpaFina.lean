/-
# A aresta limpa com o denominador de Dirichlet   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". Em `aresta_limpa` (H13Limpa) a constante `gramBom` cota
  separadamente os dois fatores de (2B/d + 1)(3(2A+1) + d(1 + log d)) por Q < d ≤ N, o que deixa o termo
  cruzado (2B/(Q+1))·N(1 + log N). Aqui o produto é expandido antes de usar Q < d ≤ N.

DEFINIÇÕES
  gramBom2 A B Q N = (2A+1) + 2·((2B/(Q+1))·3(2A+1) + 2B(1 + log N) + 3(2A+1) + N(1 + log N)).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `gramZ_longe2` : LongeRac Q δ φ, |ξ| ≤ Ξ e 1/(N+1) + Ξ/Y ≤ δ ⟹ gramZ A B (φ + ξ/Y) ≤ gramBom2 A B Q N.
  * `aresta_limpa2` : |Σ_{k,ℓ∈R} x(k)y(ℓ)ψ₁(det(k,ℓ)/Y)e(φ·det(k,ℓ))|
                         ≤ (Chat·gramBom2 A B Q N + (4B+1)(2A+1)·2Cpsi/Ξ)·‖x‖₂‖y‖₂,
    R = [−A, A] × [−B, B].

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; a aproximação de Dirichlet é a de H13Limpa (`denominador_grande`).
-/
import H13Limpa
import Mathlib.Tactic

open Finset MeasureTheory CircleMethod
open scoped Real

namespace H1Lichtman

/-! ## 1. A constante de Gram com o denominador de Dirichlet -/

/-- `gramBom2 A B Q N = (2A+1) + 2·((2B/(Q+1))·3(2A+1) + 2B(1+log N) + 3(2A+1) + N(1+log N))`. -/
noncomputable def gramBom2 (A B Q N : ℕ) : ℝ :=
  (2 * A + 1 : ℝ) + 2 * (((2 * B : ℕ) : ℝ) / ((Q : ℝ) + 1) * (3 * ((2 * A + 1 : ℕ) : ℝ)) +
    ((2 * B : ℕ) : ℝ) * (1 + Real.log N) + 3 * ((2 * A + 1 : ℕ) : ℝ) + N * (1 + Real.log N))

theorem gramBom2_nonneg (A B Q N : ℕ) : 0 ≤ gramBom2 A B Q N := by
  unfold gramBom2
  have hN : 0 ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast h); linarith
  positivity

/-- `gramZ` em `φ + ξ/Y` com φ longe das frações de denominador ≤ Q: a cota com o denominador `d`
de Dirichlet (Q < d ≤ N), sem o termo cruzado `(B/Q)·N log N`. -/
theorem gramZ_longe2 (A B : ℕ) {Q N : ℕ} (hN : 1 ≤ N) {δ Ξ Y φ ξ : ℝ} (hY : 0 < Y)
    (hφ : LongeRac Q δ φ) (hξ : |ξ| ≤ Ξ) (hδ : 1 / ((N : ℝ) + 1) + Ξ / Y ≤ δ) :
    gramZ A B (φ + ξ / Y) ≤ gramBom2 A B Q N := by
  obtain ⟨c, d, hQd, hdN, hcop, hap⟩ := denominador_grande hN hY hφ hξ hδ
  have hd1 : 1 ≤ d := by omega
  refine (gramZ_le A B hd1 hcop hap).trans ?_
  unfold gramBom2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hQd' : (Q : ℝ) + 1 ≤ d := by exact_mod_cast hQd
  have hdN' : (d : ℝ) ≤ N := by exact_mod_cast hdN
  have h1 : ((2 * B : ℕ) : ℝ) / d ≤ ((2 * B : ℕ) : ℝ) / ((Q : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hQd'
  have hlog : Real.log d ≤ Real.log N := Real.log_le_log hd0 hdN'
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have h2 : (d : ℝ) * (1 + Real.log d) ≤ N * (1 + Real.log N) :=
    mul_le_mul hdN' (by linarith) (by linarith) (by positivity)
  have hA0 : (0 : ℝ) ≤ 3 * ((2 * A + 1 : ℕ) : ℝ) := by positivity
  have hB0 : (0 : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by positivity
  -- (2B/d + 1)(3(2A+1) + d(1+log d)) = (2B/d)·3(2A+1) + 2B(1+log d) + 3(2A+1) + d(1+log d)
  have e : (((2 * B : ℕ) : ℝ) / d + 1) * (3 * ((2 * A + 1 : ℕ) : ℝ) + d * (1 + Real.log d)) =
      ((2 * B : ℕ) : ℝ) / d * (3 * ((2 * A + 1 : ℕ) : ℝ)) + ((2 * B : ℕ) : ℝ) * (1 + Real.log d) +
        3 * ((2 * A + 1 : ℕ) : ℝ) + d * (1 + Real.log d) := by
    field_simp
    ring
  rw [mul_assoc (2 : ℝ), e]
  have h3 : ((2 * B : ℕ) : ℝ) / d * (3 * ((2 * A + 1 : ℕ) : ℝ)) ≤
      ((2 * B : ℕ) : ℝ) / ((Q : ℝ) + 1) * (3 * ((2 * A + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right h1 hA0
  have h4 : ((2 * B : ℕ) : ℝ) * (1 + Real.log d) ≤ ((2 * B : ℕ) : ℝ) * (1 + Real.log N) :=
    mul_le_mul_of_nonneg_left (by linarith) hB0
  linarith

/-- A versão com o indicador da cauda. -/
theorem gramZ_indicador2 (A B : ℕ) {Y : ℝ} (hY : 0 < Y) {Q N : ℕ} (hN : 1 ≤ N) {δ Ξ : ℝ}
    (hδ : 1 / ((N : ℝ) + 1) + Ξ / Y ≤ δ) {φ : ℝ} (hφ : LongeRac Q δ φ)
    (hGb : 0 ≤ gramBom2 A B Q N) (ξ : ℝ) :
    gramZ A B (φ + ξ / Y) ≤ gramBom2 A B Q N +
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
    exact gramZ_longe2 A B hN hY hφ hξ' hδ

/-- **A aresta limpa** com a constante `gramBom2`. -/
theorem aresta_limpa2 (A B : ℕ) {Y : ℝ} (hY : 0 < Y) {Q N : ℕ} (hN : 1 ≤ N) {δ Ξ : ℝ}
    (hΞ : 0 < Ξ) (hδ : 1 / ((N : ℝ) + 1) + Ξ / Y ≤ δ) {φ : ℝ} (hφ : LongeRac Q δ φ)
    (x y : ℤ × ℤ → ℂ) :
    ‖∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B,
        x k * y ℓ * ((psi1 ((detZ k ℓ : ℝ) / Y) : ℂ) * stdExp (φ * detZ k ℓ))‖ ≤
      (Chat * gramBom2 A B Q N +
          ((4 * B + 1 : ℕ) : ℝ) * ((2 * A + 1 : ℕ) : ℝ) * (Cpsi * (2 / Ξ))) *
        Real.sqrt (∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2) *
        Real.sqrt (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2) := by
  rw [soma_fourier _ x y hY φ]
  have hnx := Real.sqrt_nonneg (∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2)
  have hny := Real.sqrt_nonneg (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2)
  have hGb0 := gramBom2_nonneg A B Q N
  have hsm : MeasurableSet (Set.Icc (-Ξ) Ξ)ᶜ := measurableSet_Icc.compl
  obtain ⟨cx, hcx⟩ : ∃ c, c = Real.sqrt (∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2) *
      Real.sqrt (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2) := ⟨_, rfl⟩
  have hcx0 : 0 ≤ cx := by rw [hcx]; exact mul_nonneg hnx hny
  obtain ⟨Gt, hGt⟩ : ∃ G : ℝ, G = ((4 * B + 1 : ℕ) : ℝ) * ((2 * A + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hGt0 : 0 ≤ Gt := by rw [hGt]; positivity
  have hgint : Integrable (fun ξ => (gramBom2 A B Q N * cx) * ‖psiHat ξ‖ +
      (Gt * cx) * (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun ξ => ‖psiHat ξ‖) ξ) :=
    (psiHat_integravel.norm.const_mul _).add
      ((psiHat_integravel.norm.indicator hsm).const_mul _)
  have hpont : ∀ ξ, ‖psiHat ξ * ∑ k ∈ intervaloZ A ×ˢ intervaloZ B,
      ∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, x k * y ℓ * stdExp ((φ + ξ / Y) * detZ k ℓ)‖ ≤
      (gramBom2 A B Q N * cx) * ‖psiHat ξ‖ +
        (Gt * cx) * (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun ξ => ‖psiHat ξ‖) ξ := by
    intro ξ
    rw [norm_mul]
    have hbil := bilinear_det_le A B (φ + ξ / Y) x y
    have hgz := gramZ_indicador2 A B hY hN hδ hφ hGb0 ξ
    rw [← hGt] at hgz
    have hS : ‖∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B,
        x k * y ℓ * stdExp ((φ + ξ / Y) * detZ k ℓ)‖ ≤
        (gramBom2 A B Q N + Gt * (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun _ => (1 : ℝ)) ξ) * cx := by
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
            ((gramBom2 A B Q N + Gt * (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun _ => (1 : ℝ)) ξ) * cx) :=
          mul_le_mul_of_nonneg_left hS (norm_nonneg _)
      _ = _ := by ring
  have hint := norm_integral_le_of_norm_le hgint (Filter.Eventually.of_forall hpont)
  have hval : ∫ ξ, ((gramBom2 A B Q N * cx) * ‖psiHat ξ‖ +
      (Gt * cx) * (Set.Icc (-Ξ) Ξ)ᶜ.indicator (fun ξ => ‖psiHat ξ‖) ξ) =
      (gramBom2 A B Q N * cx) * Chat + (Gt * cx) * ∫ ξ in (Set.Icc (-Ξ) Ξ)ᶜ, ‖psiHat ξ‖ := by
    rw [integral_add (psiHat_integravel.norm.const_mul _)
      ((psiHat_integravel.norm.indicator hsm).const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator hsm]
    rfl
  have hcauda := cauda_psiHat hΞ
  have hGtnn : 0 ≤ Gt * cx := mul_nonneg hGt0 hcx0
  have hfin : (gramBom2 A B Q N * cx) * Chat + (Gt * cx) * ∫ ξ in (Set.Icc (-Ξ) Ξ)ᶜ, ‖psiHat ξ‖ ≤
      (Chat * gramBom2 A B Q N + Gt * (Cpsi * (2 / Ξ))) * cx := by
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

#print axioms H1Lichtman.gramZ_longe2
#print axioms H1Lichtman.aresta_limpa2
