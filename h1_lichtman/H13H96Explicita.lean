/-
# A hipótese h96 com o momento médio explícito   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3, bloco 1: o termo do momento médio em
  `h96_reducao` fica limitado pelas três cotas de aresta já provadas (`hK_explicita2`,
  `norma_crua`, `linha_prescrita`) através de `momento_medio_le`.

DEFINIÇÕES
  * `rho2 R B Ξ Λ Pmin  = max 0 (3·(ρ_limpa(2R, Ξ) + ρ_crua2(B, Λ) + ρ_maior(B, Pmin)))`.
  * `rhoc2 R B Ξ Λ Pmin = max rho2 (Rcru(B)·Ccru(B))`.
  * `cotaMom R B Ξ Λ Pmin Δ r₀ =
       Σ_{r < r₀} 3·M^{2r}·rhoc2^r·rho2^{R−r} + Σ_{r₀ ≤ r ≤ M} 3·M^{2r}·Rcru(B)^{2R}·Δ^r`,
    com M = (2R+1)·K0.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `momento_medio_explicito` : (Hip, HipSup, V_i > 0, A₀ > 0, D > 0, R ≥ 1, D·Y·M ≥ 1, Y ≥ 1,
    Ξ > 0, 1/(2R+1) + Ξ/Y ≤ raio, primos de Pint ≥ Pmin > 0, 1 ≤ Λ ≤ lam_i, 0 ≤ ν_p ≤ Δ, r₀ ≤ R)
        ‖momento_medio(2R, v₀)‖ ≤ cotaMom, para toda base v₀.
  * `h96_explicita` : (as hipóteses acima, mais Cor101 C θ, C ≥ 0, B ≥ 2R·|J|, D·Y·M ≥ 2,
    N_y ≥ 2, K ≥ 1)
        κ·T_R ≤ #base·cotaMom + κ·Σ_{H ∈ HH} ‖C_H‖·cotaH(H),   κ = V^{−(nA+1)}.

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` (Lichtman Cor. 10.1; vem do Lema A.1 de Lü–Wang–Wu); `HipSup`, `Hip` (dados).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman Cor. 10.1, (11.11)–(11.15) e §11.
-/
import H13H96Reducao
import H13CruaRefinada
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

section defsMom
variable (O : DadosOp)

/-- O quadrado da norma assinada, truncado em 0. -/
noncomputable def rho2 (R B : ℕ) (Ξ Λ Pmin : ℝ) : ℝ :=
  max 0 (3 * (O.rhoLimpa (2 * R) Ξ + O.rhoBruto2 B Λ + O.rhoMaior B Pmin))

/-- O quadrado da norma crua (com a assinada embaixo). -/
noncomputable def rhoc2 (R B : ℕ) (Ξ Λ Pmin : ℝ) : ℝ :=
  max (O.rho2 R B Ξ Λ Pmin) (O.Rcru B * O.Ccru B)

/-- **A cota explícita do momento médio** (lado direito de `momento_medio_le` com `N = 2R`). -/
noncomputable def cotaMom (R B : ℕ) (Ξ Λ Pmin Δ : ℝ) (r₀ : ℕ) : ℝ :=
  ∑ r ∈ Finset.range r₀, 3 * (((2 * R + 1) * O.K0 : ℕ) : ℝ) ^ (2 * r) *
      (O.rhoc2 R B Ξ Λ Pmin ^ r * O.rho2 R B Ξ Λ Pmin ^ (R - r))
    + ∑ r ∈ Finset.Icc r₀ ((2 * R + 1) * O.K0),
      3 * (((2 * R + 1) * O.K0 : ℕ) : ℝ) ^ (2 * r) * (O.Rcru B ^ (2 * R) * Δ ^ r)

end defsMom

theorem rho2_nonneg (R B : ℕ) (Ξ Λ Pmin : ℝ) : 0 ≤ O.rho2 R B Ξ Λ Pmin := le_max_left _ _

theorem rho2_le_rhoc2 (R B : ℕ) (Ξ Λ Pmin : ℝ) : O.rho2 R B Ξ Λ Pmin ≤ O.rhoc2 R B Ξ Λ Pmin :=
  le_max_left _ _

theorem sqrt_pow_par {x : ℝ} (hx : 0 ≤ x) (r : ℕ) : Real.sqrt x ^ (2 * r) = x ^ r := by
  rw [pow_mul, Real.sq_sqrt hx]

/-- **O momento médio, explícito**: `momento_medio_le` com as três cotas de aresta provadas
(`hK_explicita2`, `norma_crua`, `linha_prescrita`). -/
theorem momento_medio_explicito {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) (hA0 : 0 < O.A₀) {Dd : ℝ} (hD : 0 < Dd) {B R : ℕ}
    (hR : 1 ≤ R) (hDYM : 1 ≤ Dd * O.Y * O.M) (hY1 : 1 ≤ O.Y) {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hδ : 1 / (((2 * R : ℕ) : ℝ) + 1) + Ξ / O.Y ≤ raio O.L O.A₀ O.Y)
    {Pmin : ℝ} (hP0 : 0 < Pmin) (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ Δ)
    (r₀ : ℕ) (hr₀ : r₀ ≤ R) (v₀ : ℕ × ℕ) :
    ‖O.momento bwMedio Dd B (2 * R) v₀‖ ≤ O.cotaMom R B Ξ Λ Pmin Δ r₀ := by
  have hm : ∀ s : O.SM Dd B, 0 ≤ O.medM s.1 := fun s => (medM_pos HS hV s).le
  have hDYM0 : 0 < Dd * O.Y * O.M := by linarith
  set ρ2 := O.rho2 R B Ξ Λ Pmin with hρ2
  set ρc2 := O.rhoc2 R B Ξ Λ Pmin with hρc2
  have h0 : 0 ≤ ρ2 := rho2_nonneg R B Ξ Λ Pmin
  have h0c : 0 ≤ ρc2 := le_trans h0 (rho2_le_rhoc2 R B Ξ Λ Pmin)
  have hN1 : 1 ≤ 2 * R := by omega
  have hK : ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.transM bwMedio Dd s.1 c s'.1) u)
        ≤ Real.sqrt ρ2 ^ 2 * norma2 (fun s => O.medM s.1) u := by
    intro u
    rw [Real.sq_sqrt h0]
    refine le_trans (hK_explicita2 H HS hV hD hDYM hY1 hN1 hΞ hδ hP0 hPmin hΛ hlam u) ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norma2_nonneg hm u)
  have hKc : ∀ (χ : O.SM Dd B → O.Escolha → O.SM Dd B → ℂ), (∀ s c s', ‖χ s c s'‖ ≤ 1) →
      ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
        (opK (fun s c s' => O.transM bwMedio Dd s.1 c s'.1 * χ s c s') u)
          ≤ Real.sqrt ρc2 ^ 2 * norma2 (fun s => O.medM s.1) u := by
    intro χ hχ u
    rw [Real.sq_sqrt h0c]
    refine le_trans (norma_crua H HS hV hA0 hD hDYM0 χ hχ u) ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norma2_nonneg hm u)
  have hAr := linha_prescrita H HS hV hA0 hD (B := B) (N := 2 * R) hDYM0 hΔ0 hΔ
  have hmain := momento_medio_le HS hV v₀ (Real.sqrt_nonneg ρ2)
    (Real.sqrt_le_sqrt (rho2_le_rhoc2 R B Ξ Λ Pmin)) hΔ0 (Rcru_nonneg H hV B) hK hKc hAr r₀
    (by omega)
  refine le_trans hmain (le_of_eq ?_)
  unfold cotaMom
  congr 1
  · refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr' : r < r₀ := Finset.mem_range.mp hr
    have e2 : 2 * R - 2 * r = 2 * (R - r) := by omega
    rw [e2, sqrt_pow_par h0c, sqrt_pow_par h0]
    ring
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    ring

/-- **h96 explícita**: κ·T_R ≤ #base·cotaMom + κ·Σ_H ‖C_H‖·cotaH. -/
theorem h96_explicita {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) (hA0 : 0 < O.A₀) {C θ : ℝ} (hC : Cor101 C θ) (hC0 : 0 ≤ C)
    {Dd : ℝ} (hD : 0 < Dd) {B R : ℕ} (hR : 1 ≤ R) (hB : 2 * R * O.J.card ≤ B)
    (hA2 : 2 ≤ Dd * O.Y * O.M) (hY1 : 1 ≤ O.Y) (hB2 : 2 ≤ O.N) {K : ℕ} (hK : 0 < K)
    {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hδ : 1 / (((2 * R : ℕ) : ℝ) + 1) + Ξ / O.Y ≤ raio O.L O.A₀ O.Y)
    {Pmin : ℝ} (hP0 : 0 < Pmin) (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ Δ)
    (r₀ : ℕ) (hr₀ : r₀ ≤ R) :
    (O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV Dd) (O.Amat O.bomL Dd) R ≤
      ((basePts (Dd * O.Y * O.M) O.N).card : ℝ) * O.cotaMom R B Ξ Λ Pmin Δ r₀ +
        (O.V ^ (O.nA + 1))⁻¹ * ∑ H ∈ O.HH Dd (2 * R),
          ‖O.CH Dd H.2.1 H.2.2 H.1‖ * O.cotaH C θ Dd (2 * R) K H := by
  have hred := h96_reducao hC hC0 HS hV hR hB (by linarith) hD.le hA2 hB2 hK
  refine le_trans hred (add_le_add ?_ le_rfl)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans (Finset.sum_le_sum (fun v _ => momento_medio_explicito H HS hV hA0 hD hR
    (by linarith) hY1 hΞ hδ hP0 hPmin hΛ hlam hΔ0 hΔ r₀ hr₀ v)) le_rfl

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.momento_medio_explicito
#print axioms H1Lichtman.DadosOp.h96_explicita
