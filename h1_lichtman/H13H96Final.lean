/-
# A hipótese h96 com o truncamento livre na aresta limpa   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". CORREÇÃO: `momento_medio_explicito` (H13H96Explicita) usa
  `hK_explicita2` com o truncamento N = 2R (comprimento do passeio); a hipótese
  1/(N+1) + Ξ/Y ≤ raio = 2L^{A₀}/Y fica impossível para Y grande. Em `norma_limpa` o N é um
  truncamento livre. Aqui ele é o parâmetro Nt, e a cadeia é refeita (`h96_explicita`, `h96_pi`,
  `h96_dados` continuam provados, mas com Nt = 2R).

DEFINIÇÕES
  * `rho2T Nt B Ξ Λ Pmin`, `rhoc2T`, `cotaMomT R Nt B Ξ Λ Pmin Δ r₀` : como rho2, rhoc2, cotaMom,
    com rhoLimpa(Nt, Ξ).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `momento_medio_explicitoT` : (como `momento_medio_explicito`, com Nt ≥ 1 e
    1/(Nt+1) + Ξ/Y ≤ raio) ‖momento_medio(2R, v₀)‖ ≤ cotaMomT.
  * `termo_H_dados` : κ·Σ_H ‖C_H‖·cotaH ≤ cotaV(P^{e₀}, (P+1)^{e₀}, Fc, Q, 100)·(K'+1)·
    (513·H_s·∏_i(1 + 2Rk/V_i))^{2R}  (P = e^{2λmax}).
  * `h96_final` : κ·T_R ≤ #base·cotaMomT + [o lado direito de termo_H_dados].

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` (Lichtman Cor. 10.1; vem do Lema A.1 de Lü–Wang–Wu); `HipSup`, `Hip` (dados).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman Cor. 10.1, Prop. 10.2 e §11.
-/
import H13H96Dados
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

section defsMomT
variable (O : DadosOp)

/-- O quadrado da norma assinada com truncamento livre `Nt` na aresta limpa. -/
noncomputable def rho2T (Nt B : ℕ) (Ξ Λ Pmin : ℝ) : ℝ :=
  max 0 (3 * (O.rhoLimpa Nt Ξ + O.rhoBruto2 B Λ + O.rhoMaior B Pmin))

noncomputable def rhoc2T (Nt B : ℕ) (Ξ Λ Pmin : ℝ) : ℝ :=
  max (O.rho2T Nt B Ξ Λ Pmin) (O.Rcru B * O.Ccru B)

/-- **A cota explícita do momento médio com truncamento livre** (`N = 2R` passos). -/
noncomputable def cotaMomT (R Nt B : ℕ) (Ξ Λ Pmin Δ : ℝ) (r₀ : ℕ) : ℝ :=
  ∑ r ∈ Finset.range r₀, 3 * (((2 * R + 1) * O.K0 : ℕ) : ℝ) ^ (2 * r) *
      (O.rhoc2T Nt B Ξ Λ Pmin ^ r * O.rho2T Nt B Ξ Λ Pmin ^ (R - r))
    + ∑ r ∈ Finset.Icc r₀ ((2 * R + 1) * O.K0),
      3 * (((2 * R + 1) * O.K0 : ℕ) : ℝ) ^ (2 * r) * (O.Rcru B ^ (2 * R) * Δ ^ r)

end defsMomT

theorem rho2T_nonneg (Nt B : ℕ) (Ξ Λ Pmin : ℝ) : 0 ≤ O.rho2T Nt B Ξ Λ Pmin := le_max_left _ _

theorem rho2T_le_rhoc2T (Nt B : ℕ) (Ξ Λ Pmin : ℝ) : O.rho2T Nt B Ξ Λ Pmin ≤ O.rhoc2T Nt B Ξ Λ Pmin :=
  le_max_left _ _

theorem momento_medio_explicitoT {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) (hA0 : 0 < O.A₀) {Dd : ℝ} (hD : 0 < Dd) {B R : ℕ}
    (hR : 1 ≤ R) {Nt : ℕ} (hNt : 1 ≤ Nt) (hDYM : 1 ≤ Dd * O.Y * O.M) (hY1 : 1 ≤ O.Y) {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hδ : 1 / ((Nt : ℝ) + 1) + Ξ / O.Y ≤ raio O.L O.A₀ O.Y)
    {Pmin : ℝ} (hP0 : 0 < Pmin) (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ Δ)
    (r₀ : ℕ) (hr₀ : r₀ ≤ R) (v₀ : ℕ × ℕ) :
    ‖O.momento bwMedio Dd B (2 * R) v₀‖ ≤ O.cotaMomT R Nt B Ξ Λ Pmin Δ r₀ := by
  have hm : ∀ s : O.SM Dd B, 0 ≤ O.medM s.1 := fun s => (medM_pos HS hV s).le
  have hDYM0 : 0 < Dd * O.Y * O.M := by linarith
  set ρ2 := O.rho2T Nt B Ξ Λ Pmin with hρ2
  set ρc2 := O.rhoc2T Nt B Ξ Λ Pmin with hρc2
  have h0 : 0 ≤ ρ2 := rho2T_nonneg Nt B Ξ Λ Pmin
  have h0c : 0 ≤ ρc2 := le_trans h0 (rho2T_le_rhoc2T Nt B Ξ Λ Pmin)
  have hN1 : 1 ≤ Nt := hNt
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
    (Real.sqrt_le_sqrt (rho2T_le_rhoc2T Nt B Ξ Λ Pmin)) hΔ0 (Rcru_nonneg H hV B) hK hKc hAr r₀
    (by omega)
  refine le_trans hmain (le_of_eq ?_)
  unfold cotaMomT
  congr 1
  · refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr' : r < r₀ := Finset.mem_range.mp hr
    have e2 : 2 * R - 2 * r = 2 * (R - r) := by omega
    rw [e2, sqrt_pow_par h0c, sqrt_pow_par h0]
    ring
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    ring


/-- **O termo dos passeios relativos, só com os parâmetros**:
`κ·Σ_H ‖C_H‖·cotaH ≤ cotaV(P^{e₀}, (P+1)^{e₀}, Fc, Q, 100)·(K'+1)·(513·H_s·∏_i(1 + 2Rk/V_i))^{2R}`. -/
theorem termo_H_dados {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {C θ : ℝ} (hC0 : 0 ≤ C)
    {Dd : ℝ} (hD : 0 < Dd) {R : ℕ}
    (hA2 : 2 ≤ Dd * O.Y * O.M) (hY1 : 1 ≤ O.Y) (hB2 : 2 ≤ O.N) (K : ℕ)
    {K' : ℕ} (hK' : 0 < K') (hW : 32 * (4608 * ((2 * R : ℕ) : ℝ) * Dd * O.Y) ≤ K')
    {lmax : ℝ} (hl0 : 0 ≤ lmax) (hl : ∀ j ∈ O.J, lam O.α O.x j ≤ lmax) :
    (O.V ^ (O.nA + 1))⁻¹ * ∑ H ∈ O.HH Dd (2 * R),
        ‖O.CH Dd H.2.1 H.2.2 H.1‖ * O.cotaH C θ Dd (2 * R) K H ≤
      O.cotaV C θ Dd (2 * R) K
          (Real.exp (2 * lmax) ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card))
          ((Real.exp (2 * lmax) + 1) ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card))
          ((O.nA + 1 : ℝ) ^ O.J.card * O.Y ^ (1 / 5 : ℝ) + 2 ^ O.J.card * (Real.exp (2 * lmax) ^ O.J.card *
            ((O.nA + 1 : ℝ) ^ (2 * O.J.card) * (Real.exp (2 * lmax) ^ O.J.card) ^ 2)))
          (O.Y ^ (1 / 5 : ℝ) * Real.exp (2 * lmax) ^ (O.J.card * O.nA) +
            2 * (Real.exp (2 * lmax) ^ (O.J.card * O.nA) * Real.exp (2 * lmax) ^ O.J.card *
              Real.exp (2 * lmax) ^ O.J.card)) 100 *
          (((K' : ℝ) + 1) *
            (513 * O.HsC * ∏ i : O.J, (1 + (((2 * R) * O.J.card : ℕ) : ℝ) / O.Vi i)) ^ (2 * R)) := by
  have hY : 0 < O.Y := by linarith
  have hL : 1 ≤ O.L := H.hL
  have hA0 : 0 < O.A₀ := H.hA₀
  set P := Real.exp (2 * lmax) with hPdef
  have hP1 : 1 ≤ P := by rw [hPdef]; exact Real.one_le_exp (by linarith)
  obtain ⟨hPp, hPc⟩ := Pmax_exp hl
  have hY5 : 0 ≤ O.Y ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hAp : 0 < Dd * O.Y * O.M := by linarith
  have hBp : 0 < O.N := by
    have : (0 : ℝ) < O.N := by linarith
    exact_mod_cast this
  have hVpos : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
  set e₀ := O.J.card * (O.nA + 1) + 2 * R * O.J.card
  set Fc := (O.nA + 1 : ℝ) ^ O.J.card * O.Y ^ (1 / 5 : ℝ) + 2 ^ O.J.card * (P ^ O.J.card *
      ((O.nA + 1 : ℝ) ^ (2 * O.J.card) * (P ^ O.J.card) ^ 2))
  set Q := O.Y ^ (1 / 5 : ℝ) * P ^ (O.J.card * O.nA) +
      2 * (P ^ (O.J.card * O.nA) * P ^ O.J.card * P ^ O.J.card)
  set U := O.cotaV C θ Dd (2 * R) K (P ^ e₀) ((P + 1) ^ e₀) Fc Q 100
  set ρM := ∏ i : O.J, (1 + (((2 * R) * O.J.card : ℕ) : ℝ) / O.Vi i)
  set W := (513 * O.HsC * ρM) ^ (2 * R)
  set mass := ∑ t ∈ O.Tup (O.nA + 1), ∏ i : O.J, ∏ j : Fin (O.nA + 1), (1 / ((t i j : ℝ) + 1))
  have hU0 : 0 ≤ U := cotaV_nonneg hC0 hY hAp hBp hD.le (by positivity) (by positivity)
    (by positivity) (by positivity) (by norm_num)
  have hρM : 0 ≤ ρM := Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
  have hW0 : 0 ≤ W := by have := HsC_nonneg hL hY; positivity
  have hW' : 32 * (4608 * ((2 * R : ℕ) : ℝ) * Dd * O.Y) ≤ K' := hW
  have hS := soma_CH_pi HS hY hAp hBp hK' hW'
  have hN := soma_nas_le hL hA0 hY hD (N := 2 * R) ⌈18 * Dd * O.Y⌉ hρM
    (fun t _ D hDc => linha_memoria H HS hV hD t D hDc)
  have hsum : ∑ Hh ∈ O.HH Dd (2 * R), ‖O.CH Dd Hh.2.1 Hh.2.2 Hh.1‖ * O.cotaH C θ Dd (2 * R) K Hh ≤
      U * (((K' : ℝ) + 1) * (mass * W)) := by
    calc ∑ Hh ∈ O.HH Dd (2 * R), ‖O.CH Dd Hh.2.1 Hh.2.2 Hh.1‖ * O.cotaH C θ Dd (2 * R) K Hh
        ≤ ∑ Hh ∈ O.HH Dd (2 * R), ‖O.CH Dd Hh.2.1 Hh.2.2 Hh.1‖ *
            ((∏ p ∈ psH Hh.2.1 Hh.2.2, (1 / ((p : ℝ) + 1))) * U) := by
          apply Finset.sum_le_sum
          intro Hh hHh
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have had := admH_de_HH hHh
          have hpr := prod_psH_le had.1 Hh.2.2 hP1 hPp
          exact cotaH_le_pi hC0 hY hAp hBp hD.le Hh hpr.1 hpr.2
            (fun j => (famB_cotas HS hY1 (had.1 j) hP1 hPp hPc).1)
            (fun j p hp => (famB_cotas HS hY1 (had.1 j) hP1 hPp hPc).2 p hp) (by positivity) (by norm_num)
      _ = U * ∑ Hh ∈ O.HH Dd (2 * R),
            ‖O.CH Dd Hh.2.1 Hh.2.2 Hh.1‖ * ∏ p ∈ psH Hh.2.1 Hh.2.2, (1 / ((p : ℝ) + 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hU0
          exact le_trans hS (mul_le_mul_of_nonneg_left hN (by positivity))
  have hκm : (O.V ^ (O.nA + 1))⁻¹ * mass ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact massa_inicial hV
  have hκ0 : 0 ≤ (O.V ^ (O.nA + 1))⁻¹ := by positivity
  have hK1 : (0 : ℝ) ≤ (K' : ℝ) + 1 := by positivity
  calc (O.V ^ (O.nA + 1))⁻¹ * ∑ Hh ∈ O.HH Dd (2 * R),
        ‖O.CH Dd Hh.2.1 Hh.2.2 Hh.1‖ * O.cotaH C θ Dd (2 * R) K Hh
      ≤ (O.V ^ (O.nA + 1))⁻¹ * (U * (((K' : ℝ) + 1) * (mass * W))) :=
        mul_le_mul_of_nonneg_left hsum hκ0
    _ = U * (((K' : ℝ) + 1) * (((O.V ^ (O.nA + 1))⁻¹ * mass) * W)) := by ring
    _ ≤ U * (((K' : ℝ) + 1) * (1 * W)) := by
        apply mul_le_mul_of_nonneg_left _ hU0
        apply mul_le_mul_of_nonneg_left _ hK1
        exact mul_le_mul_of_nonneg_right hκm hW0
    _ = U * (((K' : ℝ) + 1) * W) := by ring

/-- **h96 final (truncamento livre)**: `κ·T_R ≤ #base·cotaMomT + cotaV(…)·(K'+1)·(513·H_s·∏(1 + 2Rk/V_i))^{2R}`. -/
theorem h96_final {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {C θ : ℝ} (hC : Cor101 C θ) (hC0 : 0 ≤ C)
    {Dd : ℝ} (hD : 0 < Dd) {B R : ℕ} (hR : 1 ≤ R) (hB : 2 * R * O.J.card ≤ B)
    (hA2 : 2 ≤ Dd * O.Y * O.M) (hY1 : 1 ≤ O.Y) (hB2 : 2 ≤ O.N) {K : ℕ} (hK : 0 < K)
    {Nt : ℕ} (hNt : 1 ≤ Nt) {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hδ : 1 / ((Nt : ℝ) + 1) + Ξ / O.Y ≤ raio O.L O.A₀ O.Y)
    {Pmin : ℝ} (hP0 : 0 < Pmin) (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ Δ)
    (r₀ : ℕ) (hr₀ : r₀ ≤ R)
    {K' : ℕ} (hK' : 0 < K') (hW : 32 * (4608 * ((2 * R : ℕ) : ℝ) * Dd * O.Y) ≤ K')
    {lmax : ℝ} (hl0 : 0 ≤ lmax) (hl : ∀ j ∈ O.J, lam O.α O.x j ≤ lmax) :
    (O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV Dd) (O.Amat O.bomL Dd) R ≤
      ((basePts (Dd * O.Y * O.M) O.N).card : ℝ) * O.cotaMomT R Nt B Ξ Λ Pmin Δ r₀ +
        O.cotaV C θ Dd (2 * R) K
          (Real.exp (2 * lmax) ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card))
          ((Real.exp (2 * lmax) + 1) ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card))
          ((O.nA + 1 : ℝ) ^ O.J.card * O.Y ^ (1 / 5 : ℝ) + 2 ^ O.J.card * (Real.exp (2 * lmax) ^ O.J.card *
            ((O.nA + 1 : ℝ) ^ (2 * O.J.card) * (Real.exp (2 * lmax) ^ O.J.card) ^ 2)))
          (O.Y ^ (1 / 5 : ℝ) * Real.exp (2 * lmax) ^ (O.J.card * O.nA) +
            2 * (Real.exp (2 * lmax) ^ (O.J.card * O.nA) * Real.exp (2 * lmax) ^ O.J.card *
              Real.exp (2 * lmax) ^ O.J.card)) 100 *
          (((K' : ℝ) + 1) *
            (513 * O.HsC * ∏ i : O.J, (1 + (((2 * R) * O.J.card : ℕ) : ℝ) / O.Vi i)) ^ (2 * R)) := by
  have hY : 0 < O.Y := by linarith
  have hA0 : 0 < O.A₀ := H.hA₀
  have hred := h96_reducao hC hC0 HS hV hR hB hY hD.le hA2 hB2 hK
  refine le_trans hred (add_le_add ?_ (termo_H_dados H HS hV hC0 hD hA2 hY1 hB2 K hK' hW hl0 hl))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun v _ => momento_medio_explicitoT H HS hV hA0 hD hR hNt
    (by linarith) hY1 hΞ hδ hP0 hPmin hΛ hlam hΔ0 hΔ r₀ hr₀ v)

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.momento_medio_explicitoT
#print axioms H1Lichtman.DadosOp.h96_final
