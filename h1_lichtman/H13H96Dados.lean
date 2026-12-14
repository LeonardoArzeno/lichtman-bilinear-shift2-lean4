/-
# A hipótese h96 só com os parâmetros   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3: `h96_pi` com as cotas dos dados
  (`prod_psH_le`, `famB_cotas`, `massa_inicial`, `Pmax_exp`) já aplicadas.

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `h96_dados` : (hipóteses de `h96_explicita`; K' > 0, 32·4608·2R·D·Y ≤ K'; 0 ≤ λmax, λ_j ≤ λmax em J)
        κ·T_R ≤ #base·cotaMom + cotaV(P^{e₀}, (P+1)^{e₀}, Fc, Q, 100)·(K'+1)·(513·H_s·∏_i(1 + 2Rk/V_i))^{2R},
    com P = e^{2λmax}, e₀ = k(nA+1) + 2Rk, Fc = (nA+1)^k·Y^{1/5} + 2^k·P^k·(nA+1)^{2k}·P^{2k},
    Q = Y^{1/5}·P^{k·nA} + 2·P^{k·nA}·P^{2k}.

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` (Lichtman Cor. 10.1; vem do Lema A.1 de Lü–Wang–Wu); `HipSup`, `Hip` (dados).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman Cor. 10.1, Prop. 10.2 e §11.
-/
import H13CotasDados
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-- **h96 só com os parâmetros**: com `λ_j ≤ λmax` em J e `P = e^{2λmax}`, `e₀ = k(nA+1) + 2R·k`,
`κ·T_R ≤ #base·cotaMom + cotaV(P^{e₀}, (P+1)^{e₀}, Fc, Q, 100)·(K'+1)·(513·H_s·∏_i(1 + 2Rk/V_i))^{2R}`,
`Fc = (nA+1)^k·Y^{1/5} + 2^k·P^k·(nA+1)^{2k}·P^{2k}`, `Q = Y^{1/5}·P^{k·nA} + 2·P^{k·nA}·P^{2k}`. -/
theorem h96_dados {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) (hA0 : 0 < O.A₀) {C θ : ℝ} (hC : Cor101 C θ) (hC0 : 0 ≤ C)
    {Dd : ℝ} (hD : 0 < Dd) {B R : ℕ} (hR : 1 ≤ R) (hB : 2 * R * O.J.card ≤ B)
    (hA2 : 2 ≤ Dd * O.Y * O.M) (hY1 : 1 ≤ O.Y) (hB2 : 2 ≤ O.N) {K : ℕ} (hK : 0 < K)
    {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hδ : 1 / (((2 * R : ℕ) : ℝ) + 1) + Ξ / O.Y ≤ raio O.L O.A₀ O.Y)
    {Pmin : ℝ} (hP0 : 0 < Pmin) (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ Δ)
    (r₀ : ℕ) (hr₀ : r₀ ≤ R)
    {K' : ℕ} (hK' : 0 < K') (hW : 32 * (4608 * ((2 * R : ℕ) : ℝ) * Dd * O.Y) ≤ K')
    {lmax : ℝ} (hl0 : 0 ≤ lmax) (hl : ∀ j ∈ O.J, lam O.α O.x j ≤ lmax) :
    (O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV Dd) (O.Amat O.bomL Dd) R ≤
      ((basePts (Dd * O.Y * O.M) O.N).card : ℝ) * O.cotaMom R B Ξ Λ Pmin Δ r₀ +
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
  set P := Real.exp (2 * lmax) with hPdef
  have hP1 : 1 ≤ P := by rw [hPdef]; exact Real.one_le_exp (by linarith)
  obtain ⟨hPp, hPc⟩ := Pmax_exp hl
  have hY5 : 0 ≤ O.Y ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hpr : ∀ Hh ∈ O.HH Dd (2 * R), (∏ p ∈ psH Hh.2.1 Hh.2.2, (p : ℝ)) ≤
        P ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card) ∧
      (∏ p ∈ psH Hh.2.1 Hh.2.2, ((p : ℝ) + 1)) ≤ (P + 1) ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card) :=
    fun Hh hHh => prod_psH_le (admH_de_HH hHh).1 Hh.2.2 hP1 hPp
  have hmain := h96_pi H HS hV hA0 hC hC0 hD hR hB hA2 hY1 hB2 hK hΞ hδ hP0 hPmin hΛ hlam hΔ0 hΔ
    r₀ hr₀ hK' hW (Pr := P ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card))
    (Pr₁ := (P + 1) ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card)) (by positivity) (by positivity)
    (by positivity) (by positivity) (by norm_num)
    (fun Hh hHh => (hpr Hh hHh).1) (fun Hh hHh => (hpr Hh hHh).2)
    (fun t ht => (famB_cotas HS hY1 ht hP1 hPp hPc).1)
    (fun t ht p hp => (famB_cotas HS hY1 ht hP1 hPp hPc).2 p hp)
  refine le_trans hmain (add_le_add le_rfl ?_)
  have hVpos : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
  have hm := massa_inicial hV
  set mass := ∑ t ∈ O.Tup (O.nA + 1), ∏ i : O.J, ∏ j : Fin (O.nA + 1), (1 / ((t i j : ℝ) + 1))
  set U := O.cotaV C θ Dd (2 * R) K (P ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card))
    ((P + 1) ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card))
    ((O.nA + 1 : ℝ) ^ O.J.card * O.Y ^ (1 / 5 : ℝ) + 2 ^ O.J.card * (P ^ O.J.card *
      ((O.nA + 1 : ℝ) ^ (2 * O.J.card) * (P ^ O.J.card) ^ 2)))
    (O.Y ^ (1 / 5 : ℝ) * P ^ (O.J.card * O.nA) +
      2 * (P ^ (O.J.card * O.nA) * P ^ O.J.card * P ^ O.J.card)) 100
  set W := (513 * O.HsC * ∏ i : O.J, (1 + (((2 * R) * O.J.card : ℕ) : ℝ) / O.Vi i)) ^ (2 * R)
  have hAp : 0 < Dd * O.Y * O.M := by linarith
  have hBp : 0 < O.N := by
    have : (0 : ℝ) < O.N := by linarith
    exact_mod_cast this
  have hU0 : 0 ≤ U := cotaV_nonneg hC0 hY hAp hBp hD.le (by positivity) (by positivity)
    (by positivity) (by positivity) (by norm_num)
  have hW0 : 0 ≤ W := by
    have := HsC_nonneg H.hL hY
    have : 0 ≤ ∏ i : O.J, (1 + (((2 * R) * O.J.card : ℕ) : ℝ) / O.Vi i) :=
      Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
    positivity
  have hκm : (O.V ^ (O.nA + 1))⁻¹ * mass ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hm
  have hK1 : (0 : ℝ) ≤ (K' : ℝ) + 1 := by positivity
  calc (O.V ^ (O.nA + 1))⁻¹ * (U * (((K' : ℝ) + 1) * (mass * W)))
      = U * (((K' : ℝ) + 1) * (((O.V ^ (O.nA + 1))⁻¹ * mass) * W)) := by ring
    _ ≤ U * (((K' : ℝ) + 1) * (1 * W)) := by
        apply mul_le_mul_of_nonneg_left _ hU0
        apply mul_le_mul_of_nonneg_left _ hK1
        exact mul_le_mul_of_nonneg_right hκm hW0
    _ = U * (((K' : ℝ) + 1) * W) := by ring

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.h96_dados
