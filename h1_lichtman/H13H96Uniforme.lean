/-
# A hipótese h96 com as cotas uniformes   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3, bloco 2: junta `h96_explicita`,
  `cotaH_le_U` e `soma_CH`.

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cotaU_nonneg` : cotaU ≥ 0.
  * `h96_uniforme` : (hipóteses de `h96_explicita`; K' > 0, 32·4608·2R·D·Y ≤ K'; Pr, Fc, Q, Δb ≥ 0;
    ∏_{psH} p ≤ Pr em HH; #famB(t) ≤ Fc, |q| ≤ Q, |δ| ≤ Δb para t ∈ Tup)
        κ·T_R ≤ #base·cotaMom
              + κ·cotaU·(K'+1)·Σ_{t ∈ Tup^{2R+1}} Σ_g ∏_e (513·Σ_{|n| ≤ ⌈18DY⌉} ‖K(t_e, t_{e+1}, g_e, −n)‖).

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` (Lichtman Cor. 10.1; vem do Lema A.1 de Lü–Wang–Wu); `HipSup`, `Hip` (dados).
  * As cotas Pr, Fc, Q, Δb ficam como hipóteses deste enunciado; saem dos tamanhos de Pint e das
    famílias `fam1`, `fam2`.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman Cor. 10.1, Prop. 10.2 e §11.
-/
import H13SomaCH
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

theorem cotaU_nonneg {C θ Dd : ℝ} (hC0 : 0 ≤ C) {N K : ℕ} (hY : 0 < O.Y)
    (hA : 0 < Dd * O.Y * O.M) (hB : 0 < O.N) (hD : 0 ≤ Dd) {Pr Fc Q Δb : ℝ} (hPr : 0 ≤ Pr)
    (hFc : 0 ≤ Fc) (hQ : 0 ≤ Q) (hΔ : 0 ≤ Δb) : 0 ≤ O.cotaU C θ Dd N K Pr Fc Q Δb := by
  have hB' : (0 : ℝ) < O.N := by exact_mod_cast hB
  have hm : 0 ≤ (min (Dd * O.Y * O.M) (O.N : ℝ)) ^ (-θ) := Real.rpow_nonneg (le_min hA.le hB'.le) _
  have hl : 0 ≤ larg (4608 * N * Dd * O.Y) (Dd * O.Y * O.M) O.N K := by
    unfold larg
    have : 0 ≤ 4608 * (N : ℝ) * Dd * O.Y := by positivity
    positivity
  unfold cotaU
  positivity

/-- **h96 com as cotas uniformes**: `κ·T_R ≤ #base·cotaMom + κ·cotaU·(K'+1)·Σ_{t,g} ∏_e (513·Σ_n ‖K‖)`. -/
theorem h96_uniforme {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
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
    {Pr Fc Q Δb : ℝ} (hPr0 : 0 ≤ Pr) (hFc0 : 0 ≤ Fc) (hQ : 0 ≤ Q) (hΔb : 0 ≤ Δb)
    (hPr : ∀ H ∈ O.HH Dd (2 * R), (∏ p ∈ psH H.2.1 H.2.2, (p : ℝ)) ≤ Pr)
    (hF : ∀ t ∈ O.Tup (O.nA + 1), ((O.famB t).card : ℝ) ≤ Fc)
    (hq : ∀ t ∈ O.Tup (O.nA + 1), ∀ p ∈ O.famB t, |p.1| ≤ Q ∧ |p.2| ≤ Δb) :
    (O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV Dd) (O.Amat O.bomL Dd) R ≤
      ((basePts (Dd * O.Y * O.M) O.N).card : ℝ) * O.cotaMom R B Ξ Λ Pmin Δ r₀ +
        (O.V ^ (O.nA + 1))⁻¹ * (O.cotaU C θ Dd (2 * R) K Pr Fc Q Δb *
          (((K' : ℝ) + 1) * ∑ t ∈ Fintype.piFinset (fun _ : Fin (2 * R + 1) => O.Tup (O.nA + 1)),
            ∑ g : Fin (2 * R) → (O.J → Fin (O.nA + 1)), ∏ e : Fin (2 * R),
              (513 * ∑ n ∈ Finset.Icc (-⌈18 * Dd * O.Y⌉) ⌈18 * Dd * O.Y⌉,
                ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-n)‖))) := by
  have hY : 0 < O.Y := by linarith
  have hAp : 0 < Dd * O.Y * O.M := by linarith
  have hBp : 0 < O.N := by
    have : (0 : ℝ) < O.N := by linarith
    exact_mod_cast this
  have hE := h96_explicita H HS hV hA0 hC hC0 hD hR hB hA2 hY1 hB2 hK hΞ hδ hP0 hPmin hΛ hlam hΔ0
    hΔ r₀ hr₀
  refine le_trans hE (add_le_add le_rfl ?_)
  have hVpos : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
  have hκ0 : 0 ≤ (O.V ^ (O.nA + 1))⁻¹ := by positivity
  apply mul_le_mul_of_nonneg_left _ hκ0
  have hU0 := cotaU_nonneg (θ := θ) (N := 2 * R) (K := K) hC0 hY hAp hBp hD.le hPr0 hFc0 hQ hΔb
  have hW' : 32 * (4608 * ((2 * R : ℕ) : ℝ) * Dd * O.Y) ≤ K' := hW
  have hS := soma_CH HS hY hAp hBp hK' hW'
  calc ∑ H ∈ O.HH Dd (2 * R), ‖O.CH Dd H.2.1 H.2.2 H.1‖ * O.cotaH C θ Dd (2 * R) K H
      ≤ ∑ H ∈ O.HH Dd (2 * R), ‖O.CH Dd H.2.1 H.2.2 H.1‖ * O.cotaU C θ Dd (2 * R) K Pr Fc Q Δb := by
        apply Finset.sum_le_sum
        intro Hh hHh
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have had := admH_de_HH hHh
        exact cotaH_le_U hC0 hY hAp hBp hD.le Hh (hPr Hh hHh) (fun j => hF _ (had.1 j))
          (fun j => hq _ (had.1 j)) hQ hΔb
    _ = O.cotaU C θ Dd (2 * R) K Pr Fc Q Δb * ∑ H ∈ O.HH Dd (2 * R), ‖O.CH Dd H.2.1 H.2.2 H.1‖ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hU0

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.h96_uniforme
