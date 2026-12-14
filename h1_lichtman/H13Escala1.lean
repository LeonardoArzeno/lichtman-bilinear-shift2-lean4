/-
# Fatos da escala: Σλ_i, a faixa de Y e ν(p)   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Montagem assintótica: os fatos usados ao
  fixar x (L = ln x) e a escala Y = 2^j na faixa em que SminPrim pode não ser zero (H13Suporte).

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `soma_lam_le` : (x ≥ e, J ⊆ [1, nB(α,β,x)]) Σ_{j∈J} λ_j ≤ (ln x)^β.
  * `Y_fatos` : se L^α ≥ 4 e e^{L^α}/4 < Y ≤ e^{2S}, então Y ≥ 1, Y^{−1/5} ≤ 2e^{−L^α/5},
        Y^{−1/2} ≤ 2e^{−L^α/2}, 1/Y ≤ 4e^{−L^α} e Y^{1/5} ≤ e^{2S/5}.
  * `nuP_le` : (λ_i ≥ 100, Λ ≤ λ_i) ν(p) ≤ 3k·e^{−Λ}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * `escala_de_Smin` (H13Suporte) dá a faixa de Y; `aProd_le_exp` (H1Reducao), o argumento de Σλ.
-/
import H13EpsGamma
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-- **Σ_{j∈J} λ_j ≤ (ln x)^β** para J ⊆ [1, nB(α,β,x)] (x ≥ e). -/
theorem soma_lam_le {α β x : ℝ} (hx : Real.exp 1 ≤ x) {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc 1 (nB α β x)) :
    ∑ j ∈ J, lam α x j ≤ (Real.log x) ^ β := by
  set L := Real.log x
  have hL1 : 1 ≤ L := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < L := by linarith
  have hLa : 0 ≤ L ^ α := Real.rpow_nonneg hL0.le α
  have hsum : ∑ j ∈ J, lam α x j ≤ L ^ α * ∑ j ∈ Finset.Icc 1 (nB α β x), (2 : ℝ) ^ (j - 1) := by
    calc ∑ j ∈ J, lam α x j ≤ ∑ j ∈ Finset.Icc 1 (nB α β x), lam α x j :=
          Finset.sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ => by unfold lam; positivity)
      _ = L ^ α * ∑ j ∈ Finset.Icc 1 (nB α β x), (2 : ℝ) ^ (j - 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; unfold lam; ring
  have hB : L ^ α * ∑ j ∈ Finset.Icc 1 (nB α β x), (2 : ℝ) ^ (j - 1) ≤ L ^ β := by
    rcases Nat.eq_zero_or_pos (nB α β x) with h0 | hpos
    · rw [h0]; simp; exact Real.rpow_nonneg hL0.le β
    · have hB1 : (1 : ℝ) ≤ (β - α) * Real.log L / Real.log 2 := by
        have := Nat.floor_pos.mp hpos; exact this
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2B : (2 : ℝ) ^ (nB α β x) ≤ L ^ (β - α) := by
        have hfl : (nB α β x : ℝ) ≤ (β - α) * Real.log L / Real.log 2 :=
          Nat.floor_le (by
            have := (le_div_iff₀ hlog2).mp hB1; positivity)
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos hL0]
        apply Real.exp_le_exp.mpr
        rw [le_div_iff₀ hlog2] at hfl
        linarith
      calc L ^ α * ∑ j ∈ Finset.Icc 1 (nB α β x), (2 : ℝ) ^ (j - 1)
          ≤ L ^ α * 2 ^ (nB α β x) := mul_le_mul_of_nonneg_left (soma_pot_le _) hLa
        _ ≤ L ^ α * L ^ (β - α) := mul_le_mul_of_nonneg_left h2B hLa
        _ = L ^ β := by rw [← Real.rpow_add hL0]; ring_nf
  linarith

/-- **Fatos de Y na faixa** `e^{L^α}/4 < Y ≤ e^{2S}` (L^α ≥ 2). -/
theorem Y_fatos {Y La S : ℝ} (hLa : 4 ≤ La) (hY1 : Real.exp La / 4 < Y) (hY2 : Y ≤ Real.exp (2 * S)) :
    1 ≤ Y ∧ Y ^ (-(0.2 : ℝ)) ≤ 2 * Real.exp (-(La / 5)) ∧
      Y ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.exp (-(La / 2)) ∧ 1 / Y ≤ 4 * Real.exp (-La) ∧
      Y ^ (1 / 5 : ℝ) ≤ Real.exp (2 * S / 5) := by
  have he : 4 ≤ Real.exp La / 2 := by
    have h1 := Real.add_one_le_exp (La / 2)
    have h2 : Real.exp La = Real.exp (La / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : (3 : ℝ) ≤ Real.exp (La / 2) := by linarith
    nlinarith
  have hY0 : 0 < Y := lt_trans (by positivity) hY1
  have hY1' : 1 ≤ Y := by linarith
  have hYlow : Real.exp La / 4 ≤ Y := hY1.le
  have hq0 : 0 < Real.exp La / 4 := by positivity
  -- Y^{−s} ≤ (e^{La}/4)^{−s} = 4^s·e^{−s·La}
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Y ^ (-s) ≤ 4 ^ s * Real.exp (-(s * La)) := by
    intro s hs0 hs1
    calc Y ^ (-s) ≤ (Real.exp La / 4) ^ (-s) := Real.rpow_le_rpow_of_nonpos hq0 hYlow (by linarith)
      _ = 4 ^ s * Real.exp (-(s * La)) := by
          rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
            Real.rpow_neg (by norm_num), Real.exp_neg, div_eq_mul_inv, inv_inv]
          rw [show La * -s = -(s * La) by ring, Real.exp_neg]; ring
  refine ⟨hY1', ?_, ?_, ?_, ?_⟩
  · have h := key 0.2 (by norm_num) (by norm_num)
    have h4 : (4 : ℝ) ^ (0.2 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      calc (2 : ℝ) ^ ((2 : ℝ) * 0.2) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have e : -(0.2 * La) = -(La / 5) := by ring
    rw [e] at h
    calc Y ^ (-(0.2 : ℝ)) ≤ 4 ^ (0.2 : ℝ) * Real.exp (-(La / 5)) := h
      _ ≤ 2 * Real.exp (-(La / 5)) := by gcongr
  · have h := key (1 / 2) (by norm_num) (by norm_num)
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have e : -(1 / 2 * La) = -(La / 2) := by ring
    rw [e, h4] at h
    exact h
  · rw [div_le_iff₀ hY0, Real.exp_neg]
    have : Real.exp La ≤ 4 * Y := by linarith
    have hpos := Real.exp_pos La
    calc (1 : ℝ) = (Real.exp La)⁻¹ * Real.exp La := by field_simp
      _ ≤ (Real.exp La)⁻¹ * (4 * Y) := by gcongr
      _ = 4 * (Real.exp La)⁻¹ * Y := by ring
  · calc Y ^ (1 / 5 : ℝ) ≤ Real.exp (2 * S) ^ (1 / 5 : ℝ) :=
          Real.rpow_le_rpow hY0.le hY2 (by norm_num)
      _ = Real.exp (2 * S / 5) := by rw [← Real.exp_mul]; ring_nf

namespace DadosOp

variable {O : DadosOp}

/-- **ν(p) ≤ 3k·e^{−Λ}** (λ_i ≥ 100 e Λ ≤ λ_i para i ∈ J). -/
theorem nuP_le (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) {Λ : ℝ}
    (hΛ : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i) (p : ℕ) :
    O.nuP p ≤ 3 * O.J.card * Real.exp (-Λ) := by
  unfold nuP
  have hterm : ∀ i ∈ O.J, (if p ∈ Pint O.α O.x i then 1 / (O.Vi i * ((p : ℝ) + 1)) else 0)
      ≤ 3 * Real.exp (-Λ) := by
    intro i hi
    split_ifs with hp
    · have hv := Vi_ge (hl i hi)
      have hv0 : 0 < O.Vi i := lt_of_lt_of_le (by norm_num) hv
      have hp1 : Real.exp Λ < p := lt_of_le_of_lt (Real.exp_le_exp.mpr (hΛ i hi)) (mem_Pint.mp hp).2.1
      have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos _) hp1
      rw [div_le_iff₀ (by positivity), Real.exp_neg]
      have h2 : (Real.exp Λ)⁻¹ * ((p : ℝ) + 1) ≥ 1 := by
        rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]; linarith
      nlinarith [inv_pos.mpr (Real.exp_pos Λ)]
    · positivity
  calc ∑ i ∈ O.J, (if p ∈ Pint O.α O.x i then 1 / (O.Vi i * ((p : ℝ) + 1)) else 0)
      ≤ ∑ _i ∈ O.J, 3 * Real.exp (-Λ) := Finset.sum_le_sum hterm
    _ = 3 * O.J.card * Real.exp (-Λ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.soma_lam_le
#print axioms H1Lichtman.Y_fatos
#print axioms H1Lichtman.DadosOp.nuP_le
