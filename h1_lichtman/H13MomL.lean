/-
# O momento médio em potências de L   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Montagem assintótica: os dois termos de
  `cotaMomT_simples` (H13MomSimples) ficam ≤ L^{−2R·A₁}/3 cada um.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado; L ≥ 1)
  * `termo1_le` : se 2r₀ ≤ R, (c₂+2)r₀ ≤ R, 2304·r₀ ≤ L², ε ≤ L^{−(4A₁+8)} e Z²Γ ≤ L^{c₂+2},
        então 768·r₀·(Z²Γ)^{r₀}·ε^{R−r₀} ≤ L^{−2RA₁}/3.
  * `termo2_le` : se Z ≤ L, Γ ≤ L^{c₂}, Z²Δ ≤ e^{−L^α/2} e
        (2R(c₂+A₁)+2)·ln L + ln 4608 ≤ r₀·L^α/2, então 768·(Z+1)·Γ^{2R}·(Z²Δ)^{r₀} ≤ L^{−2RA₁}/3.
  * `cotaMomT_L` : com as hipóteses das duas anteriores e as de `cotaMomT_simples`,
        256·cotaMomT ≤ (2/3)·L^{−2R·A₁}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados (verificadas para L grande no arquivo do regime).

DE ONDE VÊM AS HIPÓTESES
  * R = ⌊L^{1/2}⌋, r₀ = ⌊L^{(1−α)/2}⌋, ε = L^{−(4A₁+8)}, Γ = L^{c₂}: as escolhas do regime.
-/
import H13Prop91H96
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-- **Primeiro termo do momento em potências de L**: com `2r₀ ≤ R`, `(c₂+2)·r₀ ≤ R`,
`2304·r₀ ≤ L²`, `ε ≤ L^{−(4A₁+8)}` e `Z²Γ ≤ L^{c₂+2}`:
`768·r₀·(Z²Γ)^{r₀}·ε^{R−r₀} ≤ L^{−2R·A₁}/3`. -/
theorem termo1_le {L ε X : ℝ} (hL : 1 ≤ L) {R r₀ : ℕ} (hR : 1 ≤ R) (h2r : 2 * r₀ ≤ R)
    {A₁ c₂ : ℝ} (hA₁ : 0 ≤ A₁) (hc₂ : 0 ≤ c₂) (hcr : (c₂ + 2) * r₀ ≤ R)
    (hr₀L : 2304 * (r₀ : ℝ) ≤ L ^ (2 : ℝ)) (hε0 : 0 ≤ ε) (hε : ε ≤ L ^ (-(4 * A₁ + 8)))
    (hX0 : 0 ≤ X) (hX : X ≤ L ^ (c₂ + 2)) :
    768 * r₀ * X ^ r₀ * ε ^ (R - r₀) ≤ L ^ (-(2 * R * A₁)) / 3 := by
  have hL0 : 0 < L := by linarith
  have hRr : ((R - r₀ : ℕ) : ℝ) = (R : ℝ) - r₀ := by
    rw [Nat.cast_sub (by omega)]
  have h1 : X ^ r₀ ≤ L ^ ((c₂ + 2) * r₀) := by
    rw [Real.rpow_mul_natCast hL0.le]
    exact pow_le_pow_left₀ hX0 hX _
  have h2 : ε ^ (R - r₀) ≤ L ^ (-(4 * A₁ + 8) * ((R - r₀ : ℕ) : ℝ)) := by
    rw [Real.rpow_mul_natCast hL0.le]
    exact pow_le_pow_left₀ hε0 hε _
  have h3 : 768 * (r₀ : ℝ) ≤ L ^ (2 : ℝ) / 3 := by linarith
  have hp1 : 0 ≤ L ^ ((c₂ + 2) * r₀) := Real.rpow_nonneg hL0.le _
  have hp2 : 0 ≤ L ^ (-(4 * A₁ + 8) * ((R - r₀ : ℕ) : ℝ)) := Real.rpow_nonneg hL0.le _
  have hXr : 0 ≤ X ^ r₀ := pow_nonneg hX0 _
  have hεr : 0 ≤ ε ^ (R - r₀) := pow_nonneg hε0 _
  calc 768 * (r₀ : ℝ) * X ^ r₀ * ε ^ (R - r₀)
      ≤ (L ^ (2 : ℝ) / 3) * L ^ ((c₂ + 2) * r₀) * L ^ (-(4 * A₁ + 8) * ((R - r₀ : ℕ) : ℝ)) := by
        gcongr
    _ = L ^ ((2 : ℝ) + (c₂ + 2) * r₀ + (-(4 * A₁ + 8) * ((R - r₀ : ℕ) : ℝ))) / 3 := by
        rw [Real.rpow_add hL0, Real.rpow_add hL0]; ring
    _ ≤ L ^ (-(2 * R * A₁)) / 3 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le hL
        rw [hRr]
        have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
        have h2r' : 2 * (r₀ : ℝ) ≤ R := by exact_mod_cast h2r
        nlinarith

/-- **Segundo termo do momento em potências de L**: com `Z ≤ L`, `Γ ≤ L^{c₂}`,
`Z²Δ ≤ e^{−L^α/2}` e `(2R(c₂+A₁)+2)·ln L + ln 4608 ≤ r₀·L^α/2`:
`768·(Z+1)·Γ^{2R}·(Z²Δ)^{r₀} ≤ L^{−2R·A₁}/3`. -/
theorem termo2_le {L Z Γ X α : ℝ} (hL : 1 ≤ L) {R r₀ : ℕ} {A₁ c₂ : ℝ}
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ L) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ L ^ c₂) (hX0 : 0 ≤ X)
    (hX : X ≤ Real.exp (-(L ^ α / 2)))
    (hbig : (2 * R * (c₂ + A₁) + 2) * Real.log L + Real.log 4608 ≤ r₀ * (L ^ α / 2)) :
    768 * (Z + 1) * Γ ^ (2 * R) * X ^ r₀ ≤ L ^ (-(2 * R * A₁)) / 3 := by
  have hL0 : 0 < L := by linarith
  have h1 : Z + 1 ≤ 2 * L := by linarith
  have h2 : Γ ^ (2 * R) ≤ L ^ (c₂ * ((2 * R : ℕ) : ℝ)) := by
    rw [Real.rpow_mul_natCast hL0.le]
    exact pow_le_pow_left₀ hΓ0 hΓ _
  have h3 : X ^ r₀ ≤ Real.exp (-(r₀ * (L ^ α / 2))) := by
    calc X ^ r₀ ≤ Real.exp (-(L ^ α / 2)) ^ r₀ := pow_le_pow_left₀ hX0 hX _
      _ = Real.exp (-(r₀ * (L ^ α / 2))) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have h4 : Real.exp (-(r₀ * (L ^ α / 2))) ≤
      Real.exp (-((2 * R * (c₂ + A₁) + 2) * Real.log L + Real.log 4608)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h5 : Real.exp (-((2 * R * (c₂ + A₁) + 2) * Real.log L + Real.log 4608))
      = L ^ (-(2 * R * (c₂ + A₁) + 2)) / 4608 := by
    rw [Real.rpow_def_of_pos hL0, neg_add, Real.exp_add, Real.exp_neg (Real.log 4608),
      Real.exp_log (by norm_num)]
    rw [div_eq_mul_inv]
    congr 2
    ring
  have hp : 0 ≤ L ^ (c₂ * ((2 * R : ℕ) : ℝ)) := Real.rpow_nonneg hL0.le _
  have hΓp : 0 ≤ Γ ^ (2 * R) := pow_nonneg hΓ0 _
  have hXp : 0 ≤ X ^ r₀ := pow_nonneg hX0 _
  calc 768 * (Z + 1) * Γ ^ (2 * R) * X ^ r₀
      ≤ 768 * (2 * L) * L ^ (c₂ * ((2 * R : ℕ) : ℝ)) * (L ^ (-(2 * R * (c₂ + A₁) + 2)) / 4608) := by
        gcongr
        exact h3.trans (h4.trans h5.le)
    _ = L ^ ((1 : ℝ) + c₂ * ((2 * R : ℕ) : ℝ) + (-(2 * R * (c₂ + A₁) + 2))) / 3 := by
        rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]; ring
    _ ≤ L ^ (-(2 * R * A₁)) / 3 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le hL
        push_cast
        nlinarith

namespace DadosOp

variable {O : DadosOp}

/-- **O momento médio em potências de L**: `256·cotaMomT ≤ (2/3)·L^{−2R·A₁}`. -/
theorem cotaMomT_L {R Nt B : ℕ} {Ξ Λ Pmin Δ : ℝ} {r₀ : ℕ} (hr : r₀ ≤ R) (hZ1 : 1 ≤ O.K0)
    {ε Γ L α A₁ c₂ : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) (h2r : 2 * r₀ ≤ R) (hA₁ : 0 ≤ A₁) (hc₂ : 0 ≤ c₂)
    (hcr : (c₂ + 2) * r₀ ≤ R) (hr₀L : 2304 * (r₀ : ℝ) ≤ L ^ (2 : ℝ))
    (hε : O.rho2T Nt B Ξ Λ Pmin ≤ ε) (hεL : ε ≤ L ^ (-(4 * A₁ + 8))) (hε1 : ε ≤ 1)
    (hΓ : O.rhoc2T Nt B Ξ Λ Pmin ≤ Γ) (hΓ1 : 1 ≤ Γ) (hR0 : 0 ≤ O.Rcru B) (hRc : O.Rcru B ≤ Γ)
    (hΓL : Γ ≤ L ^ c₂)
    (hΔ0 : 0 ≤ Δ) (hZΔ : (((2 * R + 1) * O.K0 : ℕ) : ℝ) ^ 2 * Δ ≤ Real.exp (-(L ^ α / 2)))
    (hZL : (((2 * R + 1) * O.K0 : ℕ) : ℝ) ≤ L)
    (hbig : (2 * R * (c₂ + A₁) + 2) * Real.log L + Real.log 4608 ≤ r₀ * (L ^ α / 2)) :
    256 * O.cotaMomT R Nt B Ξ Λ Pmin Δ r₀ ≤ 2 * (L ^ (-(2 * R * A₁)) / 3) := by
  have hL0 : 0 < L := by linarith
  have hZΔ1 : (((2 * R + 1) * O.K0 : ℕ) : ℝ) ^ 2 * Δ ≤ 1 := by
    refine hZΔ.trans ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ L ^ α := Real.rpow_nonneg hL0.le _
    linarith
  have hs := O.cotaMomT_simples hr hZ1 hε hε1 hΓ hΓ1 hR0 hRc hΔ0 hZΔ1
  set Z : ℝ := (((2 * R + 1) * O.K0 : ℕ) : ℝ)
  have hZ0 : 0 ≤ Z := Nat.cast_nonneg _
  have hε0 : 0 ≤ ε := (O.rho2T_nonneg Nt B Ξ Λ Pmin).trans hε
  have hX : Z ^ 2 * Γ ≤ L ^ (c₂ + 2) := by
    rw [Real.rpow_add hL0, mul_comm]
    have : Z ^ 2 ≤ L ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hZ0 hZL 2
    exact mul_le_mul hΓL this (by positivity) (Real.rpow_nonneg hL0.le _)
  have t1 := termo1_le hL hR h2r hA₁ hc₂ hcr hr₀L hε0 hεL (by positivity) hX
  have t2 := termo2_le (R := R) (r₀ := r₀) (A₁ := A₁) hL hZ0 hZL (by linarith) hΓL
    (by positivity) hZΔ hbig
  have e : 256 * (3 * r₀ * (Z ^ 2 * Γ) ^ r₀ * ε ^ (R - r₀) +
      3 * (Z + 1) * Γ ^ (2 * R) * (Z ^ 2 * Δ) ^ r₀)
      = 768 * r₀ * (Z ^ 2 * Γ) ^ r₀ * ε ^ (R - r₀) + 768 * (Z + 1) * Γ ^ (2 * R) * (Z ^ 2 * Δ) ^ r₀ := by
    ring
  calc 256 * O.cotaMomT R Nt B Ξ Λ Pmin Δ r₀
      ≤ 256 * (3 * r₀ * (Z ^ 2 * Γ) ^ r₀ * ε ^ (R - r₀) +
        3 * (Z + 1) * Γ ^ (2 * R) * (Z ^ 2 * Δ) ^ r₀) := by linarith
    _ ≤ 2 * (L ^ (-(2 * R * A₁)) / 3) := by rw [e]; linarith

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.termo1_le
#print axioms H1Lichtman.termo2_le
#print axioms H1Lichtman.DadosOp.cotaMomT_L
