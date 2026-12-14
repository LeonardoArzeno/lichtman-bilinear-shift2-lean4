/-
# A cota do momento médio em forma simples   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Montagem assintótica a partir de `h96_final`: a soma `cotaMomT`
  reduzida a dois termos, e a contagem dos pontos da base.

DEFINIÇÕES
  * (nenhuma nova) cotaMomT, rho2T, rhoc2T (H13H96Final); Rcru (H13Cruas); basePts (H13ContaCelulas).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `card_basePts_le` : #basePts(A, B₀) ≤ 256·A·B₀  (A, B₀ ≥ 0).
  * `cotaMomT_simples` : se r₀ ≤ R, K0 ≥ 1, ρ2 ≤ ε ≤ 1, ρc2 ≤ Γ, 0 ≤ Rcru ≤ Γ, Γ ≥ 1, Δ ≥ 0 e
        Z²Δ ≤ 1 (Z = (2R+1)·K0), então
        cotaMomT ≤ 3·r₀·(Z²Γ)^{r₀}·ε^{R−r₀} + 3·(Z+1)·Γ^{2R}·(Z²Δ)^{r₀}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * ε, Γ, Δ: as cotas das normas de aresta (próximos arquivos).
-/
import H13Suporte
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-- **`#basePts(A, B₀) ≤ 256·A·B₀`**. -/
theorem card_basePts_le {A B₀ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B₀) :
    ((basePts A B₀).card : ℝ) ≤ 256 * A * B₀ := by
  unfold basePts
  have h1 : ((Finset.Icc 1 ⌊16 * A⌋₊ ×ˢ Finset.Icc 1 ⌊16 * B₀⌋₊).filter
      (fun v => Nat.Coprime v.1 v.2)).card ≤ ⌊16 * A⌋₊ * ⌊16 * B₀⌋₊ := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    simp
  have h2 : ((⌊16 * A⌋₊ * ⌊16 * B₀⌋₊ : ℕ) : ℝ) ≤ (16 * A) * (16 * B₀) := by
    push_cast
    exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
      (Nat.cast_nonneg _) (by positivity)
  calc _ ≤ ((⌊16 * A⌋₊ * ⌊16 * B₀⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2
    _ = 256 * A * B₀ := by ring

namespace DadosOp

variable {O : DadosOp}

/-- **A cota simplificada do momento médio**: com `ρ2 ≤ ε ≤ 1`, `ρc2 ≤ Γ`, `Rcru ≤ Γ`, `Γ ≥ 1`
e `Z²Δ ≤ 1` (Z = (2R+1)·K0 ≥ 1),
`cotaMomT ≤ 3·r₀·(Z²Γ)^{r₀}·ε^{R−r₀} + 3·(Z+1)·Γ^{2R}·(Z²Δ)^{r₀}`. -/
theorem cotaMomT_simples {R Nt B : ℕ} {Ξ Λ Pmin Δ : ℝ} {r₀ : ℕ} (hr : r₀ ≤ R)
    (hZ : 1 ≤ O.K0) {ε Γ : ℝ} (hε : O.rho2T Nt B Ξ Λ Pmin ≤ ε) (hε1 : ε ≤ 1)
    (hΓ : O.rhoc2T Nt B Ξ Λ Pmin ≤ Γ) (hΓ1 : 1 ≤ Γ) (hR0 : 0 ≤ O.Rcru B) (hRc : O.Rcru B ≤ Γ)
    (hΔ0 : 0 ≤ Δ) (hZΔ : (((2 * R + 1) * O.K0 : ℕ) : ℝ) ^ 2 * Δ ≤ 1) :
    O.cotaMomT R Nt B Ξ Λ Pmin Δ r₀ ≤
      3 * r₀ * ((((2 * R + 1) * O.K0 : ℕ) : ℝ) ^ 2 * Γ) ^ r₀ * ε ^ (R - r₀) +
        3 * ((((2 * R + 1) * O.K0 : ℕ) : ℝ) + 1) * Γ ^ (2 * R) *
          ((((2 * R + 1) * O.K0 : ℕ) : ℝ) ^ 2 * Δ) ^ r₀ := by
  set Z : ℝ := (((2 * R + 1) * O.K0 : ℕ) : ℝ) with hZdef
  have hZ1 : 1 ≤ Z := by
    rw [hZdef]; exact_mod_cast (show 1 ≤ (2 * R + 1) * O.K0 by nlinarith)
  have hρ0 := O.rho2T_nonneg Nt B Ξ Λ Pmin
  have hε0 : 0 ≤ ε := hρ0.trans hε
  have hρc0 : 0 ≤ O.rhoc2T Nt B Ξ Λ Pmin := hρ0.trans (O.rho2T_le_rhoc2T Nt B Ξ Λ Pmin)
  unfold cotaMomT
  rw [← hZdef]
  apply add_le_add
  · -- primeira soma
    have hterm : ∀ r ∈ Finset.range r₀, 3 * Z ^ (2 * r) *
        (O.rhoc2T Nt B Ξ Λ Pmin ^ r * O.rho2T Nt B Ξ Λ Pmin ^ (R - r))
          ≤ 3 * ((Z ^ 2 * Γ) ^ r₀ * ε ^ (R - r₀)) := by
      intro r hr'
      have hrr : r < r₀ := Finset.mem_range.mp hr'
      have e1 : Z ^ (2 * r) * (O.rhoc2T Nt B Ξ Λ Pmin ^ r * O.rho2T Nt B Ξ Λ Pmin ^ (R - r))
          = (Z ^ 2 * O.rhoc2T Nt B Ξ Λ Pmin) ^ r * O.rho2T Nt B Ξ Λ Pmin ^ (R - r) := by
        rw [mul_pow, ← pow_mul]; ring
      have h1 : (Z ^ 2 * O.rhoc2T Nt B Ξ Λ Pmin) ^ r ≤ (Z ^ 2 * Γ) ^ r₀ := by
        calc (Z ^ 2 * O.rhoc2T Nt B Ξ Λ Pmin) ^ r ≤ (Z ^ 2 * Γ) ^ r :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hΓ (by positivity)) r
          _ ≤ (Z ^ 2 * Γ) ^ r₀ := by
              apply pow_le_pow_right₀ _ hrr.le
              nlinarith
      have h2 : O.rho2T Nt B Ξ Λ Pmin ^ (R - r) ≤ ε ^ (R - r₀) := by
        calc O.rho2T Nt B Ξ Λ Pmin ^ (R - r) ≤ ε ^ (R - r) := pow_le_pow_left₀ hρ0 hε _
          _ ≤ ε ^ (R - r₀) := pow_le_pow_of_le_one hε0 hε1 (by omega)
      have : (Z ^ 2 * O.rhoc2T Nt B Ξ Λ Pmin) ^ r * O.rho2T Nt B Ξ Λ Pmin ^ (R - r)
          ≤ (Z ^ 2 * Γ) ^ r₀ * ε ^ (R - r₀) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      rw [mul_assoc, e1]
      linarith
    calc _ ≤ ∑ r ∈ Finset.range r₀, 3 * ((Z ^ 2 * Γ) ^ r₀ * ε ^ (R - r₀)) :=
          Finset.sum_le_sum hterm
      _ = 3 * r₀ * (Z ^ 2 * Γ) ^ r₀ * ε ^ (R - r₀) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · -- segunda soma
    have hZΔ0 : 0 ≤ Z ^ 2 * Δ := by positivity
    have hterm : ∀ r ∈ Finset.Icc r₀ ((2 * R + 1) * O.K0), 3 * Z ^ (2 * r) *
        (O.Rcru B ^ (2 * R) * Δ ^ r) ≤ 3 * (Γ ^ (2 * R) * (Z ^ 2 * Δ) ^ r₀) := by
      intro r hr'
      have hrr : r₀ ≤ r := (Finset.mem_Icc.mp hr').1
      have e1 : Z ^ (2 * r) * (O.Rcru B ^ (2 * R) * Δ ^ r) = O.Rcru B ^ (2 * R) * (Z ^ 2 * Δ) ^ r := by
        rw [mul_pow, ← pow_mul]; ring
      have h1 : O.Rcru B ^ (2 * R) ≤ Γ ^ (2 * R) := pow_le_pow_left₀ hR0 hRc _
      have h2 : (Z ^ 2 * Δ) ^ r ≤ (Z ^ 2 * Δ) ^ r₀ := pow_le_pow_of_le_one hZΔ0 hZΔ hrr
      have : O.Rcru B ^ (2 * R) * (Z ^ 2 * Δ) ^ r ≤ Γ ^ (2 * R) * (Z ^ 2 * Δ) ^ r₀ :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      rw [mul_assoc, e1]
      linarith
    have hcard : (((Finset.Icc r₀ ((2 * R + 1) * O.K0)).card : ℕ) : ℝ) ≤ Z + 1 := by
      rw [Nat.card_Icc, hZdef]
      have : (2 * R + 1) * O.K0 + 1 - r₀ ≤ (2 * R + 1) * O.K0 + 1 := Nat.sub_le _ _
      exact_mod_cast this
    calc _ ≤ ∑ r ∈ Finset.Icc r₀ ((2 * R + 1) * O.K0), 3 * (Γ ^ (2 * R) * (Z ^ 2 * Δ) ^ r₀) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc r₀ ((2 * R + 1) * O.K0)).card : ℝ) * (3 * (Γ ^ (2 * R) * (Z ^ 2 * Δ) ^ r₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Z + 1) * (3 * (Γ ^ (2 * R) * (Z ^ 2 * Δ) ^ r₀)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.card_basePts_le
#print axioms H1Lichtman.DadosOp.cotaMomT_simples
