/-
# A cota de um passeio relativo com o fator π_H em evidência   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3, bloco 2. `cotaH_le_U` (H13CotaUniforme)
  limita π_H = ∏_{psH} 1/(p+1) por 1; aqui π_H fica em evidência, para somar Σ_H ‖C_H‖·π_H com os
  pesos de nascimento.

DEFINIÇÕES
  * `cotaV C θ D N K Pr Pr₁ Fc Q Δb` : como `cotaU`, com E₂ = C·A·B₀·Pr⁵·Pr₁·min(A,B₀)^{−θ}.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `piH_mul_prod` : π_H·∏(p+1) = 1.
  * `errC_le_pi` : (C ≥ 0, A, B₀ > 0, ∏p ≤ Pr, ∏(p+1) ≤ Pr₁) errC ≤ π_H·C·A·B₀·Pr⁵·Pr₁·min^{−θ}.
  * `cotaH_le_pi` : (C ≥ 0, Y > 0, A > 0, N_y > 0, D ≥ 0, ∏_{psH} p ≤ Pr, ∏_{psH}(p+1) ≤ Pr₁,
    famílias críticas limitadas) cotaH(H) ≤ π_H·cotaV.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * Pr, Pr₁ saem dos primos nascidos (em Pint); Fc, Q, Δb das famílias `fam1`, `fam2`.
-/
import H13Caminhos
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

theorem piH_mul_prod (ps : Finset ℕ) :
    (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * ∏ p ∈ ps, ((p : ℝ) + 1) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun p _ => by
    have : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    field_simp)

/-- `errC = π_H·(∏(p+1))·C·A·B₀·(∏p)⁵·min^{−θ}`, logo `errC ≤ π_H·C·A·B₀·Pr⁵·Pr₁·min^{−θ}`. -/
theorem errC_le_pi {C θ A B₀ : ℝ} (hC0 : 0 ≤ C) (hA : 0 < A) (hB : 0 < B₀) {ps : Finset ℕ}
    {Pr Pr₁ : ℝ} (hPr : (∏ p ∈ ps, (p : ℝ)) ≤ Pr) (hPr₁ : (∏ p ∈ ps, ((p : ℝ) + 1)) ≤ Pr₁) :
    errC C θ A B₀ ps ≤ (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) *
      (C * A * B₀ * Pr ^ 5 * Pr₁ * (min A B₀) ^ (-θ)) := by
  have h1 := errC_mono (θ := θ) hC0 hA hB hPr
  have hpi0 := piH_nonneg ps
  have hm : 0 ≤ (min A B₀) ^ (-θ) := Real.rpow_nonneg (le_min hA.le hB.le) _
  have hP0 : 0 ≤ ∏ p ∈ ps, (p : ℝ) := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have hPr0 : 0 ≤ Pr := le_trans hP0 hPr
  have hE0 : 0 ≤ C * A * B₀ * Pr ^ 5 * (min A B₀) ^ (-θ) := by positivity
  have e := piH_mul_prod ps
  calc errC C θ A B₀ ps ≤ C * A * B₀ * Pr ^ 5 * (min A B₀) ^ (-θ) := h1
    _ = (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * (∏ p ∈ ps, ((p : ℝ) + 1)) *
          (C * A * B₀ * Pr ^ 5 * (min A B₀) ^ (-θ)) := by rw [e, one_mul]
    _ ≤ (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * Pr₁ * (C * A * B₀ * Pr ^ 5 * (min A B₀) ^ (-θ)) := by
          apply mul_le_mul_of_nonneg_right _ hE0
          exact mul_le_mul_of_nonneg_left hPr₁ hpi0
    _ = _ := by ring

section defsV
variable (O)

/-- **A cota de `cotaH` com o fator `π_H` posto em evidência**:
`cotaH ≤ π_H·cotaV`, com `E₂ = C·A·B₀·Pr⁵·Pr₁·min(A,B₀)^{−θ}`. -/
noncomputable def cotaV (C θ Dd : ℝ) (N K : ℕ) (Pr Pr₁ Fc Q Δb : ℝ) : ℝ :=
  K * (12 * (C * (Dd * O.Y * O.M) * O.N * Pr ^ 5 * Pr₁ * (min (Dd * O.Y * O.M) O.N) ^ (-θ)) +
    120 * (Dd * O.Y * O.M) * O.N *
      larg (4608 * N * Dd * O.Y) (Dd * O.Y * O.M) O.N K * (6 / Real.pi ^ 2) / K) +
  (N + 1) * (2 + 2 * (Fc * (2 * (2 * Q * 1024 + 2 * Δb + 1)))) *
    (30 * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K +
      2 * (C * (Dd * O.Y * O.M) * O.N * Pr ^ 5 * Pr₁ * (min (Dd * O.Y * O.M) O.N) ^ (-θ)))

end defsV

/-- **`cotaH ≤ π_H·cotaV`**. -/
theorem cotaH_le_pi {C θ Dd : ℝ} (hC0 : 0 ≤ C) {N K : ℕ} (hY : 0 < O.Y)
    (hA : 0 < Dd * O.Y * O.M) (hB : 0 < O.N) (hD : 0 ≤ Dd) (H : O.RelW N)
    {Pr Pr₁ Fc Q Δb : ℝ} (hPr : (∏ p ∈ psH H.2.1 H.2.2, (p : ℝ)) ≤ Pr)
    (hPr₁ : (∏ p ∈ psH H.2.1 H.2.2, ((p : ℝ) + 1)) ≤ Pr₁)
    (hF : ∀ j, ((O.famB (H.2.1 j)).card : ℝ) ≤ Fc)
    (hq : ∀ j, ∀ p ∈ O.famB (H.2.1 j), |p.1| ≤ Q ∧ |p.2| ≤ Δb) (hQ : 0 ≤ Q) (hΔ : 0 ≤ Δb) :
    O.cotaH C θ Dd N K H ≤
      (∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1))) * O.cotaV C θ Dd N K Pr Pr₁ Fc Q Δb := by
  have hB' : (0 : ℝ) < O.N := by exact_mod_cast hB
  have hE := errC_le_pi (θ := θ) hC0 hA hB' hPr hPr₁
  have hE0 := errC_nonneg (θ := θ) hC0 hA hB (psH H.2.1 H.2.2)
  have hpi0 := piH_nonneg (psH H.2.1 H.2.2)
  have hnR := nRuins_le (fun j => O.famB (H.2.1 j)) hF hq hQ hΔ
  have hnR0 := nRuins_nonneg (fun j => O.famB (H.2.1 j))
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hlarg : 0 ≤ larg (4608 * N * Dd * O.Y) (Dd * O.Y * O.M) O.N K := by
    unfold larg
    have : 0 ≤ 4608 * (N : ℝ) * Dd * O.Y := by positivity
    positivity
  unfold cotaH cotaV
  set E := errC C θ (Dd * O.Y * O.M) O.N (psH H.2.1 H.2.2)
  set E₂ := C * (Dd * O.Y * O.M) * O.N * Pr ^ 5 * Pr₁ * (min (Dd * O.Y * O.M) (O.N : ℝ)) ^ (-θ)
  set pH := ∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1))
  set Lg := larg (4608 * N * Dd * O.Y) (Dd * O.Y * O.M) O.N K
  set nr := nRuins (fun j => O.famB (H.2.1 j))
  set nU := ((N : ℝ) + 1) * (2 + 2 * (Fc * (2 * (2 * Q * 1024 + 2 * Δb + 1))))
  have hAB : 0 ≤ (Dd * O.Y * O.M) * O.N := by positivity
  have hE' : E ≤ pH * E₂ := hE
  have c6 : 0 ≤ 6 / Real.pi ^ 2 := by positivity
  have p1 : K * (12 * E + 120 * pH * (Dd * O.Y * O.M) * O.N * Lg * (6 / Real.pi ^ 2) / K) ≤
      pH * (K * (12 * E₂ + 120 * (Dd * O.Y * O.M) * O.N * Lg * (6 / Real.pi ^ 2) / K)) := by
    have : 120 * pH * (Dd * O.Y * O.M) * O.N * Lg * (6 / Real.pi ^ 2) / K =
        pH * (120 * (Dd * O.Y * O.M) * O.N * Lg * (6 / Real.pi ^ 2) / K) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hE' hK0]
  have hnr2 : 0 ≤ 30 * pH * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E := by positivity
  have p2 : nr * (30 * pH * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E) ≤
      pH * (nU * (30 * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E₂)) := by
    have hin : 30 * pH * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E ≤
        pH * (30 * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E₂) := by
      have : 30 * pH * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K =
          pH * (30 * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K) := by ring
      rw [this]; nlinarith
    have hpos : 0 ≤ pH * (30 * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E₂) :=
      le_trans hnr2 hin
    calc nr * (30 * pH * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E)
        ≤ nU * (pH * (30 * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E₂)) :=
          mul_le_mul hnR hin hnr2 (le_trans hnR0 hnR)
      _ = _ := by ring
  have : pH * (K * (12 * E₂ + 120 * (Dd * O.Y * O.M) * O.N * Lg * (6 / Real.pi ^ 2) / K) +
      nU * (30 * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E₂)) =
      pH * (K * (12 * E₂ + 120 * (Dd * O.Y * O.M) * O.N * Lg * (6 / Real.pi ^ 2) / K)) +
      pH * (nU * (30 * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E₂)) := by ring
  rw [this]
  linarith

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.cotaH_le_pi
