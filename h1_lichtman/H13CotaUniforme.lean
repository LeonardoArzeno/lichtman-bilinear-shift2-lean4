/-
# A cota uniforme da discrepância de um passeio relativo   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3, bloco 2 (primeira parte): `cotaH(H)` limitada
  por uma quantidade que não depende de H.

DEFINIÇÕES
  * `cotaU C θ D N K Pr Fc Q Δb = K·(12E + 120·A·B₀·larg·(6/π²)/K)
        + (N+1)·(2 + 2·Fc·2(2048Q + 2Δb + 1))·(30·A·B₀·(6/π²)/K + 2E)`,
    com A = D·Y·M, B₀ = N_y, E = C·A·B₀·Pr⁵·min(A,B₀)^{−θ}.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `errC_mono` : errC cresce com o produto dos primos.
  * `piH_le_one`, `piH_nonneg` : 0 ≤ ∏ 1/(p+1) ≤ 1.
  * `nRuins_le` : com #F_j ≤ Fc, |q| ≤ Q, |δ| ≤ Δb, nRuins ≤ (n+1)(2 + 2·Fc·2(2048Q + 2Δb + 1)).
  * `cotaH_le_U` : (C ≥ 0, Y > 0, A > 0, N_y > 0, D ≥ 0, ∏_{psH} p ≤ Pr, famílias críticas limitadas)
        cotaH(H) ≤ cotaU.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * As cotas das famílias críticas vêm de `fam1`, `fam2` (testes de bom estado); a de Pr vem dos
    primos nascidos (todos em Pint).
-/
import H13H96Explicita
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-- `errC` é monótono no produto dos primos. -/
theorem errC_mono {C θ A B₀ : ℝ} (hC0 : 0 ≤ C) (hA : 0 < A) (hB : 0 < B₀) {ps : Finset ℕ}
    {Pr : ℝ} (hPr : (∏ p ∈ ps, (p : ℝ)) ≤ Pr) :
    errC C θ A B₀ ps ≤ C * A * B₀ * Pr ^ 5 * (min A B₀) ^ (-θ) := by
  unfold errC
  have h0 : 0 ≤ ∏ p ∈ ps, (p : ℝ) := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have hm : 0 ≤ (min A B₀) ^ (-θ) := Real.rpow_nonneg (le_min hA.le hB.le) _
  have hc : 0 ≤ C * A * B₀ := by positivity
  apply mul_le_mul_of_nonneg_right _ hm
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hPr 5) hc

theorem piH_le_one (ps : Finset ℕ) : (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) ≤ 1 :=
  Finset.prod_le_one₀ (fun p _ => by positivity)
    (fun p _ => by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])

theorem piH_nonneg (ps : Finset ℕ) : 0 ≤ (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) :=
  Finset.prod_nonneg (fun p _ => by positivity)

/-- `nRuins` com as famílias limitadas: `#F ≤ Fc`, `|q| ≤ Q`, `|δ| ≤ Δb`. -/
theorem nRuins_le {n : ℕ} (Fam : Fin (n + 1) → Finset (ℝ × ℝ)) {Fc Q Δb : ℝ}
    (hF : ∀ j, ((Fam j).card : ℝ) ≤ Fc) (hq : ∀ j, ∀ p ∈ Fam j, |p.1| ≤ Q ∧ |p.2| ≤ Δb)
    (hQ : 0 ≤ Q) (hΔ : 0 ≤ Δb) :
    nRuins Fam ≤ (n + 1) * (2 + 2 * (Fc * (2 * (2 * Q * 1024 + 2 * Δb + 1)))) := by
  unfold nRuins
  have h1 : ∀ j, ∑ p ∈ Fam j, 2 * (2 * |p.1| * 1024 + 2 * |p.2| + 1)
      ≤ Fc * (2 * (2 * Q * 1024 + 2 * Δb + 1)) := by
    intro j
    calc ∑ p ∈ Fam j, 2 * (2 * |p.1| * 1024 + 2 * |p.2| + 1)
        ≤ ∑ _p ∈ Fam j, 2 * (2 * Q * 1024 + 2 * Δb + 1) :=
          Finset.sum_le_sum (fun p hp => by
            obtain ⟨a, b⟩ := hq j p hp
            nlinarith)
      _ = ((Fam j).card : ℝ) * (2 * (2 * Q * 1024 + 2 * Δb + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Fc * (2 * (2 * Q * 1024 + 2 * Δb + 1)) :=
          mul_le_mul_of_nonneg_right (hF j) (by positivity)
  calc ∑ j, (2 + 2 * ∑ p ∈ Fam j, 2 * (2 * |p.1| * 1024 + 2 * |p.2| + 1))
      ≤ ∑ _j : Fin (n + 1), (2 + 2 * (Fc * (2 * (2 * Q * 1024 + 2 * Δb + 1)))) :=
        Finset.sum_le_sum (fun j _ => by linarith [h1 j])
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

section defsU
variable (O)

/-- **A cota uniforme de `cotaH`**, com `E = C·A·B₀·Pr⁵·min(A,B₀)^{−θ}`, `A = D·Y·M`, `B₀ = N_y`. -/
noncomputable def cotaU (C θ Dd : ℝ) (N K : ℕ) (Pr Fc Q Δb : ℝ) : ℝ :=
  K * (12 * (C * (Dd * O.Y * O.M) * O.N * Pr ^ 5 * (min (Dd * O.Y * O.M) O.N) ^ (-θ)) +
    120 * (Dd * O.Y * O.M) * O.N *
      larg (4608 * N * Dd * O.Y) (Dd * O.Y * O.M) O.N K * (6 / Real.pi ^ 2) / K) +
  (N + 1) * (2 + 2 * (Fc * (2 * (2 * Q * 1024 + 2 * Δb + 1)))) *
    (30 * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K +
      2 * (C * (Dd * O.Y * O.M) * O.N * Pr ^ 5 * (min (Dd * O.Y * O.M) O.N) ^ (-θ)))

end defsU

/-- **`cotaH ≤ cotaU`** para todo passeio relativo com `∏_{psH} p ≤ Pr` e famílias críticas
limitadas (`#famB ≤ Fc`, `|q| ≤ Q`, `|δ| ≤ Δb`). -/
theorem cotaH_le_U {C θ Dd : ℝ} (hC0 : 0 ≤ C) {N K : ℕ} (hY : 0 < O.Y)
    (hA : 0 < Dd * O.Y * O.M) (hB : 0 < O.N) (hD : 0 ≤ Dd) (H : O.RelW N)
    {Pr Fc Q Δb : ℝ} (hPr : (∏ p ∈ psH H.2.1 H.2.2, (p : ℝ)) ≤ Pr)
    (hF : ∀ j, ((O.famB (H.2.1 j)).card : ℝ) ≤ Fc)
    (hq : ∀ j, ∀ p ∈ O.famB (H.2.1 j), |p.1| ≤ Q ∧ |p.2| ≤ Δb) (hQ : 0 ≤ Q) (hΔ : 0 ≤ Δb) :
    O.cotaH C θ Dd N K H ≤ O.cotaU C θ Dd N K Pr Fc Q Δb := by
  have hB' : (0 : ℝ) < O.N := by exact_mod_cast hB
  have hE := errC_mono (θ := θ) hC0 hA hB' hPr
  have hE0 := errC_nonneg (θ := θ) hC0 hA hB (psH H.2.1 H.2.2)
  have hpi := piH_le_one (psH H.2.1 H.2.2)
  have hpi0 := piH_nonneg (psH H.2.1 H.2.2)
  have hnR := nRuins_le (fun j => O.famB (H.2.1 j)) hF hq hQ hΔ
  have hnR0 := nRuins_nonneg (fun j => O.famB (H.2.1 j))
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hlarg : 0 ≤ larg (4608 * N * Dd * O.Y) (Dd * O.Y * O.M) O.N K := by
    unfold larg
    have : 0 ≤ 4608 * (N : ℝ) * Dd * O.Y := by positivity
    positivity
  have hpi2 : 0 < Real.pi ^ 2 := by positivity
  unfold cotaH cotaU
  set E := errC C θ (Dd * O.Y * O.M) O.N (psH H.2.1 H.2.2)
  set E' := C * (Dd * O.Y * O.M) * O.N * Pr ^ 5 * (min (Dd * O.Y * O.M) (O.N : ℝ)) ^ (-θ)
  set pH := ∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1))
  set Lg := larg (4608 * N * Dd * O.Y) (Dd * O.Y * O.M) O.N K
  set nr := nRuins (fun j => O.famB (H.2.1 j))
  set nU := ((N : ℝ) + 1) * (2 + 2 * (Fc * (2 * (2 * Q * 1024 + 2 * Δb + 1))))
  have hAB : 0 ≤ (Dd * O.Y * O.M) * O.N := by positivity
  have t1 : 120 * pH * (Dd * O.Y * O.M) * O.N * Lg * (6 / Real.pi ^ 2) / K ≤
      120 * (Dd * O.Y * O.M) * O.N * Lg * (6 / Real.pi ^ 2) / K := by
    apply div_le_div_of_nonneg_right _ hK0
    have : 0 ≤ (Dd * O.Y * O.M) * O.N * Lg * (6 / Real.pi ^ 2) := by positivity
    nlinarith
  have t2 : 30 * pH * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K ≤
      30 * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K := by
    apply div_le_div_of_nonneg_right _ hK0
    have : 0 ≤ (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) := by positivity
    nlinarith
  have s2 : 0 ≤ 30 * pH * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E := by positivity
  have hpart1 : K * (12 * E + 120 * pH * (Dd * O.Y * O.M) * O.N * Lg * (6 / Real.pi ^ 2) / K) ≤
      K * (12 * E' + 120 * (Dd * O.Y * O.M) * O.N * Lg * (6 / Real.pi ^ 2) / K) :=
    mul_le_mul_of_nonneg_left (by linarith) hK0
  have hpart2 : nr * (30 * pH * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E) ≤
      nU * (30 * (Dd * O.Y * O.M) * O.N * (6 / Real.pi ^ 2) / K + 2 * E') :=
    mul_le_mul hnR (by linarith) s2 (le_trans hnR0 hnR)
  linarith

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.cotaH_le_U
