/-
# O termo T_R por escala diádica   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Montagem assintótica: δ(e) = delta96(e)
  (H13Prop91H96) fica relativo a X_e = 2^e·Y·M·(N+1), e a parcela de T_R na Prop. 9.1 fica
  ≤ 48·V²·Bb²·Y·M·(N+1)·L^{−A₁} em cada escala.

DEFINIÇÕES
  * `tau0 C e N₂ K Pr Pr₁ Fc Q` : o fator relativo de cotaV (cotaV = 2^e·Y·M·N·tau0).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cotaMomT_nonneg` : 0 ≤ cotaMomT.
  * `cotaV_eq` : (K > 0, Y, M, N > 0) cotaV(C, 1/100, 2^e, N₂, K, …, 100) = 2^e·Y·M·N·tau0.
  * `delta96_le` : delta96(e) ≤ X_e·(256·cotaMomT + (K'_e + 1)·W^{2R}·tau0).
  * `termoR_le` : se 0 ≤ ρ ≤ L^{−2RA₁}, 0 ≤ δ ≤ X_e·ρ e c ≤ 16·e^{2R}, então
        (V²/2^e)·(16Bb²X_e)^{1−1/(2R)}·(Bb²·c·δ)^{1/(2R)} ≤ 48·V²·Bb²·Y·M·(N+1)·L^{−A₁}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * ρ = 256·cotaMomT + τ: `cotaMomT_L` (H13MomL) e a cota de τ (arquivo do regime).
-/
import H13MomL
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

theorem cotaMomT_nonneg (R Nt B : ℕ) (Ξ Λ Pmin : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (r₀ : ℕ) (hR : 0 ≤ O.Rcru B) :
    0 ≤ O.cotaMomT R Nt B Ξ Λ Pmin Δ r₀ := by
  unfold cotaMomT
  have h0 := O.rho2T_nonneg Nt B Ξ Λ Pmin
  have h1 : 0 ≤ O.rhoc2T Nt B Ξ Λ Pmin := h0.trans (O.rho2T_le_rhoc2T Nt B Ξ Λ Pmin)
  apply add_nonneg
  · exact Finset.sum_nonneg fun r _ => by positivity
  · exact Finset.sum_nonneg fun r _ => by positivity

section defsTau
variable (O : DadosOp)

/-- O fator relativo de `cotaV` (cotaV = 2^e·Y·M·N·tau0). -/
noncomputable def tau0 (C : ℝ) (e N₂ K : ℕ) (Pr Pr₁ Fc Q : ℝ) : ℝ :=
  K * (12 * (C * Pr ^ 5 * Pr₁ * (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ)))) +
    120 * (16384 * (4608 * (N₂ : ℝ) * (2 : ℝ) ^ e * O.Y) / K +
      64 * (4608 * (N₂ : ℝ) * (2 : ℝ) ^ e * O.Y) / ((2 : ℝ) ^ e * O.Y * O.M * O.N)) * (6 / Real.pi ^ 2) +
    (N₂ + 1) * (2 + 2 * (Fc * (2 * (2 * Q * 1024 + 2 * 100 + 1)))) *
      (30 * (6 / Real.pi ^ 2) / K +
        2 * (C * Pr ^ 5 * Pr₁ * (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ))))

end defsTau

/-- **cotaV fatorado**: `cotaV = (2^e·Y·M·N)·tau0`. -/
theorem cotaV_eq (C : ℝ) (e N₂ K : ℕ) (Pr Pr₁ Fc Q : ℝ) (hK : 0 < K) (hY : 0 < O.Y) (hM : 0 < O.M)
    (hN : 0 < O.N) :
    O.cotaV C (1 / 100) ((2 : ℝ) ^ e) N₂ K Pr Pr₁ Fc Q 100 =
      ((2 : ℝ) ^ e * O.Y * O.M * O.N) * O.tau0 C e N₂ K Pr Pr₁ Fc Q := by
  unfold cotaV tau0 larg
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have hY' : O.Y ≠ 0 := hY.ne'
  have hM' : O.M ≠ 0 := hM.ne'
  have hN' : O.N ≠ 0 := hN.ne'
  have h2 : (2 : ℝ) ^ e ≠ 0 := by positivity
  field_simp

/-- **δ(e) relativo**: `delta96(e) ≤ X_e·(256·cotaMomT + (K'_e+1)·W^{2R}·tau0)`,
`X_e = 2^e·Y·M·(N+1)`. -/
theorem delta96_le {C : ℝ} (hC0 : 0 ≤ C) {R Nt B : ℕ} {Ξ Λ Pmin Δ : ℝ} (hΔ : 0 ≤ Δ) {r₀ K : ℕ} (hK : 0 < K)
    {lmax : ℝ} (e : ℕ) (hY : 0 < O.Y) (hM : 0 < O.M) (hN : 0 < O.N) (hRc : 0 ≤ O.Rcru B)
    (hW : 0 ≤ O.W96 R) (hFc : 0 ≤ O.Fc96 lmax) (hQ : 0 ≤ O.Q96 lmax) :
    O.delta96 C R Nt B Ξ Λ Pmin Δ r₀ K lmax e ≤
      ((2 : ℝ) ^ e * O.Y * O.M * (O.N + 1)) *
        (256 * O.cotaMomT R Nt B Ξ Λ Pmin Δ r₀ +
          (((O.Kp R e : ℕ) : ℝ) + 1) * O.W96 R ^ (2 * R) *
            O.tau0 C e (2 * R) K (Real.exp (2 * lmax) ^ O.e0 R)
              ((Real.exp (2 * lmax) + 1) ^ O.e0 R) (O.Fc96 lmax) (O.Q96 lmax)) := by
  have hA : 0 < (2 : ℝ) ^ e * O.Y * O.M := by positivity
  have hm0 := O.cotaMomT_nonneg R Nt B Ξ Λ Pmin hΔ r₀ hRc
  have hcV := cotaV_nonneg (O := O) (θ := 1 / 100) (Dd := (2 : ℝ) ^ e) (N := 2 * R) (K := K)
    hC0 hY hA hN (by positivity) (Pr := Real.exp (2 * lmax) ^ O.e0 R)
    (Pr₁ := (Real.exp (2 * lmax) + 1) ^ O.e0 R) (Δb := 100) (by positivity) (by positivity) hFc hQ
    (by norm_num)
  have ht0 : 0 ≤ O.tau0 C e (2 * R) K (Real.exp (2 * lmax) ^ O.e0 R)
      ((Real.exp (2 * lmax) + 1) ^ O.e0 R) (O.Fc96 lmax) (O.Q96 lmax) := by
    have h := cotaV_eq (O := O) C e (2 * R) K (Real.exp (2 * lmax) ^ O.e0 R)
      ((Real.exp (2 * lmax) + 1) ^ O.e0 R) (O.Fc96 lmax) (O.Q96 lmax) hK hY hM hN
    rw [h] at hcV
    have hp : 0 < (2 : ℝ) ^ e * O.Y * O.M * O.N := by positivity
    exact (mul_nonneg_iff_of_pos_left hp).mp hcV
  have hb := card_basePts_le (A := (2 : ℝ) ^ e * O.Y * O.M) (B₀ := O.N) hA.le hN.le
  unfold delta96
  rw [cotaV_eq C e (2 * R) K _ _ _ _ hK hY hM hN]
  set X := (2 : ℝ) ^ e * O.Y * O.M with hX
  set T := O.tau0 C e (2 * R) K (Real.exp (2 * lmax) ^ O.e0 R)
      ((Real.exp (2 * lmax) + 1) ^ O.e0 R) (O.Fc96 lmax) (O.Q96 lmax)
  set c := O.cotaMomT R Nt B Ξ Λ Pmin Δ r₀
  set k1 := (((O.Kp R e : ℕ) : ℝ) + 1)
  set w := O.W96 R ^ (2 * R)
  have hk1 : 0 ≤ k1 := by positivity
  have hw : 0 ≤ w := by positivity
  have h1 : ((basePts X O.N).card : ℝ) * c ≤ (256 * X * O.N) * c := mul_le_mul_of_nonneg_right hb hm0
  have h2 : (256 * X * O.N) * c ≤ (X * (O.N + 1)) * (256 * c) := by nlinarith
  have h3 : X * O.N * T * k1 * w ≤ (X * (O.N + 1)) * (k1 * w * T) := by
    have : 0 ≤ X * T * k1 * w := by positivity
    nlinarith
  nlinarith

/-- **O termo T_R por escala**: se `0 ≤ ρ ≤ L^{−2RA₁}`, `δ(e) ≤ X_e·ρ` e `c_e ≤ 16·e^{2R}`, então
`(V²/2^e)·(16Bb²X_e)^{1−1/(2R)}(Bb²c_eδ(e))^{1/(2R)} ≤ 3·16·V²·Bb²·Y·M·(N+1)·L^{−A₁}`. -/
theorem termoR_le {V Bb Y M N L A₁ c δ ρ : ℝ} {R e : ℕ} (hR : 1 ≤ R) (hV : 0 ≤ V)
    (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N) (hL : 1 ≤ L) (hc : 0 ≤ c)
    (hce : c ≤ 16 * Real.exp (2 * R)) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ L ^ (-(2 * R * A₁)))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ((2 : ℝ) ^ e * Y * M * (N + 1)) * ρ) :
    V ^ 2 / 2 ^ e * ((16 * Bb ^ 2 * ((2 : ℝ) ^ e * Y * M) * (N + 1)) ^ (1 - 1 / (2 * (R : ℝ))) *
      (Bb ^ 2 * c * δ) ^ (1 / (2 * (R : ℝ))))
      ≤ 3 * 16 * V ^ 2 * Bb ^ 2 * Y * M * (N + 1) * L ^ (-A₁) := by
  have hL0 : 0 < L := by linarith
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hX : 0 ≤ (2 : ℝ) ^ e * Y * M * (N + 1) := by positivity
  have hp := pot_R_le (Bb := Bb) hR hX hc hρ0 hδ0 hδ
  have e1 : 16 * Bb ^ 2 * ((2 : ℝ) ^ e * Y * M) * (N + 1) = 16 * Bb ^ 2 * ((2 : ℝ) ^ e * Y * M * (N + 1)) := by
    ring
  rw [e1]
  set u := 1 / (2 * (R : ℝ)) with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  -- (cρ/16)^u ≤ e·L^{−A₁}
  have hq : (c * ρ / 16) ^ u ≤ Real.exp 1 * L ^ (-A₁) := by
    have h1 : c * ρ / 16 ≤ Real.exp (2 * R) * L ^ (-(2 * R * A₁)) := by
      have : c * ρ ≤ (16 * Real.exp (2 * R)) * L ^ (-(2 * R * A₁)) :=
        mul_le_mul hce hρ hρ0 (by positivity)
      linarith
    have h2 : (c * ρ / 16) ^ u ≤ (Real.exp (2 * R) * L ^ (-(2 * R * A₁))) ^ u :=
      Real.rpow_le_rpow (by positivity) h1 hu0.le
    have h3 : (Real.exp (2 * R) * L ^ (-(2 * R * A₁))) ^ u = Real.exp 1 * L ^ (-A₁) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, ← Real.rpow_mul hL0.le, hu]
      have hR0 : (R : ℝ) ≠ 0 := by positivity
      congr 1
      · congr 1; field_simp
      · congr 1; field_simp
    linarith
  have he3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hLA : 0 ≤ L ^ (-A₁) := Real.rpow_nonneg hL0.le _
  have hq' : (c * ρ / 16) ^ u ≤ 3 * L ^ (-A₁) := by nlinarith
  calc V ^ 2 / 2 ^ e * ((16 * Bb ^ 2 * ((2 : ℝ) ^ e * Y * M * (N + 1))) ^ (1 - u) * (Bb ^ 2 * c * δ) ^ u)
      ≤ V ^ 2 / 2 ^ e * (16 * Bb ^ 2 * ((2 : ℝ) ^ e * Y * M * (N + 1)) * (c * ρ / 16) ^ u) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ V ^ 2 / 2 ^ e * (16 * Bb ^ 2 * ((2 : ℝ) ^ e * Y * M * (N + 1)) * (3 * L ^ (-A₁))) := by
        gcongr
    _ = 3 * 16 * V ^ 2 * Bb ^ 2 * Y * M * (N + 1) * L ^ (-A₁) := by
        field_simp

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.cotaV_eq
#print axioms H1Lichtman.DadosOp.delta96_le
#print axioms H1Lichtman.DadosOp.termoR_le
