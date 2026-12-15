/-
# Etapa 2: a Proposição 8.1 a partir da entrada analítica no retângulo   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). Este arquivo repete a
  montagem de `prop81_de_GRH` (H1GRHProp81) com a GRH trocada pela entrada analítica `EntradaZf ζ`:
  1/L(s, ψ) holomorfa e de tamanho polinomial em log x no retângulo do contorno.

DEFINIÇÕES
  EntradaZf ζ : para cada B, C > 0 há m ≥ 0 e x₀ tais que, para x ≥ x₀, todo caráter primitivo ψ
                de módulo q ≤ (log x)^B e todo |t| ≤ x^C, a função Zf ψ = 1/L(·, ψ) (com o polo de
                ζ removido) é holomorfa no retângulo [1 − (log x)^{−ζ}, 2] × [t − x³, t + x³] e
                |Zf ψ| ≤ (log x)^m lá.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `Mr_le`             : Mr(exp(L^ζ), L^m) ≤ (2^{26} + 2)·L^{26+m} para L ≥ 1, 0 < ζ ≤ 1, m ≥ 0.
  * `prop81_de_entrada` : 0 < ζ < 1 e EntradaZf ζ ⟹ Prop81 ζ (com K = 5; as escolhas são as de
                          `prop81_de_GRH`: η = (log x)^{−ζ}, z = exp((log x)^ζ), T = x³,
                          h = D(log x)^{−A}).
  * `maiores_de_entrada`, `bilinear_de_entrada`, `gemeos_de_entrada`, `assintotica_de_entrada` :
                          os teoremas da sub-etapa 1.2 com `EntradaZf` no lugar de `Prop81`
                          (ζ = 3/4 nos dois últimos).

HIPÓTESES (não provadas aqui)
  * `EntradaZf ζ` (definida acima), hipótese própria da etapa 2.
  * nos corolários, as mesmas de H1Maiores: `MenoresReduzida` (hipótese própria, sub-etapa 1.3),
    `EHLonga`, `BVMoebius`.

DE ONDE VÊM AS HIPÓTESES
  * `EntradaZf ζ` decorre da GRH. Sem a GRH, decorre da região livre de zeros de
    Vinogradov–Korobov para L(s, ψ) com a cota de 1/L lá (alturas grandes) e da região clássica
    com o teorema de Siegel (alturas pequenas), para 2/3 < ζ < 1. Na PaperLib estão o teorema de
    Siegel com a cota de 1/L (`exists_norm_inv_LFunction_zeroFree_siegel`) e as somas de caracteres
    de Vinogradov–Korobov para módulo geral; a região de Vinogradov–Korobov para módulo geral é a
    sub-etapa 2.3.
-/
import H2Soma
import Mathlib.Tactic

open Complex Filter
open scoped Real

namespace H1Lichtman

/-- **A entrada analítica da Proposição 8.1.** Para cada B, C > 0 há m ≥ 0 e x₀ tais que, para
x ≥ x₀, todo caráter primitivo ψ de módulo q ≤ (log x)^B e todo |t| ≤ x^C, a função
Zf ψ = 1/L(·, ψ) (com o polo de ζ removido) é holomorfa no retângulo
[1 − (log x)^{−ζ}, 2] × [t − x³, t + x³] e limitada lá por (log x)^m. -/
def EntradaZf (ζ : ℝ) : Prop :=
  ∀ B C : ℝ, 0 < B → 0 < C → ∃ m x₀ : ℝ, 0 ≤ m ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      (q : ℝ) ≤ (Real.log x) ^ B → ∀ t : ℝ, |t| ≤ x ^ C →
      DifferentiableOn ℂ (Zf ψ)
          (Set.uIcc (1 - (Real.log x) ^ (-ζ)) 2 ×ℂ Set.uIcc (t - x ^ 3) (t + x ^ 3)) ∧
        ∀ s : ℂ, 1 - (Real.log x) ^ (-ζ) ≤ s.re → s.re ≤ 2 → |s.im - t| ≤ x ^ 3 →
          ‖Zf ψ s‖ ≤ (Real.log x) ^ m

theorem Mr_le {L ζ m : ℝ} (hL : 1 ≤ L) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hm : 0 ≤ m) :
    Mr (Real.exp (L ^ ζ)) (L ^ m) ≤ (2 ^ 26 + 2) * L ^ (26 + m) := by
  unfold Mr
  have hL0 : 0 < L := by linarith
  rw [Real.log_exp, abs_of_nonneg (Real.rpow_nonneg hL0.le m)]
  have h1 : L ^ ζ ≤ L := by
    calc L ^ ζ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hζ1
      _ = L := Real.rpow_one L
  have h2 : (1 + L ^ ζ) ^ 26 ≤ (2 * L) ^ 26 :=
    pow_le_pow_left₀ (by linarith [Real.rpow_pos_of_pos hL0 ζ]) (by linarith) 26
  have h3 : (2 * L) ^ 26 = 2 ^ 26 * L ^ (26 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast]; norm_num
  have h4 : L ^ (26 : ℝ) * L ^ m = L ^ (26 + m) := (Real.rpow_add hL0 _ _).symm
  have h5 : 1 ≤ L ^ (26 + m) := Real.one_le_rpow hL (by linarith)
  have hm0 : 0 ≤ L ^ m := Real.rpow_nonneg hL0.le m
  calc (1 + L ^ ζ) ^ 26 * L ^ m + 2 ≤ (2 * L) ^ 26 * L ^ m + 2 := by
        have := mul_le_mul_of_nonneg_right h2 hm0; linarith
    _ = 2 ^ 26 * L ^ (26 + m) + 2 := by rw [h3, mul_assoc, h4]
    _ ≤ (2 ^ 26 + 2) * L ^ (26 + m) := by nlinarith

theorem prop81_de_entrada {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) (hE : EntradaZf ζ) : Prop81 ζ := by
  intro δ B C A hδ hB hC hA
  obtain ⟨m, xE, hm, hE'⟩ := hE B C hB hC
  obtain ⟨cM, hcM⟩ : ∃ cM : ℝ, cM = 2 ^ 26 + 2 := ⟨_, rfl⟩
  obtain ⟨kM, hkM⟩ : ∃ kM : ℝ, kM = 26 + m := ⟨_, rfl⟩
  have e1 : ∀ᶠ L : ℝ in atTop, 1 ≤ L := eventually_ge_atTop 1
  have e2 : ∀ᶠ L : ℝ in atTop, 16 ≤ L ^ ζ := (tendsto_rpow_atTop hζ).eventually_ge_atTop 16
  have e3 := pot_le_exp hζ one_pos 1 B
  have e5 := pot_le_exp (show 0 < 1 - ζ by linarith) hδ (72 * cM) (kM + 2 * A)
  have e6 := pot_le_exp one_pos one_pos (7776 * cM) (kM + 2 * A)
  have e7 := pot_le_exp one_pos hδ 2 A
  have ex := Real.tendsto_log_atTop.eventually
    (e1.and (e2.and (e3.and (e5.and (e6.and e7)))))
  have ex2 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ δ := (tendsto_rpow_atTop hδ).eventually_ge_atTop 2
  have ex3 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  have ex4 : ∀ᶠ x : ℝ in atTop, xE ≤ x := eventually_ge_atTop xE
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (ex.and (ex2.and (ex3.and ex4)))
  refine ⟨5, x₀, by norm_num, fun x hx D hD1 hD2 u v hI q hq hqB χ t ht => ?_⟩
  obtain ⟨⟨hL1, hL16, hLB, hL5, hL6, hL7⟩, hxδ, hx1, hxE⟩ := hx₀ x hx
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log x := ⟨_, rfl⟩
  rw [← hL] at hL1 hL16 hLB hL5 hL6 hL7 hqB
  rw [← hL]
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  simp only [one_mul, Real.rpow_one] at hLB hL6 hL7
  -- η, z, X, h
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = L ^ (-ζ) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact Real.rpow_pos_of_pos hL0 _
  have hη16 : η ≤ 1 / 16 := by
    rw [hη, Real.rpow_neg hL0.le, one_div]
    exact inv_anti₀ (by norm_num) hL16
  have hz : CotaDoVazamento.zz ζ x = Real.exp (L ^ ζ) := by unfold CotaDoVazamento.zz; rw [hL]
  have hlogz : Real.log (CotaDoVazamento.zz ζ x) = L ^ ζ := by rw [hz, Real.log_exp]
  have hz3 : 3 ≤ CotaDoVazamento.zz ζ x := by
    rw [hz]
    have := Real.add_one_le_exp (L ^ ζ)
    linarith
  have hηz : η * Real.log (CotaDoVazamento.zz ζ x) ≤ 1 := by
    rw [hlogz, hη, Real.rpow_neg hL0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hL0 _).ne']
  have hqz : (q : ℝ) ≤ CotaDoVazamento.zz ζ x := by rw [hz]; linarith
  have hD2' : 2 ≤ D := le_trans hxδ hD1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = L ^ A := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; exact Real.rpow_pos_of_pos hL0 _
  have hh0 : 0 < D / X := div_pos (by linarith) hX0
  have hT1 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hZ : ∀ (q' : ℕ) [NeZero q'] (ψ : DirichletCharacter ℂ q'), ψ.IsPrimitive → q' ≤ q →
      DifferentiableOn ℂ (Zf ψ) (Set.uIcc (1 - η) 2 ×ℂ Set.uIcc (t - x ^ 3) (t + x ^ 3)) ∧
      ∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im - t| ≤ x ^ 3 → ‖Zf ψ s‖ ≤ L ^ m := by
    intro q' _ ψ hψ hq'
    have hq'B : (q' : ℝ) ≤ (Real.log x) ^ B := by
      rw [← hL]; exact le_trans (by exact_mod_cast hq') hqB
    have h := hE' x hxE q' ψ hψ hq'B t ht
    rw [← hL, ← hη] at h
    exact h
  -- a cota para parâmetros fixos
  have hcore := soma_aspera_le_ret (Kz := L ^ m) χ t hZ hq hqz hz3 hη0 hη16 hηz hT1 hh0 hD2' hI
  -- Mf ≤ cM L^kM
  have hMv : Mr (CotaDoVazamento.zz ζ x) (L ^ m) ≤ cM * L ^ kM := by
    rw [hz, hcM, hkM]
    exact Mr_le hL1 hζ hζ1.le hm
  have hMv0 : 0 ≤ Mr (CotaDoVazamento.zz ζ x) (L ^ m) := by
    unfold Mr
    have : 0 ≤ (1 + Real.log (CotaDoVazamento.zz ζ x)) ^ 26 * |L ^ m| :=
      mul_nonneg (pow_nonneg (by rw [hlogz]; linarith [Real.rpow_pos_of_pos hL0 ζ]) _)
        (abs_nonneg _)
    linarith
  have hX2 : X ^ 2 = L ^ (2 * A) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  have hLkA : 0 ≤ L ^ (2 * A) := Real.rpow_nonneg hL0.le _
  have hprod : L ^ kM * L ^ (2 * A) = L ^ (kM + 2 * A) := by rw [← Real.rpow_add hL0]
  -- F1
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(δ * L ^ (1 - ζ))) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hF1 : 72 * Mr (CotaDoVazamento.zz ζ x) (L ^ m) * X ^ 2 * E ≤ 1 := by
    rw [hX2]
    calc 72 * Mr (CotaDoVazamento.zz ζ x) (L ^ m) * L ^ (2 * A) * E ≤ 72 * (cM * L ^ kM) * L ^ (2 * A) * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hMv (by norm_num)) hLkA) hE0.le
      _ = 72 * cM * (L ^ kM * L ^ (2 * A)) * E := by ring
      _ = 72 * cM * L ^ (kM + 2 * A) * E := by rw [hprod]
      _ ≤ Real.exp (δ * L ^ (1 - ζ)) * E := mul_le_mul_of_nonneg_right hL5 hE0.le
      _ = 1 := by rw [hE, ← Real.exp_add]; simp
  -- F2
  have hF2 : 7776 * Mr (CotaDoVazamento.zz ζ x) (L ^ m) * X ^ 2 ≤ x := by
    rw [hX2]
    calc 7776 * Mr (CotaDoVazamento.zz ζ x) (L ^ m) * L ^ (2 * A) ≤ 7776 * (cM * L ^ kM) * L ^ (2 * A) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMv (by norm_num)) hLkA
      _ = 7776 * cM * (L ^ kM * L ^ (2 * A)) := by ring
      _ = 7776 * cM * L ^ (kM + 2 * A) := by rw [hprod]
      _ ≤ Real.exp L := hL6
      _ = x := by rw [hL, Real.exp_log hx0]
  -- F3
  have hF3 : 2 * X ≤ D := by
    rw [hX]
    refine le_trans hL7 (le_trans ?_ hD1)
    rw [Real.rpow_def_of_pos hx0, ← hL, mul_comm]
  -- as três parcelas
  have hDη : D ^ (-η) ≤ E := by
    rw [hη, hE, hL]
    exact D_pot_neg hx1 hD1 (by rw [← hL]; exact hL0)
  have hpa := num_a hMv0 (by linarith) hX0 (Real.rpow_nonneg (by linarith) _)
    (pot_tres_D (by linarith) hη0.le) hDη hF1
  have hpb := num_b (x := x) hMv0 (by linarith) hX0 hx1 hD2 hF2
  have hpc : 2 * (D / X) + 2 ≤ 3 * (D / X) := by
    have : 2 ≤ D / X := by rw [le_div_iff₀ hX0]; linarith
    linarith
  have htarget : 5 * D * L ^ (-A) = 5 * (D / X) := by
    rw [hX, Real.rpow_neg hL0.le]; ring
  rw [htarget]
  linarith [hcore, hpa, hpb, hpc]


/-! ## Os corolários da sub-etapa 1.2 com `EntradaZf` no lugar de `Prop81` -/

section Corolarios

open MostradoresEHLonga CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

theorem maiores_de_entrada {α β ζ : ℝ} (hα : 0 < α) (hβ1 : β < 1) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (hE : EntradaZf ζ) : MaioresArcos α β ζ eta0 :=
  maiores_de_prop81 hα hβ1 hζ (prop81_de_entrada hζ hζ1 hE)

theorem bilinear_de_entrada {α β ζ : ℝ} (hα : 0 < α) (hβ1 : β < 1) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (hE : EntradaZf ζ) (hmin : MenoresReduzida α β ζ eta0) : BilinearLichtman α β ζ :=
  bilinear_de_prop81 hα hβ1 hζ (prop81_de_entrada hζ hζ1 hE) hmin

theorem gemeos_de_entrada {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hE : EntradaZf (3 / 4))
    (hmin : MenoresReduzida (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4) eta0)
    (hBV : BVMoebius) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  gemeos_de_prop81 hc hc6 hEH (prop81_de_entrada (by norm_num) (by norm_num) hE) hmin hBV

theorem assintotica_de_entrada {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hE : EntradaZf (3 / 4))
    (hmin : MenoresReduzida (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4) eta0)
    (hBV : BVMoebius) (η' : ℝ) (hη' : 0 < η') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2) - SS * N| ≤ η' * N :=
  assintotica_de_prop81 hc hc6 hEH (prop81_de_entrada (by norm_num) (by norm_num) hE) hmin hBV η' hη'

end Corolarios

end H1Lichtman

#print axioms H1Lichtman.prop81_de_entrada
#print axioms H1Lichtman.maiores_de_entrada
#print axioms H1Lichtman.bilinear_de_entrada
#print axioms H1Lichtman.gemeos_de_entrada
#print axioms H1Lichtman.assintotica_de_entrada
