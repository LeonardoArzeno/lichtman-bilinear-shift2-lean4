/-
# As peças da cota do bloco, comparadas às formas pequenas   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

O QUE ESTÁ PROVADO
  Para cada peça da cota de `bloco_cota`, uma cota da forma
    C·A·u^{−q},  C·A·u^p·exp(−u^κ)  ou  C·u^p·exp(θu + E),
  a partir de cotas dos átomos (hipóteses no enunciado). Álgebra pura.
-/
import VazamentoNiveis
import Mathlib.Tactic

open Filter Topology MostradoresEHLonga

namespace CotaDoVazamento

theorem rpow_le_self' {u a : ℝ} (hu : 1 ≤ u) (ha : a ≤ 1) : u ^ a ≤ u := by
  calc u ^ a ≤ u ^ (1 : ℝ) := rpow_le_rpow_exp hu ha
    _ = u := Real.rpow_one u

theorem K1n {C : ℝ} (hC : 0 ≤ C) {q : ℕ} (hq : 1 ≤ q) :
    Peq (fun A => C * A / (Real.log A) ^ q) := by
  refine Peq_le (K1 hC (a := -1) (by norm_num)) ?_
  filter_upwards [ev_log (eventually_ge_atTop (1 : ℝ))] with A hu
  have hu0 : 0 < Real.log A := by linarith
  have h1 : Real.log A ≤ (Real.log A) ^ q := le_self_pow₀ hu (by omega)
  have hCA : 0 ≤ C * (A : ℝ) := mul_nonneg hC (Nat.cast_nonneg A)
  rw [Real.rpow_neg_one]
  calc C * A / (Real.log A) ^ q ≤ C * A / Real.log A := div_le_div_of_nonneg_left hCA hu0 h1
    _ = C * A * (Real.log A)⁻¹ := by ring

theorem exp_K3 {C u E D γ θ : ℝ} {p : ℕ} (hC : 0 ≤ C) (hu : 0 ≤ u) (hE : E ≤ D * u ^ γ) :
    C * u ^ p * Real.exp (θ * u + E) ≤ C * u ^ p * Real.exp (θ * u + D * u ^ γ) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg hC (pow_nonneg hu p))

/-! ## Parte excepcional e resto -/

theorem peca_X1a {M Hm FY L2 NH C₁ u E : ℝ} {p : ℕ} (hu : 1 ≤ u) (hHm0 : 0 ≤ Hm)
    (hHm : Hm ≤ 3 * (|M| + 1) * u) (hNH0 : 0 ≤ NH) (hNH : NH ≤ C₁ * u ^ p) (hC₁ : 0 ≤ C₁)
    (hFY0 : 0 ≤ FY) (hFY : FY ≤ Real.exp E) (hL0 : 0 ≤ L2) (hL : L2 ≤ 2 * u) :
    Hm * NH * (FY * L2) ≤ (6 * (|M| + 1) * C₁) * u ^ (p + 2) * Real.exp (0 * u + E) := by
  have hu0 : 0 ≤ u := by linarith
  have hM0 : 0 ≤ 3 * (|M| + 1) * u := mul_nonneg (by positivity) hu0
  calc Hm * NH * (FY * L2) ≤ (3 * (|M| + 1) * u) * (C₁ * u ^ p) * (Real.exp E * (2 * u)) :=
        mul_le_mul (mul_le_mul hHm hNH hNH0 hM0) (mul_le_mul hFY hL hL0 (Real.exp_pos _).le)
          (mul_nonneg hFY0 hL0) (mul_nonneg hM0 (mul_nonneg hC₁ (pow_nonneg hu0 _)))
    _ = _ := by rw [zero_mul, zero_add]; ring

theorem peca_X1b {M Hm NH Ck Λ u c σ αβ E1 : ℝ} {A : ℕ} {B : ℕ} (hu : 1 ≤ u)
    (hHm0 : 0 ≤ Hm) (hHm : Hm ≤ 3 * (|M| + 1) * u ^ c) (hNH0 : 0 ≤ NH) (hNH : NH ≤ Ck * u ^ σ)
    (hCk : 0 ≤ Ck) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * u ^ c) (hE1 : 0 ≤ E1)
    (hB : u ^ αβ ≤ 2 * 2 ^ B) (hσ : σ = (αβ - 2 * c) / 2) :
    Hm * NH * (12 * A * Λ * (E1 / 2 ^ B))
      ≤ (3 * (|M| + 1) * Ck * 12 * 4 * E1 * 2) * A * u ^ (-σ) := by
  have hu0 : 0 < u := by linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have h2B : (0 : ℝ) < 2 ^ B := by positivity
  have hpos : 0 < u ^ αβ := Real.rpow_pos_of_pos hu0 _
  have hinv : 1 / (2 : ℝ) ^ B ≤ 2 * u ^ (-αβ) := by
    rw [Real.rpow_neg hu0.le, div_le_iff₀ h2B,
      show 2 * (u ^ αβ)⁻¹ * 2 ^ B = (2 * 2 ^ B) / u ^ αβ by ring, le_div_iff₀ hpos]
    linarith
  have hc0 : 0 ≤ u ^ c := Real.rpow_nonneg hu0.le c
  have hM0 : 0 ≤ 3 * (|M| + 1) * u ^ c := mul_nonneg (by positivity) hc0
  have hE : E1 / 2 ^ B ≤ E1 * (2 * u ^ (-αβ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv hE1
  have hr0 : 0 ≤ u ^ (-αβ) := Real.rpow_nonneg hu0.le _
  have hs0 : 0 ≤ u ^ σ := Real.rpow_nonneg hu0.le _
  calc Hm * NH * (12 * A * Λ * (E1 / 2 ^ B))
      ≤ (3 * (|M| + 1) * u ^ c) * (Ck * u ^ σ) *
          (12 * A * (4 * u ^ c) * (E1 * (2 * u ^ (-αβ)))) := by
        apply mul_le_mul (mul_le_mul hHm hNH hNH0 hM0) _
          (mul_nonneg (mul_nonneg (by positivity) hΛ0) (div_nonneg hE1 h2B.le))
          (mul_nonneg hM0 (mul_nonneg hCk hs0))
        apply mul_le_mul (mul_le_mul_of_nonneg_left hΛ (by positivity)) hE
          (div_nonneg hE1 h2B.le) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hc0))
    _ = (3 * (|M| + 1) * Ck * 12 * 4 * E1 * 2) * A * (u ^ c * u ^ σ * u ^ c * u ^ (-αβ)) := by
        ring
    _ = (3 * (|M| + 1) * Ck * 12 * 4 * E1 * 2) * A * u ^ (-σ) := by
        congr 1
        rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
        congr 1; rw [hσ]; ring

theorem peca_X1c {M Hm NH C₁ Λ u F κ : ℝ} {A : ℕ} {p : ℕ} (hu : 1 ≤ u) (hHm0 : 0 ≤ Hm)
    (hHm : Hm ≤ 3 * (|M| + 1) * u) (hNH0 : 0 ≤ NH) (hNH : NH ≤ C₁ * u ^ p) (hC₁ : 0 ≤ C₁)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * u) (hF0 : 0 ≤ F) (hF : F ≤ Real.exp (-u ^ κ)) :
    Hm * NH * (12 * A * Λ * (4 * F))
      ≤ (3 * (|M| + 1) * C₁ * 12 * 4 * 4) * A * u ^ (p + 2) * Real.exp (-u ^ κ) := by
  have hu0 : 0 ≤ u := by linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hM0 : 0 ≤ 3 * (|M| + 1) * u := mul_nonneg (by positivity) hu0
  calc Hm * NH * (12 * A * Λ * (4 * F))
      ≤ (3 * (|M| + 1) * u) * (C₁ * u ^ p) * (12 * A * (4 * u) * (4 * Real.exp (-u ^ κ))) := by
        apply mul_le_mul (mul_le_mul hHm hNH hNH0 hM0) _
          (mul_nonneg (mul_nonneg (by positivity) hΛ0) (by positivity))
          (mul_nonneg hM0 (mul_nonneg hC₁ (pow_nonneg hu0 _)))
        apply mul_le_mul (mul_le_mul_of_nonneg_left hΛ (by positivity))
          (mul_le_mul_of_nonneg_left hF (by norm_num)) (by positivity)
          (mul_nonneg (by positivity) (by linarith))
    _ = _ := by ring

theorem peca_X1d {M Hm NH Ck u c σ C₃ L2 : ℝ} {A : ℕ} (hu : 1 ≤ u)
    (hHm0 : 0 ≤ Hm) (hHm : Hm ≤ 3 * (|M| + 1) * u ^ c) (hNH0 : 0 ≤ NH) (hNH : NH ≤ Ck * u ^ σ)
    (hCk : 0 ≤ Ck) (hC₃ : 0 ≤ C₃) (hL : u ≤ L2) :
    Hm * NH * (4 * (C₃ * (2 * A) / L2 ^ (2 : ℝ)))
      ≤ (3 * (|M| + 1) * Ck * 4 * (2 * C₃)) * A * u ^ (c + σ - 2) := by
  have hu0 : 0 < u := by linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hc0 : 0 ≤ u ^ c := Real.rpow_nonneg hu0.le c
  have hs0 : 0 ≤ u ^ σ := Real.rpow_nonneg hu0.le σ
  have hM0 : 0 ≤ 3 * (|M| + 1) * u ^ c := mul_nonneg (by positivity) hc0
  have hL2 : u ^ (2 : ℝ) ≤ L2 ^ (2 : ℝ) := Real.rpow_le_rpow hu0.le hL (by norm_num)
  have hu2 : 0 < u ^ (2 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hEbv : C₃ * (2 * A) / L2 ^ (2 : ℝ) ≤ 2 * C₃ * A * u ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hu0.le]
    calc C₃ * (2 * A) / L2 ^ (2 : ℝ) ≤ C₃ * (2 * A) / u ^ (2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hu2 hL2
      _ = 2 * C₃ * A * (u ^ (2 : ℝ))⁻¹ := by ring
  have hE0 : 0 ≤ C₃ * (2 * A) / L2 ^ (2 : ℝ) := div_nonneg (by positivity) (hu2.le.trans hL2)
  have hr0 : 0 ≤ u ^ (-(2 : ℝ)) := Real.rpow_nonneg hu0.le _
  calc Hm * NH * (4 * (C₃ * (2 * A) / L2 ^ (2 : ℝ)))
      ≤ (3 * (|M| + 1) * u ^ c) * (Ck * u ^ σ) * (4 * (2 * C₃ * A * u ^ (-(2 : ℝ)))) := by
        apply mul_le_mul (mul_le_mul hHm hNH hNH0 hM0)
          (mul_le_mul_of_nonneg_left hEbv (by norm_num)) (by positivity)
          (mul_nonneg hM0 (mul_nonneg hCk hs0))
    _ = (3 * (|M| + 1) * Ck * 4 * (2 * C₃)) * A * (u ^ c * u ^ σ * u ^ (-(2 : ℝ))) := by ring
    _ = _ := by
        congr 1
        rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
        congr 1 <;> ring

theorem peca_X2 {M Hm FY u E S2A L2 : ℝ} (hu : 1 ≤ u) (hHm0 : 0 ≤ Hm)
    (hHm : Hm ≤ 3 * (|M| + 1) * u) (hFY0 : 0 ≤ FY) (hFY : FY ≤ Real.exp E)
    (hS0 : 0 ≤ S2A) (hS : S2A ≤ 2 * Real.exp (u / 2)) (hL0 : 0 ≤ L2) (hL : L2 ≤ 2 * u) :
    Hm * FY * (2 * S2A * L2) ≤ (24 * (|M| + 1)) * u ^ 2 * Real.exp (1 / 2 * u + E) := by
  have hu0 : 0 ≤ u := by linarith
  have hM0 : 0 ≤ 3 * (|M| + 1) * u := mul_nonneg (by positivity) hu0
  calc Hm * FY * (2 * S2A * L2) ≤ (3 * (|M| + 1) * u) * Real.exp E *
        (2 * (2 * Real.exp (u / 2)) * (2 * u)) := by
        apply mul_le_mul (mul_le_mul hHm hFY hFY0 hM0) _
          (mul_nonneg (mul_nonneg (by norm_num) hS0) hL0) (mul_nonneg hM0 (Real.exp_pos _).le)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) hL hL0 (by positivity)
    _ = (24 * (|M| + 1)) * u ^ 2 * (Real.exp (u / 2) * Real.exp E) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-! ## Tipo II -/

theorem raiz_Y1 {M Hm Λ u K : ℝ} {A : ℕ} (hu : 1 ≤ u) (hHm0 : 0 ≤ Hm)
    (hHm : Hm ≤ 3 * (|M| + 1) * u) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * u) (hK : 0 ≤ K) :
    Real.sqrt (5 * Hm ^ 2 * Λ ^ 3 * K * (A : ℝ) ^ 2 * u ^ (-(60 : ℝ)))
      ≤ Real.sqrt (2880 * (|M| + 1) ^ 2 * K) * ((A : ℝ) / u ^ 27) := by
  have hu0 : 0 < u := by linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hrp : u ^ (-(60 : ℝ)) = (u ^ 60)⁻¹ := by
    rw [Real.rpow_neg hu0.le, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrp]
  have hw : 0 ≤ (u ^ 60)⁻¹ := inv_nonneg.mpr (by positivity)
  have h1 : Hm ^ 2 ≤ (3 * (|M| + 1) * u) ^ 2 := pow_le_pow_left₀ hHm0 hHm 2
  have h2 : Λ ^ 3 ≤ (4 * u) ^ 3 := pow_le_pow_left₀ hΛ0 hΛ 3
  have hR0 : 0 ≤ 5 * K * (A : ℝ) ^ 2 * (u ^ 60)⁻¹ := by positivity
  have hin : 5 * Hm ^ 2 * Λ ^ 3 * K * (A : ℝ) ^ 2 * (u ^ 60)⁻¹
      ≤ (2880 * (|M| + 1) ^ 2 * K) * ((A : ℝ) / u ^ 27) ^ 2 := by
    calc 5 * Hm ^ 2 * Λ ^ 3 * K * (A : ℝ) ^ 2 * (u ^ 60)⁻¹
        = Hm ^ 2 * Λ ^ 3 * (5 * K * (A : ℝ) ^ 2 * (u ^ 60)⁻¹) := by ring
      _ ≤ (3 * (|M| + 1) * u) ^ 2 * (4 * u) ^ 3 * (5 * K * (A : ℝ) ^ 2 * (u ^ 60)⁻¹) := by
          apply mul_le_mul_of_nonneg_right _ hR0
          exact mul_le_mul h1 h2 (pow_nonneg hΛ0 3) (sq_nonneg _)
      _ = (2880 * (|M| + 1) ^ 2 * K) * (A : ℝ) ^ 2 * (u ^ 5 * (u ^ 60)⁻¹) := by ring
      _ ≤ (2880 * (|M| + 1) ^ 2 * K) * (A : ℝ) ^ 2 * (u ^ 54)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have e : u ^ 5 * (u ^ 60)⁻¹ = (u ^ 55)⁻¹ := by field_simp
          rw [e]
          apply inv_anti₀ (by positivity)
          calc u ^ 54 = u ^ 54 * 1 := (mul_one _).symm
            _ ≤ u ^ 54 * u := mul_le_mul_of_nonneg_left hu (by positivity)
            _ = u ^ 55 := by ring
      _ = (2880 * (|M| + 1) ^ 2 * K) * ((A : ℝ) / u ^ 27) ^ 2 := by
          rw [div_pow, ← pow_mul]; ring
  calc Real.sqrt (5 * Hm ^ 2 * Λ ^ 3 * K * (A : ℝ) ^ 2 * (u ^ 60)⁻¹)
      ≤ Real.sqrt ((2880 * (|M| + 1) ^ 2 * K) * ((A : ℝ) / u ^ 27) ^ 2) := Real.sqrt_le_sqrt hin
    _ = Real.sqrt (2880 * (|M| + 1) ^ 2 * K) * ((A : ℝ) / u ^ 27) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem peca_Y1 {M Hm Λ u K nT P J S2 : ℝ} {A : ℕ} {B : ℕ} (hu : 1 ≤ u) (hHm0 : 0 ≤ Hm)
    (hHm : Hm ≤ 3 * (|M| + 1) * u) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * u) (hK : 0 ≤ K)
    (hB : (2 : ℝ) ^ B ≤ u) (hnT0 : 0 ≤ nT) (hnT : nT ≤ 3 * u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 10)
    (hJ0 : 0 ≤ J) (hJ : J ≤ S2 * u) :
    (2 : ℝ) ^ B * (nT * P * (2 * (J * Real.sqrt (5 * Hm ^ 2 * Λ ^ 3 * K * (A : ℝ) ^ 2 *
        u ^ (-(60 : ℝ))))))
      ≤ (6 * S2 * Real.sqrt (2880 * (|M| + 1) ^ 2 * K)) * A / u ^ 14 := by
  have hu0 : 0 < u := by linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hsq := raiz_Y1 (A := A) hu hHm0 hHm hΛ0 hΛ hK
  set D := Real.sqrt (2880 * (|M| + 1) ^ 2 * K)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hq0 : 0 ≤ (A : ℝ) / u ^ 27 := by positivity
  have hS2 : 0 ≤ S2 * u := hJ0.trans hJ
  have hX0 : 0 ≤ Real.sqrt (5 * Hm ^ 2 * Λ ^ 3 * K * (A : ℝ) ^ 2 * u ^ (-(60 : ℝ))) :=
    Real.sqrt_nonneg _
  calc (2 : ℝ) ^ B * (nT * P * (2 * (J * Real.sqrt (5 * Hm ^ 2 * Λ ^ 3 * K * (A : ℝ) ^ 2 *
          u ^ (-(60 : ℝ))))))
      ≤ u * (3 * u * u ^ 10 * (2 * ((S2 * u) * (D * ((A : ℝ) / u ^ 27))))) := by
        apply mul_le_mul hB _ (by positivity) hu0.le
        apply mul_le_mul (mul_le_mul hnT hP hP0 (by linarith)) _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hJ hsq hX0 hS2
    _ = (6 * S2 * D) * A / u ^ 14 := by field_simp; ring

theorem peca_Y2a {M Hm Λ u nT P L2 : ℝ} {A : ℕ} {B : ℕ} (hu : 1 ≤ u) (hHm0 : 0 ≤ Hm)
    (hHm : Hm ≤ 3 * (|M| + 1) * u) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * u) (hB : (2 : ℝ) ^ B ≤ u)
    (hnT0 : 0 ≤ nT) (hnT : nT ≤ 3 * u) (hP : u ^ 10 / 2 ≤ P) (hL0 : 0 ≤ L2) (hL : L2 ≤ 2 * u) :
    (2 : ℝ) ^ B * (L2 * Hm * (24 * A * Λ * nT / P))
      ≤ (3456 * (|M| + 1)) * A / u ^ 5 := by
  have hu0 : 0 < u := by linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hu10 : 0 < u ^ 10 / 2 := by positivity
  have hM0 : 0 ≤ 3 * (|M| + 1) * u := mul_nonneg (by positivity) hu0.le
  have hq : 24 * A * Λ * nT / P ≤ 24 * A * (4 * u) * (3 * u) / (u ^ 10 / 2) := by
    calc 24 * A * Λ * nT / P ≤ 24 * A * (4 * u) * (3 * u) / P := by
          apply div_le_div_of_nonneg_right _ (hu10.le.trans hP)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hΛ (by positivity)) hnT hnT0 (by positivity)
      _ ≤ 24 * A * (4 * u) * (3 * u) / (u ^ 10 / 2) :=
          div_le_div_of_nonneg_left (by positivity) hu10 hP
  have hq0 : 0 ≤ 24 * A * Λ * nT / P := div_nonneg (by positivity) (hu10.le.trans hP)
  calc (2 : ℝ) ^ B * (L2 * Hm * (24 * A * Λ * nT / P))
      ≤ u * ((2 * u) * (3 * (|M| + 1) * u) * (24 * A * (4 * u) * (3 * u) / (u ^ 10 / 2))) := by
        apply mul_le_mul hB _ (by positivity) hu0.le
        exact mul_le_mul (mul_le_mul hL hHm hHm0 (by linarith)) hq hq0 (by positivity)
    _ = (3456 * (|M| + 1)) * A / u ^ 5 := by field_simp; ring

theorem peca_Y2b {M Hm Λ u L2 FY E T1 : ℝ} {B : ℕ} (hu : 1 ≤ u) (hHm0 : 0 ≤ Hm)
    (hHm : Hm ≤ 3 * (|M| + 1) * u) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * u) (hB : (2 : ℝ) ^ B ≤ u)
    (hL0 : 0 ≤ L2) (hL : L2 ≤ 2 * u) (hFY0 : 0 ≤ FY) (hFY : FY ≤ Real.exp E) (hE : 0 ≤ E)
    (hT0 : 0 ≤ T1) (hT : T1 ≤ 8 * Real.exp (49 / 50 * u)) :
    (2 : ℝ) ^ B * (L2 * Hm * (8 * (Λ + FY) * T1))
      ≤ (1920 * (|M| + 1)) * u ^ 4 * Real.exp (49 / 50 * u + E) := by
  have hu0 : 0 ≤ u := by linarith
  have hM0 : 0 ≤ 3 * (|M| + 1) * u := mul_nonneg (by positivity) hu0
  have he1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have hsum : Λ + FY ≤ 5 * u * Real.exp E := by nlinarith
  calc (2 : ℝ) ^ B * (L2 * Hm * (8 * (Λ + FY) * T1))
      ≤ u * ((2 * u) * (3 * (|M| + 1) * u) * (8 * (5 * u * Real.exp E) * (8 * Real.exp (49 / 50 * u)))) := by
        apply mul_le_mul hB _ (by positivity) hu0
        apply mul_le_mul (mul_le_mul hL hHm hHm0 (by linarith)) _ (by positivity) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num)) hT hT0 (by positivity)
    _ = (1920 * (|M| + 1)) * u ^ 4 * (Real.exp (49 / 50 * u) * Real.exp E) := by ring
    _ = _ := by rw [← Real.exp_add]

theorem peca_Y3a {M Hm Λ u L2 Bn α : ℝ} {A : ℕ} {B : ℕ} (hu : 1 ≤ u) (hHm0 : 0 ≤ Hm)
    (hHm : Hm ≤ 3 * (|M| + 1) * u) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * u) (hB : (2 : ℝ) ^ B ≤ u)
    (hL0 : 0 ≤ L2) (hL : L2 ≤ 2 * u) (hBn0 : 0 ≤ Bn) (hBn : Bn ≤ 2 * u) :
    (2 : ℝ) ^ B * (2 * Hm * L2 * (8 * A * (1 + L2) * (62 * Bn / Real.exp (u ^ α)) * Λ))
      ≤ (142848 * (|M| + 1)) * A * u ^ 6 * Real.exp (-u ^ α) := by
  have hu0 : 0 ≤ u := by linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hM0 : 0 ≤ 3 * (|M| + 1) * u := mul_nonneg (by positivity) hu0
  have hexp : 62 * Bn / Real.exp (u ^ α) ≤ 62 * (2 * u) * Real.exp (-u ^ α) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hq0 : 0 ≤ 62 * Bn / Real.exp (u ^ α) := div_nonneg (by linarith) (Real.exp_pos _).le
  calc (2 : ℝ) ^ B * (2 * Hm * L2 * (8 * A * (1 + L2) * (62 * Bn / Real.exp (u ^ α)) * Λ))
      ≤ u * (2 * (3 * (|M| + 1) * u) * (2 * u) *
          (8 * A * (3 * u) * (62 * (2 * u) * Real.exp (-u ^ α)) * (4 * u))) := by
        apply mul_le_mul hB _ (by positivity) hu0
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hHm (by norm_num)) hL hL0
          (by positivity)) _ (by positivity) (by positivity)
        apply mul_le_mul _ hΛ hΛ0 (by positivity)
        apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hexp hq0
          (by positivity)
    _ = _ := by ring

theorem peca_Y3b {M Hm u L2 S2A Pm FY E E' : ℝ} {B : ℕ} (hu : 1 ≤ u) (hHm0 : 0 ≤ Hm)
    (hHm : Hm ≤ 3 * (|M| + 1) * u) (hB : (2 : ℝ) ^ B ≤ u) (hL0 : 0 ≤ L2) (hL : L2 ≤ 2 * u)
    (hS0 : 0 ≤ S2A) (hS : S2A ≤ 2 * Real.exp (u / 2)) (hPm0 : 0 ≤ Pm) (hPm : Pm ≤ Real.exp E')
    (hFY0 : 0 ≤ FY) (hFY : FY ≤ Real.exp E) :
    (2 : ℝ) ^ B * (2 * Hm * L2 * (4 * S2A * Pm * FY))
      ≤ (96 * (|M| + 1)) * u ^ 3 * Real.exp (1 / 2 * u + (E' + E)) := by
  have hu0 : 0 ≤ u := by linarith
  have hM0 : 0 ≤ 3 * (|M| + 1) * u := mul_nonneg (by positivity) hu0
  calc (2 : ℝ) ^ B * (2 * Hm * L2 * (4 * S2A * Pm * FY))
      ≤ u * (2 * (3 * (|M| + 1) * u) * (2 * u) *
          (4 * (2 * Real.exp (u / 2)) * Real.exp E' * Real.exp E)) := by
        apply mul_le_mul hB _ (by positivity) hu0
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hHm (by norm_num)) hL hL0
          (by positivity)) _ (by positivity) (by positivity)
        apply mul_le_mul _ hFY hFY0 (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) hPm hPm0 (by positivity)
    _ = (96 * (|M| + 1)) * u ^ 3 * (Real.exp (u / 2) * Real.exp E' * Real.exp E) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-! ## Tipo I -/

theorem G_le {M Hm u L2 LW : ℝ} {B : ℕ} (hu : 1 ≤ u) (hHm0 : 0 ≤ Hm)
    (hHm : Hm ≤ 3 * (|M| + 1) * u) (hB : (2 : ℝ) ^ B ≤ u) (hL0 : 0 ≤ L2) (hL : L2 ≤ 2 * u)
    (hW0 : 0 ≤ LW) (hW : LW ≤ u / 50) :
    0 ≤ (2 : ℝ) ^ B * 2 ^ B * (2 * L2 + 3 * LW) * Hm ∧
      (2 : ℝ) ^ B * 2 ^ B * (2 * L2 + 3 * LW) * Hm ≤ 15 * (|M| + 1) * u ^ 4 := by
  have hu0 : 0 ≤ u := by linarith
  have hF0 : 0 ≤ 2 * L2 + 3 * LW := by linarith
  have hF : 2 * L2 + 3 * LW ≤ 5 * u := by linarith
  refine ⟨by positivity, ?_⟩
  calc (2 : ℝ) ^ B * 2 ^ B * (2 * L2 + 3 * LW) * Hm ≤ u * u * (5 * u) * (3 * (|M| + 1) * u) := by
        apply mul_le_mul (mul_le_mul (mul_le_mul hB hB (by positivity) hu0) hF hF0
          (mul_nonneg hu0 hu0)) hHm hHm0 (by positivity)
    _ = 15 * (|M| + 1) * u ^ 4 := by ring

theorem peca_Z1a {M G u Λ LQ F κ : ℝ} {A : ℕ} (hu : 1 ≤ u) (hG0 : 0 ≤ G)
    (hG : G ≤ 15 * (|M| + 1) * u ^ 4) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * u) (hQ0 : 0 ≤ 1 + LQ)
    (hQ : 1 + LQ ≤ u) (hF0 : 0 ≤ F) (hF : F ≤ Real.exp (-u ^ κ)) :
    G * (4 * A * Λ * (1 + LQ) * F) ≤ (240 * (|M| + 1)) * A * u ^ 6 * Real.exp (-u ^ κ) := by
  have hu0 : 0 ≤ u := by linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc G * (4 * A * Λ * (1 + LQ) * F)
      ≤ (15 * (|M| + 1) * u ^ 4) * (4 * A * (4 * u) * u * Real.exp (-u ^ κ)) := by
        apply mul_le_mul hG _ (by positivity) (by positivity)
        apply mul_le_mul _ hF hF0 (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hΛ (by positivity)) hQ hQ0 (by positivity)
    _ = _ := by ring

theorem peca_Z1b {M G u FY Q πR E E2 : ℝ} (hu : 1 ≤ u) (hG0 : 0 ≤ G)
    (hG : G ≤ 15 * (|M| + 1) * u ^ 4) (hFY0 : 0 ≤ FY) (hFY : FY ≤ Real.exp E) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ Real.exp (u / 25)) (hπ0 : 0 ≤ πR) (hπ : πR ≤ Real.exp E2) :
    G * (2 * FY * Q * πR) ≤ (30 * (|M| + 1)) * u ^ 4 * Real.exp (1 / 25 * u + (E + E2)) := by
  have hu0 : 0 ≤ u := by linarith
  calc G * (2 * FY * Q * πR)
      ≤ (15 * (|M| + 1) * u ^ 4) * (2 * Real.exp E * Real.exp (u / 25) * Real.exp E2) := by
        apply mul_le_mul hG _ (by positivity) (by positivity)
        apply mul_le_mul _ hπ hπ0 (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hFY (by norm_num)) hQ hQ0 (by positivity)
    _ = (30 * (|M| + 1)) * u ^ 4 * (Real.exp (u / 25) * Real.exp E * Real.exp E2) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

theorem peca_Z2a {M G u Λ LQ X F κ : ℝ} {A : ℕ} (hu : 1 ≤ u) (hG0 : 0 ≤ G)
    (hG : G ≤ 15 * (|M| + 1) * u ^ 4) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * u) (hQ0 : 0 ≤ 1 + LQ)
    (hQ : 1 + LQ ≤ u) (hX0 : 0 ≤ X) (hX : X ≤ Real.exp 40 * u) (hF0 : 0 ≤ F)
    (hF : F ≤ Real.exp (-u ^ κ)) :
    G * (4 * A * Λ * (1 + LQ) * X * F)
      ≤ (240 * Real.exp 40 * (|M| + 1)) * A * u ^ 7 * Real.exp (-u ^ κ) := by
  have hu0 : 0 ≤ u := by linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc G * (4 * A * Λ * (1 + LQ) * X * F)
      ≤ (15 * (|M| + 1) * u ^ 4) * (4 * A * (4 * u) * u * (Real.exp 40 * u) * Real.exp (-u ^ κ)) := by
        apply mul_le_mul hG _ (by positivity) (by positivity)
        apply mul_le_mul _ hF hF0 (by positivity)
        apply mul_le_mul _ hX hX0 (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hΛ (by positivity)) hQ hQ0 (by positivity)
    _ = _ := by ring

theorem peca_Z2b {M G u FY Q R1 πR Ps E E2 E3 : ℝ} (hu : 1 ≤ u) (hG0 : 0 ≤ G)
    (hG : G ≤ 15 * (|M| + 1) * u ^ 4) (hFY0 : 0 ≤ FY) (hFY : FY ≤ Real.exp E) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ Real.exp (u / 25)) (hR0 : 0 ≤ R1) (hR : R1 ≤ 2 * u) (hπ0 : 0 ≤ πR)
    (hπ : πR ≤ Real.exp E2) (hP0 : 0 ≤ Ps) (hP : Ps ≤ Real.exp E3) :
    G * (2 * FY * Q * (R1 * πR) * Ps)
      ≤ (60 * (|M| + 1)) * u ^ 5 * Real.exp (1 / 25 * u + (E + E2 + E3)) := by
  have hu0 : 0 ≤ u := by linarith
  calc G * (2 * FY * Q * (R1 * πR) * Ps)
      ≤ (15 * (|M| + 1) * u ^ 4) * (2 * Real.exp E * Real.exp (u / 25) *
          ((2 * u) * Real.exp E2) * Real.exp E3) := by
        apply mul_le_mul hG _ (by positivity) (by positivity)
        apply mul_le_mul _ hP hP0 (by positivity)
        apply mul_le_mul _ (mul_le_mul hR hπ hπ0 (by linarith)) (mul_nonneg hR0 hπ0) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hFY (by norm_num)) hQ hQ0 (by positivity)
    _ = (60 * (|M| + 1)) * u ^ 5 * (Real.exp (u / 25) * Real.exp E * Real.exp E2 * Real.exp E3) := by
        ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf

theorem peca_Z3 {M G u Λ K₂ LAY : ℝ} {A : ℕ} (hA : 2 ≤ A) (hu : 1 ≤ u) (hG0 : 0 ≤ G)
    (hG : G ≤ 15 * (|M| + 1) * u ^ 4) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * u) (hK₂ : 0 ≤ K₂)
    (hLAY : u / 2 ≤ LAY) :
    G * (2 * K₂ * (2 * A + 2) * Λ / LAY ^ (20 : ℝ))
      ≤ (360 * 2 ^ 20 * (|M| + 1) * K₂) * A / u ^ 15 := by
  have hu0 : 0 < u := by linarith
  have hA0 : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hLAY0 : 0 < LAY := by linarith
  have hpow : (u / 2) ^ 20 ≤ LAY ^ (20 : ℝ) := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hLAY 20
  have hu20 : 0 < (u / 2) ^ 20 := by positivity
  have hq : 2 * K₂ * (2 * A + 2) * Λ / LAY ^ (20 : ℝ) ≤ 2 * K₂ * (3 * A) * (4 * u) / (u / 2) ^ 20 := by
    calc 2 * K₂ * (2 * A + 2) * Λ / LAY ^ (20 : ℝ) ≤ 2 * K₂ * (3 * A) * (4 * u) / LAY ^ (20 : ℝ) := by
          apply div_le_div_of_nonneg_right _ (hu20.le.trans hpow)
          apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hΛ hΛ0
            (by positivity)
      _ ≤ 2 * K₂ * (3 * A) * (4 * u) / (u / 2) ^ 20 :=
          div_le_div_of_nonneg_left (by positivity) hu20 hpow
  have hq0 : 0 ≤ 2 * K₂ * (2 * A + 2) * Λ / LAY ^ (20 : ℝ) :=
    div_nonneg (by positivity) (hu20.le.trans hpow)
  calc G * (2 * K₂ * (2 * A + 2) * Λ / LAY ^ (20 : ℝ))
      ≤ (15 * (|M| + 1) * u ^ 4) * (2 * K₂ * (3 * A) * (4 * u) / (u / 2) ^ 20) :=
        mul_le_mul hG hq hq0 (by positivity)
    _ = _ := by field_simp; ring

end CotaDoVazamento

#print axioms CotaDoVazamento.peca_X1b
#print axioms CotaDoVazamento.peca_X1d
#print axioms CotaDoVazamento.peca_Y1
#print axioms CotaDoVazamento.peca_Y3a
#print axioms CotaDoVazamento.peca_Y3b
#print axioms CotaDoVazamento.peca_Z2b
#print axioms CotaDoVazamento.peca_Z3
