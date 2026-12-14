/-
# O regime para L grande, lote E (ce, τ, T2)   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Verificação, para L grande, dos campos
  ce, tau e T2 de `Regime` (H13Regime) — os últimos.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (para L grande, com as hipóteses de cada enunciado)
  * `ev_ce` (0 ≤ β, 0 ≤ jj, β + jj < 1/2): 17(2(512R·18·2^E·e^{2L^β} + 1) + 1) ≤ 16·e^{2R}.
  * `ev_tau` (0 < δ' ≤ 1, 0 ≤ γ₀ < 1, C₁, A₁ ≥ 0): o termo τ̄ ≤ L^{−2R·A₁}/3.
  * `ev_T2` (0 < α, β, jj ≥ 0, jj ≤ 1, β + jj ≤ 1, δ' > 0, γ₀ < 1, A₀, C₁ ≥ 0, k ≥ 1):
        E·2L^{2C}·337L^{3A₀}·(495·εb + C₁·G⁷/κ²) ≤ L^{−A}/3.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * δ' = min(δ, 1), γ₀ = β/2 + 3/4, jj = (1 − 2β)/4.
-/
import H13RegimeD
import Mathlib.Tactic

open Filter Topology

namespace H1Lichtman

theorem ev_ce {β jj : ℝ} (hβ : 0 ≤ β) (hjj : 0 ≤ jj) (hβj : β + jj < 1 / 2) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, 17 * (2 * (512 * (Rg.R L : ℝ) * (18 * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β)) + 1) + 1)
      ≤ 16 * Real.exp (2 * Rg.R L) := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [ev_pot_le_pot (2 * (3 * k + 2)) hβj, ev_log_le_pot 4 h12, ev_const_le_pot 68 h12,
    ev_R1, eventually_ge_atTop (1 : ℝ)] with L h1 h2 h3 hR1 hL
  have hL0 : 0 < L := by linarith
  obtain ⟨t1, -, -, -, t5⟩ := fatos_T hβ hjj hL
  have hR := Rg.R_le hL0.le
  have hRg := Rg.R_ge hL0.le
  have hR1' : (1 : ℝ) ≤ Rg.R L := by exact_mod_cast hR1
  have ht := twoE_le (β := β) (jj := jj) (k := k) hL
  have hX1 : 1 ≤ (2 : ℝ) ^ Rg.E β jj k L * Real.exp (2 * L ^ β) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (Real.one_le_exp (by positivity))
  set X := 512 * (Rg.R L : ℝ) * (18 * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β)) with hXd
  have hX : 9216 ≤ X := by
    have : (1 : ℝ) * (18 * 1) ≤ (Rg.R L : ℝ) * (18 * (2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β))) :=
      mul_le_mul hR1' (by linarith) (by norm_num) (by positivity)
    rw [hXd]; nlinarith
  have hL12 : L ^ (1 / 2 : ℝ) = Real.exp (Real.log L / 2) := by
    rw [Real.rpow_def_of_pos hL0]; ring_nf
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hE2 : (2 : ℝ) ^ Rg.E β jj k L * Real.exp (2 * L ^ β) ≤ Real.exp ((3 * k + 2) * L ^ (β + jj) + 2) := by
    refine ht.trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  have hXb : X ≤ 9216 * Real.exp (Real.log L / 2 + ((3 * k + 2) * L ^ (β + jj) + 2)) := by
    rw [Real.exp_add, ← hL12, hXd]
    have : (Rg.R L : ℝ) * (2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β)) ≤
        L ^ (1 / 2 : ℝ) * Real.exp ((3 * k + 2) * L ^ (β + jj) + 2) :=
      mul_le_mul hR hE2 (by positivity) (Real.rpow_nonneg hL0.le _)
    nlinarith
  have he13 : (35 * 9216 : ℝ) ≤ Real.exp 13 := by
    have h3' := exp3_ge20
    have h13 : Real.exp 13 = Real.exp 12 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h12e : Real.exp 12 = Real.exp 3 ^ 4 := by rw [exp_pow']; norm_num
    have h4 := pow_le_pow_left₀ (by norm_num) h3' 4
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h12g : (160000 : ℝ) ≤ Real.exp 12 := by rw [h12e]; norm_num at h4 ⊢; linarith
    rw [h13]; nlinarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hfin : Real.exp 13 * Real.exp (Real.log L / 2 + ((3 * k + 2) * L ^ (β + jj) + 2)) ≤ Real.exp (2 * Rg.R L) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hLs : 2 ≤ L ^ (1 / 2 : ℝ) := by linarith
    linarith
  have hE0 : 0 ≤ Real.exp (Real.log L / 2 + ((3 * k + 2) * L ^ (β + jj) + 2)) := (Real.exp_pos _).le
  have h16 : Real.exp (2 * Rg.R L) ≤ 16 * Real.exp (2 * Rg.R L) := by
    have := Real.exp_pos (2 * (Rg.R L : ℝ)); linarith
  calc 17 * (2 * (X + 1) + 1) ≤ 35 * X := by linarith
    _ ≤ 35 * (9216 * Real.exp (Real.log L / 2 + ((3 * k + 2) * L ^ (β + jj) + 2))) := by linarith
    _ = (35 * 9216) * Real.exp (Real.log L / 2 + ((3 * k + 2) * L ^ (β + jj) + 2)) := by ring
    _ ≤ Real.exp 13 * Real.exp (Real.log L / 2 + ((3 * k + 2) * L ^ (β + jj) + 2)) :=
        mul_le_mul_of_nonneg_right he13 hE0
    _ ≤ 16 * Real.exp (2 * Rg.R L) := hfin.trans h16

theorem ev_tau {δ' γ₀ C₁ A₁ : ℝ} (hδ' : 0 < δ') (hδ1 : δ' ≤ 1) (hγ₀ : γ₀ < 1) (hγ0 : 0 ≤ γ₀)
    (hC₁ : 0 ≤ C₁) (hA₁ : 0 ≤ A₁) :
    ∀ᶠ L : ℝ in atTop, Rg.G γ₀ L * Rg.G γ₀ L * (24 * C₁ * Rg.G γ₀ L / Rg.κ δ' L +
      120 * (16384 * Rg.G γ₀ L / Rg.κ δ' L + 64 * (36864 * Rg.R L * Real.exp (-L))) +
      Rg.G γ₀ L * (30 / Rg.κ δ' L + 2 * C₁ * Rg.G γ₀ L / Rg.κ δ' L ^ 2)) ≤ L ^ (-(2 * Rg.R L * A₁)) / 3 := by
  set c₀ : ℝ := 26 * C₁ + 1966140 with hc₀
  set c₁ : ℝ := 283115520 with hc₁
  have hc : 0 < c₀ + c₁ := by rw [hc₀, hc₁]; positivity
  filter_upwards [ev_lin hγ₀ (show 0 < δ' / 200 by positivity) 4 (2 * A₁ + 1)
      (Real.log (c₀ + c₁) + Real.log 3), eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have h12 : 1 ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hR := Rg.R_le hL0.le
  have hRL : (Rg.R L : ℝ) ≤ L := hR.trans (by
    calc L ^ (1 / 2 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L := Real.rpow_one L)
  set G := Rg.G γ₀ L with hGd
  set κ := Rg.κ δ' L with hκd
  have hG1 : 1 ≤ G := by rw [hGd]; unfold Rg.G; exact Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hκ1 : 1 ≤ κ := by rw [hκd]; unfold Rg.κ; exact Real.one_le_exp (by positivity)
  have hκ0 : 0 < κ := by linarith
  have heL : Real.exp (-L) ≤ 1 / κ := by
    rw [hκd]; unfold Rg.κ
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have : δ' * L / 200 ≤ L := by nlinarith
    linarith
  have hκ2 : 1 / κ ^ 2 ≤ 1 / κ := by
    apply one_div_le_one_div_of_le hκ0; nlinarith
  -- cota de cada termo por G^4·(c₀ + c₁ L)/κ
  have hLHS : G * G * (24 * C₁ * G / κ + 120 * (16384 * G / κ + 64 * (36864 * Rg.R L * Real.exp (-L))) +
      G * (30 / κ + 2 * C₁ * G / κ ^ 2)) ≤ G ^ 4 * ((c₀ + c₁ * L) / κ) := by
    have hG0 : 0 ≤ G := by linarith
    have hGG : G ≤ G ^ 2 := by nlinarith
    have a1 : 24 * C₁ * G / κ ≤ 24 * C₁ * G ^ 2 / κ := by
      apply div_le_div_of_nonneg_right _ hκ0.le
      have := mul_le_mul_of_nonneg_left hGG (show 0 ≤ 24 * C₁ by positivity); linarith
    have a2 : 16384 * G / κ ≤ 16384 * G ^ 2 / κ := by
      apply div_le_div_of_nonneg_right _ hκ0.le; linarith
    have a3 : 36864 * (Rg.R L : ℝ) * Real.exp (-L) ≤ 36864 * L * G ^ 2 / κ := by
      have hR0 : (0 : ℝ) ≤ Rg.R L := Nat.cast_nonneg _
      have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG1
      calc 36864 * (Rg.R L : ℝ) * Real.exp (-L) ≤ 36864 * L * (1 / κ) :=
            mul_le_mul (by linarith) heL (Real.exp_pos _).le (by positivity)
        _ ≤ 36864 * L * (G ^ 2 / κ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div_of_nonneg_right hG2 hκ0.le
        _ = 36864 * L * G ^ 2 / κ := by ring
    have a4 : G * (30 / κ + 2 * C₁ * G / κ ^ 2) ≤ (30 + 2 * C₁) * G ^ 2 / κ := by
      have b1 : 2 * C₁ * G / κ ^ 2 ≤ 2 * C₁ * G / κ := by
        rw [div_eq_mul_one_div, div_eq_mul_one_div (2 * C₁ * G)]
        exact mul_le_mul_of_nonneg_left hκ2 (by positivity)
      have b2 : 30 / κ ≤ 30 * G / κ := by
        apply div_le_div_of_nonneg_right _ hκ0.le; linarith
      calc G * (30 / κ + 2 * C₁ * G / κ ^ 2) ≤ G * (30 * G / κ + 2 * C₁ * G / κ) := by gcongr
        _ = (30 + 2 * C₁) * G ^ 2 / κ := by ring
    have hsum : 24 * C₁ * G / κ + 120 * (16384 * G / κ + 64 * (36864 * Rg.R L * Real.exp (-L))) +
        G * (30 / κ + 2 * C₁ * G / κ ^ 2) ≤ G ^ 2 * ((c₀ + c₁ * L) / κ) := by
      have e : G ^ 2 * ((c₀ + c₁ * L) / κ) =
          24 * C₁ * G ^ 2 / κ + 120 * (16384 * G ^ 2 / κ + 64 * (36864 * L * G ^ 2 / κ)) +
          (30 + 2 * C₁) * G ^ 2 / κ + 30 * G ^ 2 / κ := by
        rw [hc₀, hc₁]; field_simp; ring
      rw [e]
      have : 0 ≤ 30 * G ^ 2 / κ := by positivity
      linarith
    have hGG : G * G = G ^ 2 := by ring
    rw [hGG]
    calc G ^ 2 * (24 * C₁ * G / κ + 120 * (16384 * G / κ + 64 * (36864 * Rg.R L * Real.exp (-L))) +
          G * (30 / κ + 2 * C₁ * G / κ ^ 2))
        ≤ G ^ 2 * (G ^ 2 * ((c₀ + c₁ * L) / κ)) := by gcongr
      _ = G ^ 4 * ((c₀ + c₁ * L) / κ) := by ring
  refine hLHS.trans ?_
  -- G^4·(c₀ + c₁L)/κ ≤ L^{−2RA₁}/3
  have hcL : c₀ + c₁ * L ≤ (c₀ + c₁) * L := by
    have : 0 ≤ c₀ := by rw [hc₀]; positivity
    nlinarith
  have hRHS : Real.exp (-(2 * A₁ * (L ^ (1 / 2 : ℝ) * Real.log L))) ≤ L ^ (-(2 * Rg.R L * A₁)) := by
    rw [Real.rpow_def_of_pos hL0 (-(2 * (Rg.R L : ℝ) * A₁))]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hR (show 0 ≤ 2 * A₁ * Real.log L by positivity)
    nlinarith
  have hG4 : G ^ 4 = Real.exp (4 * L ^ γ₀) := by rw [hGd]; unfold Rg.G; rw [exp_pow']; push_cast; ring_nf
  have hκe : κ = Real.exp (δ' / 200 * L) := by rw [hκd]; unfold Rg.κ; ring_nf
  have hlogL : Real.log L ≤ L ^ (1 / 2 : ℝ) * Real.log L := le_mul_of_one_le_left hlog h12
  have hkey : G ^ 4 * ((c₀ + c₁) * L / κ) ≤ Real.exp (-(2 * A₁ * (L ^ (1 / 2 : ℝ) * Real.log L))) / 3 := by
    rw [hG4, hκe, ← Real.exp_log (show 0 < (c₀ + c₁) * L by positivity)]
    rw [show (3 : ℝ) = Real.exp (Real.log 3) by rw [Real.exp_log (by norm_num)]]
    rw [mul_div_assoc', ← Real.exp_add, ← Real.exp_sub, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul hc.ne' hL0.ne']
    nlinarith
  have hpos : 0 ≤ G ^ 4 := by positivity
  calc G ^ 4 * ((c₀ + c₁ * L) / κ) ≤ G ^ 4 * ((c₀ + c₁) * L / κ) := by
        apply mul_le_mul_of_nonneg_left _ hpos
        exact div_le_div_of_nonneg_right hcL hκ0.le
    _ ≤ Real.exp (-(2 * A₁ * (L ^ (1 / 2 : ℝ) * Real.log L))) / 3 := hkey
    _ ≤ L ^ (-(2 * Rg.R L * A₁)) / 3 := by linarith

theorem ev_T2 {α β jj δ' γ₀ C A A₀ C₁ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hjj : 0 ≤ jj) (hjj1 : jj ≤ 1)
    (hβj : β + jj ≤ 1) (hδ' : 0 < δ') (hγ₀ : γ₀ < 1) (hA₀ : 0 ≤ A₀) (hC₁ : 0 ≤ C₁) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ L : ℝ in atTop, (Rg.E β jj k L : ℝ) * (2 * (L ^ C) ^ 2 * (337 * L ^ (3 * A₀)) *
      (495 * Rg.epsb α jj k L + C₁ * Rg.G γ₀ L ^ 7 / Rg.κ δ' L ^ 2)) ≤ L ^ (-A) / 3 := by
  set cA : ℝ := 6 * (5 * k * 2 * 337 * 495 * (8 + 400 * 2 ^ k) * 4 ^ k) with hcA
  set cB : ℝ := 6 * (5 * k * 2 * 337 * C₁) with hcB
  filter_upwards [ev_cpot_exp_neg cA (1 + 2 * C + 3 * A₀ + 2 * k) A (show (0 : ℝ) < 5 / 28 by norm_num) hα,
    ev_cpot_exp_neg cB (1 + 2 * C + 3 * A₀) A (show (0 : ℝ) < δ' / 200 by positivity) (show (0 : ℝ) < 1 by norm_num),
    ev_pot_le_pot (1400 / δ') hγ₀, eventually_ge_atTop (1 : ℝ)] with L h1 h2 h3 hL
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_one] at h3 h2
  have h2' : cB * L ^ (1 + 2 * C + 3 * A₀) * Real.exp (-(δ' / 200 * L)) ≤ L ^ (-A) := h2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- E ≤ 5kL
  have hE := Rg.E_le (β := β) (jj := jj) (k := k) hL
  have hLbj : L ^ (β + jj) ≤ L := by
    calc L ^ (β + jj) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hβj
      _ = L := Real.rpow_one L
  have hE5 : (Rg.E β jj k L : ℝ) ≤ 5 * k * L := by nlinarith
  have hE0 : (0 : ℝ) ≤ Rg.E β jj k L := Nat.cast_nonneg _
  -- εb ≤ (8 + 400·2^k)·4^k·L^{2k}·e^{−(5/28)L^α}
  have hn := Rg.nA_le (jj := jj) hL0.le
  have hnL : ((Rg.nA jj L + 1 : ℕ) : ℝ) ≤ 2 * L := by
    push_cast
    have : L ^ jj ≤ L := by
      calc L ^ jj ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hjj1
        _ = L := Real.rpow_one L
    linarith
  have hn1 : (1 : ℝ) ≤ ((Rg.nA jj L + 1 : ℕ) : ℝ) := by push_cast; have := Nat.cast_nonneg (α := ℝ) (Rg.nA jj L); linarith
  have hLa : 0 ≤ L ^ α := Real.rpow_nonneg hL0.le _
  have hex : Real.exp (-(L ^ α / 2)) ≤ Real.exp (-(5 / 28 * L ^ α)) := Real.exp_le_exp.mpr (by linarith)
  have hpk : ((Rg.nA jj L + 1 : ℕ) : ℝ) ^ k ≤ (2 * L) ^ (2 * k) := by
    calc ((Rg.nA jj L + 1 : ℕ) : ℝ) ^ k ≤ ((Rg.nA jj L + 1 : ℕ) : ℝ) ^ (2 * k) :=
          pow_le_pow_right₀ hn1 (by omega)
      _ ≤ (2 * L) ^ (2 * k) := pow_le_pow_left₀ (by positivity) hnL _
  have hp2k : ((Rg.nA jj L + 1 : ℕ) : ℝ) ^ (2 * k) ≤ (2 * L) ^ (2 * k) := pow_le_pow_left₀ (by positivity) hnL _
  have hεb : Rg.epsb α jj k L ≤ (8 + 400 * 2 ^ k) * (2 * L) ^ (2 * k) * Real.exp (-(5 / 28 * L ^ α)) := by
    unfold Rg.epsb
    have e5 : Real.exp (-(5 / 28) * L ^ α) = Real.exp (-(5 / 28 * L ^ α)) := by ring_nf
    rw [e5]
    have hE5' : 0 ≤ Real.exp (-(5 / 28 * L ^ α)) := (Real.exp_pos _).le
    have a : 4 * ((Rg.nA jj L + 1 : ℕ) : ℝ) ^ k * (2 * Real.exp (-(L ^ α / 2))) ≤
        8 * ((2 * L) ^ (2 * k) * Real.exp (-(5 / 28 * L ^ α))) := by
      have := mul_le_mul hpk hex (Real.exp_pos _).le (by positivity)
      nlinarith
    have b : 2 ^ k * (400 * ((Rg.nA jj L + 1 : ℕ) : ℝ) ^ (2 * k) * Real.exp (-(5 / 28 * L ^ α))) ≤
        400 * 2 ^ k * ((2 * L) ^ (2 * k) * Real.exp (-(5 / 28 * L ^ α))) := by
      have := mul_le_mul_of_nonneg_right hp2k hE5'
      have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
      nlinarith
    nlinarith
  have h4k : (2 * L) ^ (2 * k) = 4 ^ k * L ^ ((2 * k : ℕ) : ℝ) := by
    rw [mul_pow, Real.rpow_natCast, pow_mul]; norm_num
  -- parte A
  have hLC : (L ^ C) ^ 2 = L ^ (2 * C) := rpow_sq_L hL0.le
  have eA : L * (L ^ (2 * C) * (L ^ (3 * A₀) * L ^ ((2 * k : ℕ) : ℝ))) = L ^ (1 + 2 * C + 3 * A₀ + 2 * k) := by
    rw [show (1 + 2 * C + 3 * A₀ + 2 * (k : ℝ)) = 1 + (2 * C + (3 * A₀ + ((2 * k : ℕ) : ℝ))) by push_cast; ring]
    rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
  have hA : (Rg.E β jj k L : ℝ) * (2 * (L ^ C) ^ 2 * (337 * L ^ (3 * A₀)) * (495 * Rg.epsb α jj k L)) ≤
      L ^ (-A) / 6 := by
    rw [hLC]
    have hε0 : 0 ≤ Rg.epsb α jj k L := by unfold Rg.epsb; positivity
    have hX0 : 0 ≤ 2 * L ^ (2 * C) * (337 * L ^ (3 * A₀)) * 495 := by positivity
    calc (Rg.E β jj k L : ℝ) * (2 * L ^ (2 * C) * (337 * L ^ (3 * A₀)) * (495 * Rg.epsb α jj k L))
        ≤ (5 * k * L) * (2 * L ^ (2 * C) * (337 * L ^ (3 * A₀)) *
          (495 * ((8 + 400 * 2 ^ k) * (2 * L) ^ (2 * k) * Real.exp (-(5 / 28 * L ^ α))))) := by
          gcongr
      _ = cA * (L * (L ^ (2 * C) * (L ^ (3 * A₀) * L ^ ((2 * k : ℕ) : ℝ)))) *
          Real.exp (-(5 / 28 * L ^ α)) / 6 := by rw [h4k, hcA]; ring
      _ = cA * L ^ (1 + 2 * C + 3 * A₀ + 2 * k) * Real.exp (-(5 / 28 * L ^ α)) / 6 := by rw [eA]
      _ ≤ L ^ (-A) / 6 := by linarith
  -- parte B
  have hG7 : Rg.G γ₀ L ^ 7 / Rg.κ δ' L ^ 2 ≤ Real.exp (-(δ' / 200 * L)) := by
    have hG7e : Rg.G γ₀ L ^ 7 / Rg.κ δ' L ^ 2 = Real.exp (7 * L ^ γ₀ - δ' * L / 100) := by
      unfold Rg.G Rg.κ; rw [exp_pow', exp_pow', ← Real.exp_sub]; congr 1; push_cast; ring
    rw [hG7e]
    apply Real.exp_le_exp.mpr
    have h1400 : 1400 * L ^ γ₀ ≤ δ' * L := by
      have h := mul_le_mul_of_nonneg_left h3 hδ'.le
      have e : δ' * (1400 / δ' * L ^ γ₀) = 1400 * L ^ γ₀ := by field_simp
      rw [e] at h; exact h
    rw [show -(δ' / 200 * L) = -(δ' * L) / 200 by ring]
    linarith
  have eB : L * (L ^ (2 * C) * L ^ (3 * A₀)) = L ^ (1 + 2 * C + 3 * A₀) := by
    rw [show (1 + 2 * C + 3 * A₀ : ℝ) = 1 + (2 * C + 3 * A₀) by ring]
    rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
  have hB : (Rg.E β jj k L : ℝ) * (2 * (L ^ C) ^ 2 * (337 * L ^ (3 * A₀)) *
      (C₁ * Rg.G γ₀ L ^ 7 / Rg.κ δ' L ^ 2)) ≤ L ^ (-A) / 6 := by
    rw [hLC]
    have hG0 : 0 ≤ Rg.G γ₀ L ^ 7 / Rg.κ δ' L ^ 2 := by unfold Rg.G Rg.κ; positivity
    have e1 : C₁ * Rg.G γ₀ L ^ 7 / Rg.κ δ' L ^ 2 = C₁ * (Rg.G γ₀ L ^ 7 / Rg.κ δ' L ^ 2) := by ring
    rw [e1]
    calc (Rg.E β jj k L : ℝ) * (2 * L ^ (2 * C) * (337 * L ^ (3 * A₀)) * (C₁ * (Rg.G γ₀ L ^ 7 / Rg.κ δ' L ^ 2)))
        ≤ (5 * k * L) * (2 * L ^ (2 * C) * (337 * L ^ (3 * A₀)) * (C₁ * Real.exp (-(δ' / 200 * L)))) := by
          gcongr
      _ = cB * L ^ (1 + 2 * C + 3 * A₀) * Real.exp (-(δ' / 200 * L)) / 6 := by
          rw [← eB, hcB]; ring
      _ ≤ L ^ (-A) / 6 := div_le_div_of_nonneg_right h2' (by norm_num)
  rw [mul_add (2 * (L ^ C) ^ 2 * (337 * L ^ (3 * A₀))), mul_add]
  linarith

end H1Lichtman

#print axioms H1Lichtman.ev_ce
#print axioms H1Lichtman.ev_tau
#print axioms H1Lichtman.ev_T2
