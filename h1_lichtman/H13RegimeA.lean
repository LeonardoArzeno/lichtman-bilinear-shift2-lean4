/-
# O regime para L grande, lote A (desigualdades polinomiais)   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Verificação, para L grande, dos campos de
  `Regime` (H13Regime) que só envolvem potências de L, ln L e e^{−L^α}.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO
  * cotas dos pisos: `Rg.R_le`, `Rg.R_ge`, `Rg.nA_le`, `Rg.nA_ge`, `Rg.r0_le`, `Rg.r0_ge`;
    `Rg.E_le` : E ≤ 3k·L^{β+jj} + 2 (L ≥ 1).
  * `exp_pow'`, `two_pow_le_exp`, `rpow_mono_L`, `rpow_sq_L`, `exp3_ge9`, `exp3_ge20`, `log4608_lt`.
  * para L grande (∀ᶠ L em atTop), com as hipóteses de cada enunciado:
      `ev_z` (0 ≤ β < ζ): 9e^{2L^β} ≤ e^{L^ζ};   `ev_N2` (δ' > 0): ln 2 ≤ δ'L;   `ev_R1`: 1 ≤ R;
      `ev_r0_R`, `ev_r2`, `ev_cr` (α > 0): c·r₀ ≤ R;   `ev_r0L` (0 < α < 1): 2304·r₀ ≤ L²;
      `Z_le_pot`, `ev_Z` (0 ≤ jj < 1/2): (2R+1)·k(nA+1) ≤ L;
      `ev_ZΔ`: Z²·3k·e^{−L^α} ≤ e^{−L^α/2};
      `ev_big` (0 < α < 1, c₂ + A₁ ≥ 0): (2R(c₂+A₁)+2)·ln L + ln 4608 ≤ r₀·L^α/2.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * as restrições de expoentes do regime (3.1) de Lichtman: 0 < α < β < 1/2 < ζ, 0 < jj < 1/2 − β.
-/
import H13Escala
import Mathlib.Tactic

open Filter Topology

namespace H1Lichtman

namespace Rg

theorem R_le {L : ℝ} (hL : 0 ≤ L) : (R L : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg hL _)

theorem R_ge {L : ℝ} (hL : 0 ≤ L) : L ^ (1 / 2 : ℝ) - 1 ≤ (R L : ℝ) := by
  have := Nat.lt_floor_add_one (L ^ (1 / 2 : ℝ)); unfold R; linarith

theorem nA_le {jj L : ℝ} (hL : 0 ≤ L) : (nA jj L : ℝ) ≤ L ^ jj :=
  Nat.floor_le (Real.rpow_nonneg hL _)

theorem nA_ge {jj L : ℝ} : L ^ jj ≤ (nA jj L : ℝ) + 1 := by
  have := Nat.lt_floor_add_one (L ^ jj); unfold nA; linarith

theorem r0_le {α L : ℝ} (hL : 0 ≤ L) : (r0 α L : ℝ) ≤ L ^ ((1 - α) / 2) :=
  Nat.floor_le (Real.rpow_nonneg hL _)

theorem r0_ge {α L : ℝ} : L ^ ((1 - α) / 2) - 1 ≤ (r0 α L : ℝ) := by
  have := Nat.lt_floor_add_one (L ^ ((1 - α) / 2)); unfold r0; linarith

/-- `E ≤ 3·k·L^{β+jj} + 2` (L ≥ 1). -/
theorem E_le {β jj : ℝ} {k : ℕ} {L : ℝ} (hL : 1 ≤ L) :
    (E β jj k L : ℝ) ≤ 3 * k * L ^ (β + jj) + 2 := by
  have hL0 : 0 < L := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hnA := nA_le (jj := jj) hL0.le
  have hLb : 0 ≤ L ^ β := Real.rpow_nonneg hL0.le _
  have h1 : 2 * L ^ β * ((k : ℝ) * (nA jj L : ℝ)) ≤ 2 * k * L ^ (β + jj) := by
    rw [Real.rpow_add hL0]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hnA (show 0 ≤ 2 * L ^ β * k by positivity)
    nlinarith
  have hpos : 0 ≤ 2 * L ^ β * ((k : ℝ) * (nA jj L : ℝ)) / Real.log 2 := by positivity
  have h2 : 2 * L ^ β * ((k : ℝ) * (nA jj L : ℝ)) / Real.log 2 ≤ 3 * k * L ^ (β + jj) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ (k : ℝ) * L ^ (β + jj) := by positivity
    nlinarith
  unfold E
  push_cast
  have := (Nat.ceil_lt_add_one hpos).le
  linarith

end Rg

/-- `exp(a)^n = exp(n·a)`. -/
theorem exp_pow' (a : ℝ) (n : ℕ) : Real.exp a ^ n = Real.exp (n * a) := by
  rw [← Real.exp_nat_mul]

/-- `2^n ≤ e^n`. -/
theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) this n
    _ = Real.exp n := by rw [exp_pow', mul_one]

/-- `L^a ≤ L^b` para `L ≥ 1`, `a ≤ b`. -/
theorem rpow_mono_L {L a b : ℝ} (hL : 1 ≤ L) (h : a ≤ b) : L ^ a ≤ L ^ b :=
  Real.rpow_le_rpow_of_exponent_le hL h

/-- `(L^C)^2 = L^{2C}`. -/
theorem rpow_sq_L {L C : ℝ} (hL : 0 ≤ L) : (L ^ C) ^ 2 = L ^ (2 * C) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]; ring_nf

/-! ## Lote A: as desigualdades polinomiais do regime para L grande -/

theorem exp3_ge9 : (9 : ℝ) ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [exp_pow']; norm_num
  rw [this]
  have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
  have := pow_le_pow_left₀ (by norm_num) h27 3
  norm_num at this ⊢; linarith

theorem exp3_ge20 : (20 : ℝ) ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [exp_pow']; norm_num
  rw [this]
  have h27 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith
  have := pow_le_pow_left₀ (by norm_num) h27 3
  norm_num at this ⊢; linarith

theorem log4608_lt : Real.log 4608 < 9 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h9 : Real.exp 9 = Real.exp 3 ^ 3 := by rw [exp_pow']; norm_num
  have := pow_le_pow_left₀ (by norm_num) exp3_ge20 3
  rw [h9]; norm_num at this ⊢; linarith

theorem ev_z {β ζ : ℝ} (hβ : 0 ≤ β) (hζ : β < ζ) :
    ∀ᶠ L : ℝ in atTop, 9 * Real.exp (2 * L ^ β) ≤ Real.exp (L ^ ζ) := by
  filter_upwards [ev_pot_le_pot 5 hζ, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hLb : 1 ≤ L ^ β := Real.one_le_rpow hL hβ
  calc 9 * Real.exp (2 * L ^ β) ≤ Real.exp 3 * Real.exp (2 * L ^ β) :=
        mul_le_mul_of_nonneg_right exp3_ge9 (Real.exp_pos _).le
    _ = Real.exp (3 + 2 * L ^ β) := by rw [Real.exp_add]
    _ ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith)

theorem ev_N2 {δ' : ℝ} (hδ' : 0 < δ') : ∀ᶠ L : ℝ in atTop, Real.log 2 ≤ δ' * L := by
  filter_upwards [eventually_ge_atTop (Real.log 2 / δ')] with L hL
  rw [div_le_iff₀ hδ'] at hL; linarith

theorem ev_R1 : ∀ᶠ L : ℝ in atTop, 1 ≤ Rg.R L := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  exact Nat.le_floor (by push_cast; exact Real.one_le_rpow hL (by norm_num))

/-- `c·r₀ ≤ R` para L grande (c ≥ 0, α > 0). -/
theorem ev_r0_R {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, c * (Rg.r0 α L : ℝ) ≤ Rg.R L := by
  have hlt : (1 - α) / 2 < 1 / 2 := by linarith
  filter_upwards [ev_pot_le_pot (c + 1) hlt, eventually_ge_atTop (1 : ℝ),
    ev_const_le_pot 1 (show (0 : ℝ) < 1 / 2 by norm_num)] with L h1 hL h2
  have hL0 : 0 ≤ L := by linarith
  have hr := Rg.r0_le (α := α) hL0
  have hR := Rg.R_ge hL0
  have ha : 0 ≤ L ^ ((1 - α) / 2) := Real.rpow_nonneg hL0 _
  by_cases hα1 : α ≤ 1
  · have h3 : 1 ≤ L ^ ((1 - α) / 2) := Real.one_le_rpow hL (by linarith)
    nlinarith
  · -- r₀ = 0 neste caso não acontece em geral; usamos r₀ ≤ L^{(1−α)/2} ≤ 1
    have h3 : L ^ ((1 - α) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
    have hr1 : (Rg.r0 α L : ℝ) ≤ 1 := hr.trans h3
    have : (Rg.r0 α L : ℝ) < 1 ∨ (Rg.r0 α L : ℝ) = 1 := lt_or_eq_of_le hr1
    rcases this with h | h
    · have : Rg.r0 α L = 0 := by
        have : Rg.r0 α L < 1 := by exact_mod_cast h
        omega
      rw [this]; simp
    · nlinarith

theorem ev_r2 {α : ℝ} (hα : 0 < α) : ∀ᶠ L : ℝ in atTop, 2 * Rg.r0 α L ≤ Rg.R L := by
  filter_upwards [ev_r0_R hα (show (0 : ℝ) ≤ 2 by norm_num)] with L h
  exact_mod_cast h

theorem ev_cr {α c₂ : ℝ} (hα : 0 < α) (hc₂ : 0 ≤ c₂) :
    ∀ᶠ L : ℝ in atTop, (c₂ + 2) * (Rg.r0 α L : ℝ) ≤ Rg.R L :=
  ev_r0_R hα (by linarith)

theorem ev_r0L {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∀ᶠ L : ℝ in atTop, 2304 * (Rg.r0 α L : ℝ) ≤ L ^ (2 : ℝ) := by
  have hlt : (1 - α) / 2 < 2 := by linarith
  filter_upwards [ev_pot_le_pot 2304 hlt, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hr := Rg.r0_le (α := α) (show 0 ≤ L by linarith)
  linarith

/-- `(2R+1)·k·(nA+1) ≤ 6k·L^{1/2+jj}` (L ≥ 1, jj ≥ 0). -/
theorem Z_le_pot {jj : ℝ} (hjj : 0 ≤ jj) {k : ℕ} {L : ℝ} (hL : 1 ≤ L) :
    (((2 * Rg.R L + 1) * (k * (Rg.nA jj L + 1)) : ℕ) : ℝ) ≤ 6 * k * L ^ (1 / 2 + jj) := by
  have hL0 : 0 ≤ L := by linarith
  have hR := Rg.R_le hL0
  have hn := Rg.nA_le (jj := jj) hL0
  have h12 : 1 ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hj : 1 ≤ L ^ jj := Real.one_le_rpow hL hjj
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  push_cast
  have a : 2 * (Rg.R L : ℝ) + 1 ≤ 3 * L ^ (1 / 2 : ℝ) := by linarith
  have b : (Rg.nA jj L : ℝ) + 1 ≤ 2 * L ^ jj := by linarith
  have hR0 : (0 : ℝ) ≤ Rg.R L := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ Rg.nA jj L := Nat.cast_nonneg _
  calc (2 * (Rg.R L : ℝ) + 1) * (k * ((Rg.nA jj L : ℝ) + 1))
      ≤ (3 * L ^ (1 / 2 : ℝ)) * (k * (2 * L ^ jj)) := by gcongr
    _ = 6 * k * (L ^ (1 / 2 : ℝ) * L ^ jj) := by ring
    _ = 6 * k * L ^ (1 / 2 + jj) := by rw [Real.rpow_add (by linarith)]

theorem ev_Z {jj : ℝ} (hjj : 0 ≤ jj) (hjj1 : jj < 1 / 2) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, (((2 * Rg.R L + 1) * (k * (Rg.nA jj L + 1)) : ℕ) : ℝ) ≤ L := by
  have hlt : 1 / 2 + jj < 1 := by linarith
  filter_upwards [ev_pot_le_pot (6 * k) hlt, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have := Z_le_pot hjj (k := k) hL
  rw [Real.rpow_one] at h1
  linarith

theorem ev_ZΔ {α jj : ℝ} (hα : 0 < α) (hjj : 0 ≤ jj) (hjj1 : jj < 1 / 2) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, (((2 * Rg.R L + 1) * (k * (Rg.nA jj L + 1)) : ℕ) : ℝ) ^ 2 *
      (3 * k * Real.exp (-(L ^ α))) ≤ Real.exp (-(L ^ α / 2)) := by
  filter_upwards [ev_Z hjj hjj1 k, ev_pot_exp_neg 3 0 (show (0 : ℝ) < 1 / 2 by norm_num) hα,
    eventually_ge_atTop (3 * (k : ℝ) + 1)] with L hZ h2 hL
  have hL1 : 1 ≤ L := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  have hL0 : 0 < L := by linarith
  set Z := (((2 * Rg.R L + 1) * (k * (Rg.nA jj L + 1)) : ℕ) : ℝ)
  have hZ0 : 0 ≤ Z := Nat.cast_nonneg _
  have hZ2 : Z ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hZ0 hZ 2
  rw [neg_zero, Real.rpow_zero] at h2
  have e1 : Real.exp (-(L ^ α)) = Real.exp (-(L ^ α / 2)) * Real.exp (-(1 / 2 * L ^ α)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : L ^ (3 : ℝ) = L ^ 2 * L := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [h3] at h2
  have hE : 0 < Real.exp (-(L ^ α / 2)) := Real.exp_pos _
  have hE2 : 0 ≤ Real.exp (-(1 / 2 * L ^ α)) := (Real.exp_pos _).le
  have hk3 : 3 * (k : ℝ) ≤ L := by linarith
  calc Z ^ 2 * (3 * k * Real.exp (-(L ^ α)))
      ≤ L ^ 2 * (L * Real.exp (-(L ^ α))) := by
        gcongr
    _ = Real.exp (-(L ^ α / 2)) * (L ^ 2 * L * Real.exp (-(1 / 2 * L ^ α))) := by rw [e1]; ring
    _ ≤ Real.exp (-(L ^ α / 2)) * 1 := mul_le_mul_of_nonneg_left h2 hE.le
    _ = Real.exp (-(L ^ α / 2)) := mul_one _

theorem ev_big {α c₂ A₁ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc : 0 ≤ c₂ + A₁) :
    ∀ᶠ L : ℝ in atTop, (2 * Rg.R L * (c₂ + A₁) + 2) * Real.log L + Real.log 4608 ≤
      Rg.r0 α L * (L ^ α / 2) := by
  have hα2 : 0 < α / 2 := by linarith
  have hlt : (1 - α) / 2 > 0 := by linarith
  filter_upwards [ev_log_le_pot (16 * (2 * (c₂ + A₁) + 2 + 9)) hα2, eventually_ge_atTop (1 : ℝ),
    ev_const_le_pot 2 hlt, ev_const_le_pot (16 * (2 * (c₂ + A₁) + 2 + 9)) hα2] with L h1 hL h2 h3
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hR := Rg.R_le hL0.le
  have hr := Rg.r0_ge (α := α) (L := L)
  have hr' : L ^ ((1 - α) / 2) / 2 ≤ (Rg.r0 α L : ℝ) := by linarith
  have hLa : 0 ≤ L ^ α := Real.rpow_nonneg hL0.le _
  have h12 : 1 ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hl4608 : Real.log 4608 ≤ 9 * L ^ (1 / 2 : ℝ) * (Real.log L + 1) := by
    have h1' : 1 ≤ L ^ (1 / 2 : ℝ) * (Real.log L + 1) := one_le_mul_of_one_le_of_one_le h12 (by linarith)
    have := log4608_lt
    nlinarith
  -- RHS ≥ L^{(1−α)/2}·L^α/4 = L^{1/2}·L^{α/2}/4
  have hpow : L ^ ((1 - α) / 2) * L ^ α = L ^ (1 / 2 : ℝ) * L ^ (α / 2) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; ring_nf
  have hRHS : L ^ (1 / 2 : ℝ) * L ^ (α / 2) / 4 ≤ Rg.r0 α L * (L ^ α / 2) := by
    rw [← hpow]
    have := mul_le_mul_of_nonneg_right hr' (show 0 ≤ L ^ α / 2 by positivity)
    nlinarith
  have hLHS : (2 * Rg.R L * (c₂ + A₁) + 2) * Real.log L + Real.log 4608 ≤
      L ^ (1 / 2 : ℝ) * ((2 * (c₂ + A₁) + 2 + 9) * (Real.log L + 1)) := by
    have hR0 : (0 : ℝ) ≤ Rg.R L := Nat.cast_nonneg _
    have a : (2 * Rg.R L * (c₂ + A₁) + 2) ≤ L ^ (1 / 2 : ℝ) * (2 * (c₂ + A₁) + 2) := by
      have := mul_le_mul_of_nonneg_right hR (show 0 ≤ 2 * (c₂ + A₁) by linarith)
      nlinarith
    have b := mul_le_mul_of_nonneg_right a hlog
    nlinarith
  -- (Log L + 1)·c ≤ L^{α/2}/4 para L grande
  have hlog1 : (2 * (c₂ + A₁) + 2 + 9) * (Real.log L + 1) ≤ L ^ (α / 2) / 4 := by
    have hLa2 : 1 ≤ L ^ (α / 2) := Real.one_le_rpow hL hα2.le
    set c := 2 * (c₂ + A₁) + 2 + 9 with hcd
    have e : c * (Real.log L + 1) = (16 * c * Real.log L) / 16 + (16 * c) / 16 := by ring
    rw [e]; linarith
  have := mul_le_mul_of_nonneg_left hlog1 (show 0 ≤ L ^ (1 / 2 : ℝ) by positivity)
  have e2 : L ^ (1 / 2 : ℝ) * (L ^ (α / 2) / 4) = L ^ (1 / 2 : ℝ) * L ^ (α / 2) / 4 := by ring
  linarith

end H1Lichtman

#print axioms H1Lichtman.ev_z
#print axioms H1Lichtman.ev_r0_R
#print axioms H1Lichtman.ev_Z
#print axioms H1Lichtman.ev_ZΔ
#print axioms H1Lichtman.ev_big
