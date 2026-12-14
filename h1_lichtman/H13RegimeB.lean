/-
# O regime para L grande, lote B   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Verificação, para L grande, dos campos
  Rc, RC, E1, B1, CB, M1, T3 e T1 de `Regime` (H13Regime).

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (para L grande, com as hipóteses de cada enunciado)
  * `ev_cpot_exp_neg` : c·L^a·e^{−bL^γ} ≤ L^{−A}.   * `B_le`, `pot_meio` : (1+3B) ≤ 7kL^{1/2} etc.
  * `ev_Rc` (3A₀ + k/2 < c₂), `ev_RC` (6A₀ + k < c₂): as constantes cruas ≤ L^{c₂}.
  * `E1_le`, `ev_B1`, `ev_E1` (G + 1 ≤ jj·k): 1536·64^k·E₁ ≤ L^{−G}/9 e E₁ ≤ 1.
  * `ev_CB_le`, `ev_CB` (2(β − A₀) < −G): 36^k·21·CB² ≤ L^{−G}/9.
  * `ev_M1` : a peça maior ≤ L^{−G}/9.
  * `ev_T3` (β + jj < 1/2, A + 2C + 1 ≤ A₁): E·96·L^{2C}·L^{−A₁} ≤ L^{−A}/3.
  * `ev_T1` (0 ≤ β < 1, 0 ≤ jj ≤ 1): a parcela do Lema 9.3 ≤ L^{−A}/3.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * as escolhas G = 4A₁ + 8, k ≥ (G+1)/jj, A₀ = G/2 + 2, c₂ = 6A₀ + k + 1, A₁ = A + 2C + 3.
-/
import H13RegimeA
import Mathlib.Tactic

open Filter Topology

namespace H1Lichtman

/-- `c·L^a·exp(−b·L^γ) ≤ L^{−A}` para L grande (b, γ > 0). -/
theorem ev_cpot_exp_neg (c a A : ℝ) {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, c * L ^ a * Real.exp (-(b * L ^ γ)) ≤ L ^ (-A) := by
  filter_upwards [ev_pot_exp_neg (a + 1) A hb hγ, eventually_ge_atTop (|c| + 1)] with L h1 hL
  have hL1 : 1 ≤ L := by have := abs_nonneg c; linarith
  have hL0 : 0 < L := by linarith
  have hLa : 0 < L ^ a := Real.rpow_pos_of_pos hL0 _
  have hE : 0 < Real.exp (-(b * L ^ γ)) := Real.exp_pos _
  have e : L ^ (a + 1) = L ^ a * L := by rw [Real.rpow_add hL0, Real.rpow_one]
  rw [e] at h1
  calc c * L ^ a * Real.exp (-(b * L ^ γ)) ≤ |c| * L ^ a * Real.exp (-(b * L ^ γ)) := by
        gcongr; exact le_abs_self c
    _ ≤ L * L ^ a * Real.exp (-(b * L ^ γ)) := by gcongr; linarith
    _ = L ^ a * L * Real.exp (-(b * L ^ γ)) := by ring
    _ ≤ L ^ (-A) := h1

/-- `(1 + 3B) ≤ 7k·L^{1/2}` e `(1 + B) ≤ 3k·L^{1/2}` para B = 2Rk (k ≥ 1, L ≥ 1). -/
theorem B_le {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : 1 ≤ L) :
    1 + 3 * ((2 * Rg.R L * k : ℕ) : ℝ) ≤ 7 * k * L ^ (1 / 2 : ℝ) ∧
      1 + ((2 * Rg.R L * k : ℕ) : ℝ) ≤ 3 * k * L ^ (1 / 2 : ℝ) := by
  have hR := Rg.R_le (show 0 ≤ L by linarith)
  have h12 : 1 ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkR : (k : ℝ) * Rg.R L ≤ k * L ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hR (by positivity)
  have hk12 : 1 ≤ (k : ℝ) * L ^ (1 / 2 : ℝ) := one_le_mul_of_one_le_of_one_le hk1 h12
  push_cast
  constructor <;> nlinarith

/-- `(c·L^{1/2})^m = c^m·L^{m/2}`. -/
theorem pot_meio {c L : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (m : ℕ) :
    (c * L ^ (1 / 2 : ℝ)) ^ m = c ^ m * L ^ ((m : ℝ) / 2) := by
  rw [mul_pow, ← Real.rpow_natCast (L ^ (1 / 2 : ℝ)), ← Real.rpow_mul hL]; ring_nf

theorem ev_Rc {A₀ c₂ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hA₀ : 0 ≤ A₀) (hc : 3 * A₀ + (k : ℝ) / 2 < c₂) :
    ∀ᶠ L : ℝ in atTop, 2 ^ k * (16 * (337 * L ^ (3 * A₀))) * (1 + 3 * ((2 * Rg.R L * k : ℕ) : ℝ)) ^ k
      ≤ L ^ c₂ := by
  filter_upwards [ev_pot_le_pot (2 ^ k * (16 * 337) * (7 * k) ^ k) hc, eventually_ge_atTop (1 : ℝ)]
    with L h1 hL
  have hL0 : 0 < L := by linarith
  obtain ⟨hb, -⟩ := B_le hk hL
  have h0 : 0 ≤ 1 + 3 * ((2 * Rg.R L * k : ℕ) : ℝ) := by positivity
  have hp := pow_le_pow_left₀ h0 hb k
  rw [pot_meio hL0.le (by positivity)] at hp
  have hLA : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hL0.le _
  calc 2 ^ k * (16 * (337 * L ^ (3 * A₀))) * (1 + 3 * ((2 * Rg.R L * k : ℕ) : ℝ)) ^ k
      ≤ 2 ^ k * (16 * (337 * L ^ (3 * A₀))) * ((7 * k) ^ k * L ^ ((k : ℝ) / 2)) := by gcongr
    _ = 2 ^ k * (16 * 337) * (7 * k) ^ k * (L ^ (3 * A₀) * L ^ ((k : ℝ) / 2)) := by ring
    _ = 2 ^ k * (16 * 337) * (7 * k) ^ k * L ^ (3 * A₀ + (k : ℝ) / 2) := by rw [Real.rpow_add hL0]
    _ ≤ L ^ c₂ := h1

theorem ev_RC {A₀ c₂ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hA₀ : 0 ≤ A₀) (hc : 6 * A₀ + k < c₂) :
    ∀ᶠ L : ℝ in atTop, 2 ^ k * (16 * (337 * L ^ (3 * A₀))) * (1 + 3 * ((2 * Rg.R L * k : ℕ) : ℝ)) ^ k *
      (2 ^ k * (16 * (337 * L ^ (3 * A₀))) * ((1 + ((2 * Rg.R L * k : ℕ) : ℝ)) ^ k * 4 ^ k)) ≤ L ^ c₂ := by
  filter_upwards [ev_pot_le_pot ((2 ^ k * (16 * 337)) ^ 2 * (7 * k) ^ k * (3 * k) ^ k * 4 ^ k) hc,
    eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hL0 : 0 < L := by linarith
  obtain ⟨hb, hb'⟩ := B_le hk hL
  have hp := pow_le_pow_left₀ (by positivity) hb k
  have hp' := pow_le_pow_left₀ (by positivity) hb' k
  rw [pot_meio hL0.le (by positivity)] at hp hp'
  have hLA : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hL0.le _
  have e : L ^ (3 * A₀) * L ^ (3 * A₀) * (L ^ ((k : ℝ) / 2) * L ^ ((k : ℝ) / 2)) = L ^ (6 * A₀ + k) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; ring_nf
  calc 2 ^ k * (16 * (337 * L ^ (3 * A₀))) * (1 + 3 * ((2 * Rg.R L * k : ℕ) : ℝ)) ^ k *
        (2 ^ k * (16 * (337 * L ^ (3 * A₀))) * ((1 + ((2 * Rg.R L * k : ℕ) : ℝ)) ^ k * 4 ^ k))
      ≤ 2 ^ k * (16 * (337 * L ^ (3 * A₀))) * ((7 * k) ^ k * L ^ ((k : ℝ) / 2)) *
        (2 ^ k * (16 * (337 * L ^ (3 * A₀))) * (((3 * k) ^ k * L ^ ((k : ℝ) / 2)) * 4 ^ k)) := by
        gcongr
    _ = (2 ^ k * (16 * 337)) ^ 2 * (7 * k) ^ k * (3 * k) ^ k * 4 ^ k *
        (L ^ (3 * A₀) * L ^ (3 * A₀) * (L ^ ((k : ℝ) / 2) * L ^ ((k : ℝ) / 2))) := by ring
    _ = (2 ^ k * (16 * 337)) ^ 2 * (7 * k) ^ k * (3 * k) ^ k * 4 ^ k * L ^ (6 * A₀ + k) := by rw [e]
    _ ≤ L ^ c₂ := h1

/-- `E₁ ≤ 4k·L^{1/2 − jj·k} + (3k)^k·L^{k/2}·e^{−L^α/4}`. -/
theorem E1_le {α jj : ℝ} (hjj : 0 ≤ jj) {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : 1 ≤ L) :
    Rg.E1 α jj k L ≤ 4 * k * L ^ (1 / 2 - jj * k) +
      (3 * k) ^ k * L ^ ((k : ℝ) / 2) * Real.exp (-(1 / 4 * L ^ α)) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨-, hb'⟩ := B_le hk hL
  unfold Rg.E1
  have hR := Rg.R_le hL0.le
  have hn := Rg.nA_ge (jj := jj) (L := L)
  have hLj : 0 < L ^ jj := Real.rpow_pos_of_pos hL0 _
  have hpow : (L ^ jj) ^ k ≤ ((Rg.nA jj L : ℝ) + 1) ^ k := pow_le_pow_left₀ hLj.le hn k
  have hLjk : (L ^ jj) ^ k = L ^ (jj * k) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
  have hden : 0 < ((Rg.nA jj L : ℝ) + 1) ^ k := by positivity
  have h1 : 2 * ((2 * Rg.R L * k : ℕ) : ℝ) / ((Rg.nA jj L : ℝ) + 1) ^ k ≤ 4 * k * L ^ (1 / 2 - jj * k) := by
    rw [div_le_iff₀ hden]
    have hB : 2 * ((2 * Rg.R L * k : ℕ) : ℝ) ≤ 4 * k * L ^ (1 / 2 : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hR (show (0 : ℝ) ≤ 4 * k by positivity)
      nlinarith
    have e : L ^ (1 / 2 - jj * k) * L ^ (jj * k) = L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hL0]; ring_nf
    have e' : 4 * (k : ℝ) * L ^ (1 / 2 : ℝ) = 4 * k * L ^ (1 / 2 - jj * k) * L ^ (jj * k) := by
      rw [← e]; ring
    have h0 : 0 ≤ 4 * (k : ℝ) * L ^ (1 / 2 - jj * k) := by positivity
    calc 2 * ((2 * Rg.R L * k : ℕ) : ℝ) ≤ 4 * k * L ^ (1 / 2 : ℝ) := hB
      _ = 4 * k * L ^ (1 / 2 - jj * k) * L ^ (jj * k) := e'
      _ = 4 * k * L ^ (1 / 2 - jj * k) * (L ^ jj) ^ k := by rw [hLjk]
      _ ≤ 4 * k * L ^ (1 / 2 - jj * k) * ((Rg.nA jj L : ℝ) + 1) ^ k := mul_le_mul_of_nonneg_left hpow h0
  have h2 : (1 + ((2 * Rg.R L * k : ℕ) : ℝ)) ^ k * Real.exp (-(L ^ α) / 4) ≤
      (3 * k) ^ k * L ^ ((k : ℝ) / 2) * Real.exp (-(1 / 4 * L ^ α)) := by
    have hp := pow_le_pow_left₀ (by positivity) hb' k
    rw [pot_meio hL0.le (by positivity)] at hp
    have e : -(L ^ α) / 4 = -(1 / 4 * L ^ α) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
  linarith

theorem ev_B1 {α jj G : ℝ} (hα : 0 < α) (hjj : 0 ≤ jj) {k : ℕ} (hk : 1 ≤ k) (hjk : G + 1 ≤ jj * k) :
    ∀ᶠ L : ℝ in atTop, 1536 * 64 ^ k * Rg.E1 α jj k L ≤ L ^ (-G) / 9 := by
  have hlt : 1 / 2 - jj * k < -G := by linarith
  filter_upwards [ev_pot_le_pot (18 * 1536 * 64 ^ k * (4 * k)) hlt,
    ev_cpot_exp_neg (18 * 1536 * 64 ^ k * (3 * k) ^ k) ((k : ℝ) / 2) G (show (0 : ℝ) < 1 / 4 by norm_num) hα,
    eventually_ge_atTop (1 : ℝ)] with L h1 h2 hL
  have hE := E1_le (α := α) hjj hk hL
  have h0 : (0 : ℝ) ≤ 1536 * 64 ^ k := by positivity
  have := mul_le_mul_of_nonneg_left hE h0
  have e1 : 1536 * 64 ^ k * (4 * k * L ^ (1 / 2 - jj * k) +
      (3 * k) ^ k * L ^ ((k : ℝ) / 2) * Real.exp (-(1 / 4 * L ^ α))) =
      (18 * 1536 * 64 ^ k * (4 * k) * L ^ (1 / 2 - jj * k)) / 18 +
      (18 * 1536 * 64 ^ k * (3 * k) ^ k * L ^ ((k : ℝ) / 2) * Real.exp (-(1 / 4 * L ^ α))) / 18 := by ring
  rw [e1] at this
  linarith

theorem ev_E1 {α jj G : ℝ} (hα : 0 < α) (hjj : 0 ≤ jj) {k : ℕ} (hk : 1 ≤ k) (hjk : G + 1 ≤ jj * k)
    (hG : 0 ≤ G) : ∀ᶠ L : ℝ in atTop, Rg.E1 α jj k L ≤ 1 := by
  filter_upwards [ev_B1 hα hjj hk hjk, eventually_ge_atTop (1 : ℝ)] with L h hL
  have h1 : L ^ (-G) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have hE0 : 0 ≤ Rg.E1 α jj k L := by unfold Rg.E1; positivity
  have h64 : (1 : ℝ) ≤ 1536 * 64 ^ k := by
    have : (1 : ℝ) ≤ 64 ^ k := one_le_pow₀ (by norm_num)
    linarith
  nlinarith

/-- `CB ≤ K₁·L^{β−A₀}` para L grande. -/
theorem ev_CB_le {α β A₀ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ∀ᶠ L : ℝ in atTop, 0 ≤ Rg.CB α β A₀ L ∧ Rg.CB α β A₀ L ≤
      (Chat * (2 * (7 * (6 * 2816 + 1) + 8 * 2816 * 4) + 2 * (72 * 2816 ^ 2 + 12 * 2816) + 40) +
        (48 * 2816 ^ 2 + 14 * 2816 + 1) * Cpsi * 2) * L ^ (β - A₀) := by
  filter_upwards [ev_pot_exp_neg 0 A₀ (show (0 : ℝ) < 1 / 5 by norm_num) hα,
    ev_pot_exp_neg 0 A₀ (show (0 : ℝ) < 1 by norm_num) hα, eventually_ge_atTop (1 : ℝ)] with L h1 h2 hL
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_zero, one_mul] at h1 h2
  have hLb : 1 ≤ L ^ β := Real.one_le_rpow hL hβ
  have hCh := Chat_nonneg
  have hCp := Cpsi_nonneg
  have hmA : 0 < L ^ (-A₀) := Real.rpow_pos_of_pos hL0 _
  have hA : L ^ A₀ = (L ^ (-A₀))⁻¹ := by rw [Real.rpow_neg hL0.le, inv_inv]
  have e5 : Real.exp (-(L ^ α / 5)) = Real.exp (-(1 / 5 * L ^ α)) := by ring_nf
  have e1 : Real.exp (-(L ^ α)) = Real.exp (-(1 * L ^ α)) := by ring_nf
  have hbA : L ^ (β - A₀) = L ^ β * L ^ (-A₀) := by rw [← Real.rpow_add hL0]; ring_nf
  have h2L : 2 / L ^ A₀ = 2 * L ^ (-A₀) := by rw [hA]; field_simp
  have hx1 : 2 + 2 * L ^ β ≤ 4 * L ^ β := by linarith
  unfold Rg.CB
  rw [h2L, e5, e1]
  have t1 : (7 * (6 * 2816 + 1) + 8 * 2816 * (2 + 2 * L ^ β)) * (2 * Real.exp (-(1 / 5 * L ^ α))) ≤
      2 * (7 * (6 * 2816 + 1) + 8 * 2816 * 4) * L ^ (β - A₀) := by
    rw [hbA]
    have a : 7 * (6 * 2816 + 1) + 8 * 2816 * (2 + 2 * L ^ β) ≤ (7 * (6 * 2816 + 1) + 8 * 2816 * 4) * L ^ β := by
      nlinarith
    have b : 2 * Real.exp (-(1 / 5 * L ^ α)) ≤ 2 * L ^ (-A₀) := by linarith
    have := mul_le_mul a b (by positivity) (by positivity)
    nlinarith
  have t2 : 2 * (72 * 2816 ^ 2 + 12 * 2816) * L ^ (-A₀) ≤ 2 * (72 * 2816 ^ 2 + 12 * 2816) * L ^ (β - A₀) := by
    rw [hbA]; nlinarith
  have t3 : 2 * (L ^ (-A₀) + 4 * Real.exp (-(1 * L ^ α))) * (2 + 2 * L ^ β) ≤ 40 * L ^ (β - A₀) := by
    rw [hbA]
    have a : L ^ (-A₀) + 4 * Real.exp (-(1 * L ^ α)) ≤ 5 * L ^ (-A₀) := by linarith
    have := mul_le_mul a hx1 (by positivity) (by positivity)
    nlinarith
  have t4 : (48 * 2816 ^ 2 + 14 * 2816 + 1) * Cpsi * (2 * L ^ (-A₀)) ≤
      (48 * 2816 ^ 2 + 14 * 2816 + 1) * Cpsi * 2 * L ^ (β - A₀) := by
    rw [hbA]
    have : 0 ≤ (48 * 2816 ^ 2 + 14 * 2816 + 1) * Cpsi := by positivity
    nlinarith
  have hE5 : 0 ≤ Real.exp (-(1 / 5 * L ^ α)) := (Real.exp_pos _).le
  have hE1 : 0 ≤ Real.exp (-(1 * L ^ α)) := (Real.exp_pos _).le
  constructor
  · positivity
  · have hsum : (7 * (6 * 2816 + 1) + 8 * 2816 * (2 + 2 * L ^ β)) * (2 * Real.exp (-(1 / 5 * L ^ α))) +
        2 * (72 * 2816 ^ 2 + 12 * 2816) * L ^ (-A₀) +
        2 * (L ^ (-A₀) + 4 * Real.exp (-(1 * L ^ α))) * (2 + 2 * L ^ β) ≤
        (2 * (7 * (6 * 2816 + 1) + 8 * 2816 * 4) + 2 * (72 * 2816 ^ 2 + 12 * 2816) + 40) * L ^ (β - A₀) := by
      linarith
    have := mul_le_mul_of_nonneg_left hsum hCh
    nlinarith

theorem ev_CB {α β A₀ G : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hA : 2 * (β - A₀) < -G) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, 36 ^ k * (21 * Rg.CB α β A₀ L ^ 2) ≤ L ^ (-G) / 9 := by
  set K₁ := (Chat * (2 * (7 * (6 * 2816 + 1) + 8 * 2816 * 4) + 2 * (72 * 2816 ^ 2 + 12 * 2816) + 40) +
        (48 * 2816 ^ 2 + 14 * 2816 + 1) * Cpsi * 2) with hK₁
  filter_upwards [ev_CB_le (A₀ := A₀) hα hβ, ev_pot_le_pot (9 * 36 ^ k * 21 * K₁ ^ 2) hA,
    eventually_ge_atTop (1 : ℝ)] with L h1 h2 hL
  obtain ⟨h0, hle⟩ := h1
  have hL0 : 0 < L := by linarith
  have hsq : Rg.CB α β A₀ L ^ 2 ≤ K₁ ^ 2 * L ^ (2 * (β - A₀)) := by
    have := pow_le_pow_left₀ h0 hle 2
    rw [mul_pow, ← Real.rpow_natCast (L ^ (β - A₀)), ← Real.rpow_mul hL0.le] at this
    convert this using 2; push_cast; ring
  have h36 : (0 : ℝ) ≤ 36 ^ k * 21 := by positivity
  have := mul_le_mul_of_nonneg_left hsq h36
  have e : 36 ^ k * 21 * (K₁ ^ 2 * L ^ (2 * (β - A₀))) = (9 * 36 ^ k * 21 * K₁ ^ 2 * L ^ (2 * (β - A₀))) / 9 := by
    ring
  rw [e] at this
  have e2 : (36 : ℝ) ^ k * (21 * Rg.CB α β A₀ L ^ 2) = 36 ^ k * 21 * Rg.CB α β A₀ L ^ 2 := by ring
  rw [e2]
  linarith

theorem ev_M1 {α A₀ G : ℝ} (hα : 0 < α) (hA₀ : 0 ≤ A₀) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ L : ℝ in atTop, 64 * 16 ^ k * (336 * L ^ (3 * A₀)) * (1 + 3 * ((2 * Rg.R L * k : ℕ) : ℝ)) ^ (2 * k) *
      (16 * L ^ (3 * A₀) * (k * (12577 * Real.exp (-(L ^ α)) + 162 * (2 * Real.exp (-(L ^ α / 5))))))
      ≤ L ^ (-G) / 9 := by
  filter_upwards [ev_cpot_exp_neg (9 * 64 * 16 ^ k * 336 * (7 * k) ^ (2 * k) * 16 * k * 12901)
    (6 * A₀ + k) G (show (0 : ℝ) < 1 / 5 by norm_num) hα, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hL0 : 0 < L := by linarith
  obtain ⟨hb, -⟩ := B_le hk hL
  have hp := pow_le_pow_left₀ (by positivity) hb (2 * k)
  rw [pot_meio hL0.le (by positivity)] at hp
  have hk2 : ((2 * k : ℕ) : ℝ) / 2 = k := by push_cast; ring
  rw [hk2] at hp
  have hLA : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hL0.le _
  have hex : Real.exp (-(L ^ α)) ≤ Real.exp (-(1 / 5 * L ^ α)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ L ^ α := Real.rpow_nonneg hL0.le _
    linarith
  have e5 : Real.exp (-(L ^ α / 5)) = Real.exp (-(1 / 5 * L ^ α)) := by ring_nf
  rw [e5]
  have hin : (k : ℝ) * (12577 * Real.exp (-(L ^ α)) + 162 * (2 * Real.exp (-(1 / 5 * L ^ α)))) ≤
      k * 12901 * Real.exp (-(1 / 5 * L ^ α)) := by
    have : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have e : L ^ (3 * A₀) * L ^ (3 * A₀) * L ^ (k : ℝ) = L ^ (6 * A₀ + k) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; ring_nf
  have hE0 : 0 ≤ Real.exp (-(1 / 5 * L ^ α)) := (Real.exp_pos _).le
  calc 64 * 16 ^ k * (336 * L ^ (3 * A₀)) * (1 + 3 * ((2 * Rg.R L * k : ℕ) : ℝ)) ^ (2 * k) *
        (16 * L ^ (3 * A₀) * (k * (12577 * Real.exp (-(L ^ α)) + 162 * (2 * Real.exp (-(1 / 5 * L ^ α))))))
      ≤ 64 * 16 ^ k * (336 * L ^ (3 * A₀)) * ((7 * k) ^ (2 * k) * L ^ (k : ℝ)) *
        (16 * L ^ (3 * A₀) * (k * 12901 * Real.exp (-(1 / 5 * L ^ α)))) := by gcongr
    _ = (9 * 64 * 16 ^ k * 336 * (7 * k) ^ (2 * k) * 16 * k * 12901) *
        (L ^ (3 * A₀) * L ^ (3 * A₀) * L ^ (k : ℝ)) * Real.exp (-(1 / 5 * L ^ α)) / 9 := by ring
    _ = (9 * 64 * 16 ^ k * 336 * (7 * k) ^ (2 * k) * 16 * k * 12901) * L ^ (6 * A₀ + k) *
        Real.exp (-(1 / 5 * L ^ α)) / 9 := by rw [e]
    _ ≤ L ^ (-G) / 9 := by linarith

theorem ev_T3 {β jj C A A₁ : ℝ} (hβj : β + jj < 1 / 2) (hβ : 0 ≤ β) (hjj : 0 ≤ jj)
    (hA₁ : A + 2 * C + 1 ≤ A₁) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ L : ℝ in atTop, (Rg.E β jj k L : ℝ) * (48 * (L ^ C) ^ 2 * 2 * L ^ (-A₁)) ≤ L ^ (-A) / 3 := by
  have hlt : β + jj + 2 * C - A₁ < -A := by linarith
  filter_upwards [ev_pot_le_pot (3 * 5 * k * 96) hlt, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hL0 : 0 < L := by linarith
  have hE := Rg.E_le (β := β) (jj := jj) (k := k) hL
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLbj : 1 ≤ L ^ (β + jj) := Real.one_le_rpow hL (by linarith)
  have hE5 : (Rg.E β jj k L : ℝ) ≤ 5 * k * L ^ (β + jj) := by nlinarith
  have hsq := rpow_sq_L (C := C) hL0.le
  rw [hsq]
  have e : L ^ (β + jj) * (L ^ (2 * C) * L ^ (-A₁)) = L ^ (β + jj + 2 * C - A₁) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; ring_nf
  have hpos : 0 ≤ 48 * L ^ (2 * C) * 2 * L ^ (-A₁) := by positivity
  calc (Rg.E β jj k L : ℝ) * (48 * L ^ (2 * C) * 2 * L ^ (-A₁))
      ≤ 5 * k * L ^ (β + jj) * (48 * L ^ (2 * C) * 2 * L ^ (-A₁)) := mul_le_mul_of_nonneg_right hE5 hpos
    _ = (3 * 5 * k * 96) * (L ^ (β + jj) * (L ^ (2 * C) * L ^ (-A₁))) / 3 := by ring
    _ = (3 * 5 * k * 96) * L ^ (β + jj + 2 * C - A₁) / 3 := by rw [e]
    _ ≤ L ^ (-A) / 3 := by linarith

theorem ev_T1 {α β jj C A A₀ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hβ1 : β < 1) (hjj : 0 ≤ jj) (hjj1 : jj ≤ 1)
    (hA₀ : 0 ≤ A₀) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, k * (Rg.nA jj L * Rg.Omb β L + (Rg.nA jj L : ℝ) ^ 2) * (3 * Real.exp (-(L ^ α))) *
      (L ^ C) ^ 2 * (3072 * L ^ 3 + 512 * (8 * Real.exp (2 * L ^ β - L / 4)) * L ^ 2 +
        155648 * (L ^ (3 * A₀) * L ^ 3)) ≤ L ^ (-A) / 3 := by
  filter_upwards [ev_cpot_exp_neg (3 * k * 16 * 3 * 164864) (2 * C + 3 * A₀ + 5) A
      (show (0 : ℝ) < 1 by norm_num) hα, ev_pot_le_pot 8 hβ1, eventually_ge_atTop (1 : ℝ)] with L h1 h2 hL
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_one] at h2
  have hn := Rg.nA_le (jj := jj) hL0.le
  have hnL : (Rg.nA jj L : ℝ) ≤ L := hn.trans (by
    calc L ^ jj ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hjj1
      _ = L := Real.rpow_one L)
  have hn0 : (0 : ℝ) ≤ Rg.nA jj L := Nat.cast_nonneg _
  have hLb : L ^ β ≤ L := by
    calc L ^ β ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hβ1.le
      _ = L := Real.rpow_one L
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hOm : Rg.Omb β L ≤ 15 * L := by
    unfold Rg.Omb
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ L ^ β := Real.rpow_nonneg hL0.le _
    nlinarith
  have hOm0 : 0 ≤ Rg.Omb β L := by unfold Rg.Omb; have := Real.rpow_nonneg hL0.le β; positivity
  have hX : (Rg.nA jj L : ℝ) * Rg.Omb β L + (Rg.nA jj L : ℝ) ^ 2 ≤ 16 * L ^ 2 := by
    have a := mul_le_mul hnL hOm hOm0 hL0.le
    have b := pow_le_pow_left₀ hn0 hnL 2
    nlinarith
  have hexp : Real.exp (2 * L ^ β - L / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hLA : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL (by linarith)
  have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL
  have hL2 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
  have hY : 3072 * L ^ 3 + 512 * (8 * Real.exp (2 * L ^ β - L / 4)) * L ^ 2 + 155648 * (L ^ (3 * A₀) * L ^ 3)
      ≤ 164864 * (L ^ (3 * A₀) * L ^ 3) := by
    have a : L ^ 3 ≤ L ^ (3 * A₀) * L ^ 3 := le_mul_of_one_le_left (by positivity) hLA
    have b : 512 * (8 * Real.exp (2 * L ^ β - L / 4)) * L ^ 2 ≤ 4096 * L ^ 3 := by
      have := mul_le_mul_of_nonneg_right hexp (show 0 ≤ 4096 * L ^ 2 by positivity)
      nlinarith
    nlinarith
  have hsq := rpow_sq_L (C := C) hL0.le
  rw [hsq]
  have e : L ^ 2 * (L ^ (2 * C) * (L ^ (3 * A₀) * L ^ 3)) = L ^ (2 * C + 3 * A₀ + 5) := by
    rw [show (L ^ 2 : ℝ) = L ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
      show (L ^ 3 : ℝ) = L ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; push_cast; ring_nf
  have hE0 : 0 ≤ Real.exp (-(L ^ α)) := (Real.exp_pos _).le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have e1 : Real.exp (-(L ^ α)) = Real.exp (-(1 * L ^ α)) := by ring_nf
  calc (k : ℝ) * ((Rg.nA jj L : ℝ) * Rg.Omb β L + (Rg.nA jj L : ℝ) ^ 2) * (3 * Real.exp (-(L ^ α))) *
        L ^ (2 * C) * (3072 * L ^ 3 + 512 * (8 * Real.exp (2 * L ^ β - L / 4)) * L ^ 2 +
          155648 * (L ^ (3 * A₀) * L ^ 3))
      ≤ k * (16 * L ^ 2) * (3 * Real.exp (-(L ^ α))) * L ^ (2 * C) * (164864 * (L ^ (3 * A₀) * L ^ 3)) := by
        gcongr
    _ = (3 * k * 16 * 3 * 164864) * (L ^ 2 * (L ^ (2 * C) * (L ^ (3 * A₀) * L ^ 3))) *
        Real.exp (-(L ^ α)) / 3 := by ring
    _ = (3 * k * 16 * 3 * 164864) * L ^ (2 * C + 3 * A₀ + 5) * Real.exp (-(1 * L ^ α)) / 3 := by
        rw [e, e1]
    _ ≤ L ^ (-A) / 3 := by linarith

end H1Lichtman

#print axioms H1Lichtman.ev_Rc
#print axioms H1Lichtman.ev_RC
#print axioms H1Lichtman.ev_B1
#print axioms H1Lichtman.ev_E1
#print axioms H1Lichtman.ev_CB
#print axioms H1Lichtman.ev_M1
#print axioms H1Lichtman.ev_T3
#print axioms H1Lichtman.ev_T1
