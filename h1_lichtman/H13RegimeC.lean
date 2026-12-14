/-
# O regime para L grande, lote C (cotas por G = e^{L^{γ₀}})   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Verificação, para L grande, dos campos
  gV, gAf, gTup, gκV, gSb, g18, gW0 e gKp de `Regime` (H13Regime).

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (para L grande, com as hipóteses de cada enunciado)
  * `le_exp_self'` : x ≤ e^x;  `exp2_ge7`;  `pots_le_meio` : L^{β+jj}, L^β ≤ L^{1/2}.
  * `ev_dom` (γ' < γ₀, 1/2 < γ₀): c₁L^{γ'} + c₂L^{1/2}ln L + c₃ ≤ L^{γ₀}.
  * `ev_lin` (γ < 1, e > 0): c₁L^{γ} + c₂L^{1/2}ln L + c₃ ≤ e·L.
  * `ev_gV`, `ev_gAf` (β < γ₀), `ev_gTup`, `ev_gκV`, `ev_gSb` (β + jj < γ₀), `knA_le`, `twoE_le`,
    `ev_g18`, `ev_gW0` (0 ≤ β, 0 ≤ jj, β + jj ≤ 1/2 < γ₀): cada quantidade ≤ G = e^{L^{γ₀}}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * γ₀ = β/2 + 3/4 ∈ (β + 1/2, 1) e jj = (1 − 2β)/4 (β < 1/2).
-/
import H13RegimeB
import Mathlib.Tactic

open Filter Topology

namespace H1Lichtman

theorem le_exp_self' (x : ℝ) : x ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith

/-- `c₁·L^{γ'} + c₂·L^{1/2}·ln L + c₃ ≤ L^{γ₀}` para L grande (γ' < γ₀, 1/2 < γ₀). -/
theorem ev_dom {γ₀ γ' : ℝ} (h12 : 1 / 2 < γ₀) (hγ' : γ' < γ₀) (c₁ c₂ c₃ : ℝ) :
    ∀ᶠ L : ℝ in atTop, c₁ * L ^ γ' + c₂ * (L ^ (1 / 2 : ℝ) * Real.log L) + c₃ ≤ L ^ γ₀ := by
  have hg : 0 < γ₀ - 1 / 2 := by linarith
  have hg0 : 0 < γ₀ := by linarith
  filter_upwards [ev_pot_le_pot (3 * c₁) hγ', ev_log_le_pot (3 * c₂) hg, ev_const_le_pot (3 * c₃) hg0,
    eventually_ge_atTop (1 : ℝ)] with L h1 h2 h3 hL
  have hL0 : 0 < L := by linarith
  have h12' : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL0.le _
  have e : L ^ (1 / 2 : ℝ) * L ^ (γ₀ - 1 / 2) = L ^ γ₀ := by rw [← Real.rpow_add hL0]; ring_nf
  have h2' := mul_le_mul_of_nonneg_left h2 h12'
  rw [e] at h2'
  have : c₂ * (L ^ (1 / 2 : ℝ) * Real.log L) = (L ^ (1 / 2 : ℝ) * (3 * c₂ * Real.log L)) / 3 := by ring
  rw [this]
  linarith

/-- `c₁·L^{γ} + c₂·L^{1/2}·ln L + c₃ ≤ e·L` para L grande (γ < 1, e > 0). -/
theorem ev_lin {γ e : ℝ} (hγ : γ < 1) (he : 0 < e) (c₁ c₂ c₃ : ℝ) :
    ∀ᶠ L : ℝ in atTop, c₁ * L ^ γ + c₂ * (L ^ (1 / 2 : ℝ) * Real.log L) + c₃ ≤ e * L := by
  filter_upwards [ev_dom (γ₀ := 1) (by norm_num) hγ (c₁ / e) (c₂ / e) (c₃ / e),
    eventually_ge_atTop (1 : ℝ)] with L h hL
  rw [Real.rpow_one] at h
  have := mul_le_mul_of_nonneg_left h he.le
  have e1 : e * (c₁ / e * L ^ γ + c₂ / e * (L ^ (1 / 2 : ℝ) * Real.log L) + c₃ / e) =
      c₁ * L ^ γ + c₂ * (L ^ (1 / 2 : ℝ) * Real.log L) + c₃ := by field_simp
  linarith

theorem ev_gV {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (k : ℕ) : ∀ᶠ L : ℝ in atTop, (3 : ℝ) ^ k ≤ Rg.G γ₀ L := by
  filter_upwards [ev_const_le_pot ((3 : ℝ) ^ k) hγ₀] with L h
  unfold Rg.G
  exact (le_exp_self' _).trans (Real.exp_le_exp.mpr h)

theorem ev_gAf {β γ₀ : ℝ} (hβ : β < γ₀) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, Real.exp (2 * L ^ β) ^ k ≤ Rg.G γ₀ L := by
  filter_upwards [ev_pot_le_pot (2 * k) hβ] with L h
  unfold Rg.G; rw [exp_pow']
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- `k(nA+1) ≤ 2k·L^{jj}` (L ≥ 1, jj ≥ 0). -/
theorem knA_le {jj : ℝ} (hjj : 0 ≤ jj) (k : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ((k * (Rg.nA jj L + 1) : ℕ) : ℝ) ≤ 2 * k * L ^ jj := by
  have hn := Rg.nA_le (jj := jj) (show 0 ≤ L by linarith)
  have hj : 1 ≤ L ^ jj := Real.one_le_rpow hL hjj
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  push_cast; nlinarith

theorem ev_gTup {β jj γ₀ : ℝ} (hβ : 0 ≤ β) (hjj : 0 ≤ jj) (h : β + jj < γ₀) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, Real.exp (2 * L ^ β) ^ (k * (Rg.nA jj L + 1)) ≤ Rg.G γ₀ L := by
  filter_upwards [ev_pot_le_pot (4 * k) h, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hL0 : 0 < L := by linarith
  unfold Rg.G; rw [exp_pow']
  apply Real.exp_le_exp.mpr
  have hkn := knA_le hjj k hL
  have hLb : 0 ≤ L ^ β := Real.rpow_nonneg hL0.le _
  have e : L ^ jj * L ^ β = L ^ (β + jj) := by rw [← Real.rpow_add hL0]; ring_nf
  have := mul_le_mul_of_nonneg_right hkn (show 0 ≤ 2 * L ^ β by positivity)
  nlinarith

theorem ev_gκV {jj γ₀ : ℝ} (hjj : 0 ≤ jj) (h : jj < γ₀) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, (3 : ℝ) ^ (k * (Rg.nA jj L + 1)) ≤ Rg.G γ₀ L := by
  filter_upwards [ev_pot_le_pot (4 * k) h, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have hkn := knA_le hjj k hL
  unfold Rg.G
  calc (3 : ℝ) ^ (k * (Rg.nA jj L + 1)) ≤ Real.exp 2 ^ (k * (Rg.nA jj L + 1)) :=
        pow_le_pow_left₀ (by norm_num) h3 _
    _ = Real.exp (((k * (Rg.nA jj L + 1) : ℕ) : ℝ) * 2) := exp_pow' _ _
    _ ≤ Real.exp (L ^ γ₀) := Real.exp_le_exp.mpr (by nlinarith)

theorem ev_gSb {β jj γ₀ : ℝ} (hβ : 0 ≤ β) (hjj : 0 ≤ jj) (h : β + jj < γ₀) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ L : ℝ in atTop, (Real.exp (2 * L ^ β) ^ (k * (Rg.nA jj L + 1)) * Real.exp (2 * L ^ β)) ^ 5
      ≤ Rg.G γ₀ L := by
  filter_upwards [ev_pot_le_pot (30 * k) h, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hL0 : 0 < L := by linarith
  unfold Rg.G
  rw [exp_pow', ← Real.exp_add, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hkn := knA_le hjj k hL
  have hLb : 1 ≤ L ^ β := Real.one_le_rpow hL hβ
  have hj : 1 ≤ L ^ jj := Real.one_le_rpow hL hjj
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : L ^ jj * L ^ β = L ^ (β + jj) := by rw [← Real.rpow_add hL0]; ring_nf
  have a : ((k * (Rg.nA jj L + 1) : ℕ) : ℝ) + 1 ≤ 3 * k * L ^ jj := by nlinarith
  have := mul_le_mul_of_nonneg_right a (show 0 ≤ 10 * L ^ β by positivity)
  push_cast at this ⊢
  nlinarith

/-- `2^E·e^{2L^β} ≤ e^{3kL^{β+jj} + 2 + 2L^β}`. -/
theorem twoE_le {β jj : ℝ} {k : ℕ} {L : ℝ} (hL : 1 ≤ L) :
    (2 : ℝ) ^ Rg.E β jj k L * Real.exp (2 * L ^ β) ≤ Real.exp (3 * k * L ^ (β + jj) + 2 + 2 * L ^ β) := by
  have hE := Rg.E_le (β := β) (jj := jj) (k := k) hL
  calc (2 : ℝ) ^ Rg.E β jj k L * Real.exp (2 * L ^ β) ≤ Real.exp (Rg.E β jj k L) * Real.exp (2 * L ^ β) :=
        mul_le_mul_of_nonneg_right (two_pow_le_exp _) (Real.exp_pos _).le
    _ = Real.exp ((Rg.E β jj k L : ℝ) + 2 * L ^ β) := by rw [Real.exp_add]
    _ ≤ Real.exp (3 * k * L ^ (β + jj) + 2 + 2 * L ^ β) := Real.exp_le_exp.mpr (by linarith)

theorem exp2_ge7 : (7 : ℝ) ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [exp_pow']; norm_num
  rw [this]; nlinarith

/-- Potências pequenas de L: `L^{β+jj} ≤ L^{1/2}`, `L^β ≤ L^{1/2}` (L ≥ 1). -/
theorem pots_le_meio {β jj : ℝ} (hβ : 0 ≤ β) (hjj : 0 ≤ jj) (hβj : β + jj ≤ 1 / 2) {L : ℝ} (hL : 1 ≤ L) :
    L ^ (β + jj) ≤ L ^ (1 / 2 : ℝ) ∧ L ^ β ≤ L ^ (1 / 2 : ℝ) :=
  ⟨Real.rpow_le_rpow_of_exponent_le hL hβj, Real.rpow_le_rpow_of_exponent_le hL (by linarith)⟩

theorem ev_g18 {β jj γ₀ : ℝ} (hβ : 0 ≤ β) (hjj : 0 ≤ jj) (hβj : β + jj ≤ 1 / 2) (h12 : 1 / 2 < γ₀) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, 36 * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β) + 19 ≤ Rg.G γ₀ L := by
  filter_upwards [ev_dom h12 h12 (3 * k + 2) 0 7, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hL0 : 0 < L := by linarith
  rw [zero_mul, add_zero] at h1
  obtain ⟨p1, p2⟩ := pots_le_meio hβ hjj hβj hL
  have ht := twoE_le (β := β) (jj := jj) (k := k) hL
  have he5 : (55 : ℝ) ≤ Real.exp 5 := by
    have h3 := exp3_ge20
    have h2 := exp2_ge7
    have : Real.exp 5 = Real.exp 3 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hX1 : 1 ≤ (2 : ℝ) ^ Rg.E β jj k L * Real.exp (2 * L ^ β) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (Real.one_le_exp (by positivity))
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  unfold Rg.G
  calc 36 * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β) + 19 ≤ 55 * (2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β)) := by
        nlinarith
    _ ≤ Real.exp 5 * Real.exp (3 * k * L ^ (β + jj) + 2 + 2 * L ^ β) := by gcongr
    _ = Real.exp (5 + (3 * k * L ^ (β + jj) + 2 + 2 * L ^ β)) := by rw [← Real.exp_add]
    _ ≤ Real.exp (L ^ γ₀) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left p1 (show (0 : ℝ) ≤ 3 * k by positivity)
        nlinarith

theorem ev_gW0 {β jj γ₀ : ℝ} (hβ : 0 ≤ β) (hjj : 0 ≤ jj) (hβj : β + jj ≤ 1 / 2) (h12 : 1 / 2 < γ₀) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, 32 * (4608 * ((2 * Rg.R L : ℕ) : ℝ) * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β)) + 3
      ≤ Rg.G γ₀ L ∧ 4608 * ((2 * Rg.R L : ℕ) : ℝ) * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β) ≤ Rg.G γ₀ L := by
  filter_upwards [ev_dom h12 h12 (3 * k + 3) 0 15, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hL0 : 0 < L := by linarith
  rw [zero_mul, add_zero] at h1
  obtain ⟨p1, p2⟩ := pots_le_meio hβ hjj hβj hL
  have ht := twoE_le (β := β) (jj := jj) (k := k) hL
  have hR := Rg.R_le hL0.le
  have h12L : L ^ (1 / 2 : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ)) := le_exp_self' _
  have hR2 : ((2 * Rg.R L : ℕ) : ℝ) ≤ 2 * Real.exp (L ^ (1 / 2 : ℝ)) := by push_cast; linarith
  have he : (32 * 4608 * 2 + 3 : ℝ) ≤ Real.exp 13 := by
    have h3' := exp3_ge20
    have h13 : Real.exp 13 = Real.exp 12 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h12e : Real.exp 12 = Real.exp 3 ^ 4 := by rw [exp_pow']; norm_num
    have h4 := pow_le_pow_left₀ (by norm_num) h3' 4
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h12g : (160000 : ℝ) ≤ Real.exp 12 := by rw [h12e]; norm_num at h4 ⊢; linarith
    rw [h13]; nlinarith
  set Φ := L ^ (1 / 2 : ℝ) + (3 * k * L ^ (β + jj) + 2 + 2 * L ^ β) with hΦ
  have hΦ0 : 0 ≤ Φ := by
    have a := Real.rpow_nonneg hL0.le (1 / 2 : ℝ)
    have b := Real.rpow_nonneg hL0.le (β + jj)
    have c := Real.rpow_nonneg hL0.le β
    rw [hΦ]; positivity
  have hX : 4608 * ((2 * Rg.R L : ℕ) : ℝ) * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β) ≤
      4608 * 2 * Real.exp Φ := by
    rw [hΦ, Real.exp_add]
    calc 4608 * ((2 * Rg.R L : ℕ) : ℝ) * 2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β)
        = 4608 * ((2 * Rg.R L : ℕ) : ℝ) * (2 ^ Rg.E β jj k L * Real.exp (2 * L ^ β)) := by ring
      _ ≤ 4608 * (2 * Real.exp (L ^ (1 / 2 : ℝ))) * Real.exp (3 * k * L ^ (β + jj) + 2 + 2 * L ^ β) := by
          gcongr
      _ = _ := by ring
  have hpos : 1 ≤ Real.exp Φ := Real.one_le_exp hΦ0
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hfin : Real.exp 13 * Real.exp Φ ≤ Real.exp (L ^ γ₀) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left p1 (show (0 : ℝ) ≤ 3 * k by positivity)
    rw [hΦ]; nlinarith
  unfold Rg.G
  constructor
  · nlinarith
  · nlinarith

end H1Lichtman

#print axioms H1Lichtman.ev_dom
#print axioms H1Lichtman.ev_lin
#print axioms H1Lichtman.ev_gV
#print axioms H1Lichtman.ev_gAf
#print axioms H1Lichtman.ev_gTup
#print axioms H1Lichtman.ev_gκV
#print axioms H1Lichtman.ev_gSb
#print axioms H1Lichtman.ev_g18
#print axioms H1Lichtman.ev_gW0
