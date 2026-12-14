/-
# O regime para L grande, lote D (gPP, gW, gNb, gFQ)   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Verificação, para L grande, dos campos
  gPP, gW, gNb e gFQ de `Regime` (H13Regime).

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (para L grande, com as hipóteses de cada enunciado)
  * `e0_le` : e₀ = k(nA+1) + 2Rk ≤ 4k·L^{1/2}.
  * `fatos_T` : com T = L^{β+jj}: L^β, L^{jj} ≤ T, nA·L^β ≤ T, nA + 1 ≤ 2T, 1 ≤ T.
  * `ev_gPP` (β + 1/2 < γ₀): Pr⁵·Pr₁ ≤ G.
  * `ev_gW` (1/2 < γ₀): W^{2R} ≤ G.
  * `ev_gNb` (β + jj < γ₀): Nb ≤ G.
  * `ev_gFQ` (β + jj ≤ 1/2 < γ₀): (2R+1)(2 + 2Fc(2(2Q·1024 + 201))) ≤ G.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * γ₀ = β/2 + 3/4, jj = (1 − 2β)/4, β < 1/2.
-/
import H13RegimeC
import Mathlib.Tactic

open Filter Topology

namespace H1Lichtman

/-- `e₀ = k(nA+1) + 2Rk ≤ 4k·L^{1/2}` (L ≥ 1, 0 ≤ jj ≤ 1/2). -/
theorem e0_le {jj : ℝ} (hjj : 0 ≤ jj) (hjj2 : jj ≤ 1 / 2) (k : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ((k * (Rg.nA jj L + 1) + 2 * Rg.R L * k : ℕ) : ℝ) ≤ 4 * k * L ^ (1 / 2 : ℝ) := by
  have hkn := knA_le hjj k hL
  have hR := Rg.R_le (show 0 ≤ L by linarith)
  have hj : L ^ jj ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hjj2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : ((k * (Rg.nA jj L + 1) : ℕ) : ℝ) ≤ 2 * k * L ^ (1 / 2 : ℝ) := by nlinarith
  push_cast at h1 ⊢
  nlinarith

theorem ev_gPP {β jj γ₀ : ℝ} (hβ : 0 ≤ β) (hjj : 0 ≤ jj) (hjj2 : jj ≤ 1 / 2) (h : β + 1 / 2 < γ₀) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, (Real.exp (2 * L ^ β) ^ (k * (Rg.nA jj L + 1) + 2 * Rg.R L * k)) ^ 5 *
      (Real.exp (2 * L ^ β) + 1) ^ (k * (Rg.nA jj L + 1) + 2 * Rg.R L * k) ≤ Rg.G γ₀ L := by
  filter_upwards [ev_pot_le_pot (52 * k) h, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hL0 : 0 < L := by linarith
  set e₀ := k * (Rg.nA jj L + 1) + 2 * Rg.R L * k with he₀
  have he := e0_le hjj hjj2 k hL
  rw [← he₀] at he
  have hLb : 1 ≤ L ^ β := Real.one_le_rpow hL hβ
  have h1e : Real.exp (2 * L ^ β) + 1 ≤ Real.exp (2 * L ^ β + 1) := by
    rw [Real.exp_add]
    have : 1 ≤ Real.exp (2 * L ^ β) := Real.one_le_exp (by positivity)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    nlinarith
  have hP : (Real.exp (2 * L ^ β) + 1) ^ e₀ ≤ Real.exp (2 * L ^ β + 1) ^ e₀ :=
    pow_le_pow_left₀ (by positivity) h1e _
  unfold Rg.G
  have hb : (e₀ : ℝ) * (12 * L ^ β + 1) ≤ 52 * k * L ^ (β + 1 / 2) := by
    have e : L ^ (1 / 2 : ℝ) * L ^ β = L ^ (β + 1 / 2) := by rw [← Real.rpow_add hL0]; ring_nf
    have := mul_le_mul he (show 12 * L ^ β + 1 ≤ 13 * L ^ β by linarith) (by positivity) (by positivity)
    nlinarith
  calc (Real.exp (2 * L ^ β) ^ e₀) ^ 5 * (Real.exp (2 * L ^ β) + 1) ^ e₀
      ≤ (Real.exp (2 * L ^ β) ^ e₀) ^ 5 * Real.exp (2 * L ^ β + 1) ^ e₀ := by gcongr
    _ = Real.exp ((e₀ : ℝ) * (12 * L ^ β + 1)) := by
        rw [← pow_mul, exp_pow', exp_pow', ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ Real.exp (L ^ γ₀) := Real.exp_le_exp.mpr (by linarith)

theorem ev_gW {A₀ γ₀ : ℝ} (hA₀ : 0 ≤ A₀) (h12 : 1 / 2 < γ₀) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ L : ℝ in atTop, (513 * (337 * L ^ (3 * A₀)) * (1 + 3 * (((2 * Rg.R L) * k : ℕ) : ℝ)) ^ k) ^ (2 * Rg.R L)
      ≤ Rg.G γ₀ L := by
  set c := 513 * 337 * (7 * (k : ℝ)) ^ k with hc
  have hc1 : 1 ≤ c := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (1 : ℝ) ≤ (7 * (k : ℝ)) ^ k := one_le_pow₀ (by linarith)
    rw [hc]; nlinarith
  set a := 3 * A₀ + (k : ℝ) / 2 with ha
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  filter_upwards [ev_dom h12 h12 (2 * Real.log c) (2 * a) 0, eventually_ge_atTop (1 : ℝ)] with L h1 hL
  have hL0 : 0 < L := by linarith
  rw [add_zero] at h1
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
  obtain ⟨hb, -⟩ := B_le hk hL
  have hp := pow_le_pow_left₀ (by positivity) hb k
  rw [pot_meio hL0.le (by positivity)] at hp
  have hLA : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hL0.le _
  have hbase : 513 * (337 * L ^ (3 * A₀)) * (1 + 3 * (((2 * Rg.R L) * k : ℕ) : ℝ)) ^ k ≤
      Real.exp (Real.log c + a * Real.log L) := by
    have hRHS : Real.exp (Real.log c + a * Real.log L) = c * L ^ a := by
      rw [Real.exp_add, Real.exp_log (by linarith), Real.rpow_def_of_pos hL0, mul_comm a]
    rw [hRHS]
    have e : L ^ (3 * A₀) * L ^ ((k : ℝ) / 2) = L ^ a := by
      rw [← Real.rpow_add hL0, ha]
    calc 513 * (337 * L ^ (3 * A₀)) * (1 + 3 * (((2 * Rg.R L) * k : ℕ) : ℝ)) ^ k
        ≤ 513 * (337 * L ^ (3 * A₀)) * ((7 * k) ^ k * L ^ ((k : ℝ) / 2)) := by gcongr
      _ = c * (L ^ (3 * A₀) * L ^ ((k : ℝ) / 2)) := by rw [hc]; ring
      _ = c * L ^ a := by rw [e]
  have hR := Rg.R_le hL0.le
  have hΨ : 0 ≤ Real.log c + a * Real.log L := by positivity
  have hbase0 : 0 ≤ 513 * (337 * L ^ (3 * A₀)) * (1 + 3 * (((2 * Rg.R L) * k : ℕ) : ℝ)) ^ k := by positivity
  unfold Rg.G
  calc (513 * (337 * L ^ (3 * A₀)) * (1 + 3 * (((2 * Rg.R L) * k : ℕ) : ℝ)) ^ k) ^ (2 * Rg.R L)
      ≤ Real.exp (Real.log c + a * Real.log L) ^ (2 * Rg.R L) := pow_le_pow_left₀ hbase0 hbase _
    _ = Real.exp (((2 * Rg.R L : ℕ) : ℝ) * (Real.log c + a * Real.log L)) := exp_pow' _ _
    _ ≤ Real.exp (L ^ γ₀) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have := mul_le_mul_of_nonneg_right hR hΨ
        nlinarith

/-- Fatos básicos com `T = L^{β+jj}` (L ≥ 1, β, jj ≥ 0). -/
theorem fatos_T {β jj : ℝ} (hβ : 0 ≤ β) (hjj : 0 ≤ jj) {L : ℝ} (hL : 1 ≤ L) :
    L ^ β ≤ L ^ (β + jj) ∧ L ^ jj ≤ L ^ (β + jj) ∧ (Rg.nA jj L : ℝ) * L ^ β ≤ L ^ (β + jj) ∧
      (Rg.nA jj L : ℝ) + 1 ≤ 2 * L ^ (β + jj) ∧ 1 ≤ L ^ (β + jj) := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ β ≤ L ^ (β + jj) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h2 : L ^ jj ≤ L ^ (β + jj) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hn := Rg.nA_le (jj := jj) hL0.le
  have hLb : 0 ≤ L ^ β := Real.rpow_nonneg hL0.le _
  have e : L ^ jj * L ^ β = L ^ (β + jj) := by rw [← Real.rpow_add hL0]; ring_nf
  have h3 : (Rg.nA jj L : ℝ) * L ^ β ≤ L ^ (β + jj) := by
    rw [← e]; exact mul_le_mul_of_nonneg_right hn hLb
  have h5 : 1 ≤ L ^ (β + jj) := Real.one_le_rpow hL (by linarith)
  exact ⟨h1, h2, h3, by linarith, h5⟩

theorem ev_gNb {β jj γ₀ : ℝ} (hβ : 0 ≤ β) (hjj : 0 ≤ jj) (h : β + jj < γ₀) (h12 : 1 / 2 < γ₀) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, Rg.Nbb β jj k L ≤ Rg.G γ₀ L := by
  filter_upwards [ev_dom h12 h (6 * k + 9) 0 (Real.log (2 + 3 * 2 ^ k)), eventually_ge_atTop (1 : ℝ)]
    with L h1 hL
  rw [zero_mul, add_zero] at h1
  obtain ⟨t1, t2, t3, t4, t5⟩ := fatos_T hβ hjj hL
  set T := L ^ (β + jj) with hT
  have hT0 : 0 ≤ T := by linarith
  have hLb0 : 0 ≤ L ^ β := Real.rpow_nonneg (by linarith) _
  set U := Real.exp T with hU
  have hU1 : 1 ≤ U := Real.one_le_exp hT0
  have hn : (((Rg.nA jj L + 1 : ℕ) : ℝ)) ≤ U ^ 2 := by
    push_cast
    rw [hU, exp_pow']
    exact t4.trans (by have := le_exp_self' (2 * T); push_cast at this ⊢; linarith)
  have hnk : (((Rg.nA jj L + 1 : ℕ) : ℝ)) ^ k ≤ U ^ (2 * k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn k
  have hn2k : (((Rg.nA jj L + 1 : ℕ) : ℝ)) ^ (2 * k) ≤ U ^ (4 * k) := by
    calc (((Rg.nA jj L + 1 : ℕ) : ℝ)) ^ (2 * k) = ((((Rg.nA jj L + 1 : ℕ) : ℝ)) ^ k) ^ 2 := by ring
      _ ≤ (U ^ (2 * k)) ^ 2 := pow_le_pow_left₀ (by positivity) hnk 2
      _ = U ^ (4 * k) := by ring
  have he5 : Real.exp (2 * L ^ β / 5) ≤ U := Real.exp_le_exp.mpr (by linarith)
  have he4 : Real.exp (L ^ β / 4) ≤ U := Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (2 * L ^ β) ≤ U ^ 2 := by rw [hU, exp_pow']; exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hekn : Real.exp (2 * L ^ β) ^ (k * Rg.nA jj L) ≤ U ^ (2 * k) := by
    rw [exp_pow', hU, exp_pow']
    apply Real.exp_le_exp.mpr
    push_cast
    have : (k : ℝ) * (Rg.nA jj L) * (2 * L ^ β) = 2 * k * ((Rg.nA jj L : ℝ) * L ^ β) := by ring
    rw [this]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have hU0 : 0 ≤ U := by linarith
  have hN1 : ((Rg.nA jj L + 1 : ℕ) : ℝ) ^ k * (Real.exp (2 * L ^ β / 5) *
      (Real.exp (2 * L ^ β / 5) * Real.exp (2 * L ^ β) ^ (k * Rg.nA jj L) + 1)) ≤ 2 * U ^ (4 * k + 2) := by
    have a : Real.exp (2 * L ^ β / 5) * Real.exp (2 * L ^ β) ^ (k * Rg.nA jj L) + 1 ≤ 2 * (U * U ^ (2 * k)) := by
      have := mul_le_mul he5 hekn (by positivity) hU0
      have h1' : 1 ≤ U * U ^ (2 * k) := one_le_mul_of_one_le_of_one_le hU1 (one_le_pow₀ hU1)
      linarith
    calc ((Rg.nA jj L + 1 : ℕ) : ℝ) ^ k * (Real.exp (2 * L ^ β / 5) *
          (Real.exp (2 * L ^ β / 5) * Real.exp (2 * L ^ β) ^ (k * Rg.nA jj L) + 1))
        ≤ U ^ (2 * k) * (U * (2 * (U * U ^ (2 * k)))) := by gcongr
      _ = 2 * U ^ (4 * k + 2) := by ring
  have hN2 : 2 ^ k * (Real.exp (L ^ β / 4) * (((Rg.nA jj L + 1 : ℕ) : ℝ) ^ (2 * k) * Real.exp (2 * L ^ β) ^ 2 *
      (2 * (Real.exp (2 * L ^ β) ^ (k * Rg.nA jj L) * Real.exp (2 * L ^ β)) * Real.exp (2 * L ^ β) + 1)))
      ≤ 3 * 2 ^ k * U ^ (6 * k + 9) := by
    have a : 2 * (Real.exp (2 * L ^ β) ^ (k * Rg.nA jj L) * Real.exp (2 * L ^ β)) * Real.exp (2 * L ^ β) + 1 ≤
        3 * (U ^ (2 * k) * U ^ 2 * U ^ 2) := by
      have h1' : 1 ≤ U ^ (2 * k) * U ^ 2 * U ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU1) (one_le_pow₀ hU1))
          (one_le_pow₀ hU1)
      have := mul_le_mul (mul_le_mul hekn he2 (by positivity) (by positivity)) he2 (by positivity) (by positivity)
      linarith
    have b : Real.exp (2 * L ^ β) ^ 2 ≤ (U ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) he2 2
    calc 2 ^ k * (Real.exp (L ^ β / 4) * (((Rg.nA jj L + 1 : ℕ) : ℝ) ^ (2 * k) * Real.exp (2 * L ^ β) ^ 2 *
          (2 * (Real.exp (2 * L ^ β) ^ (k * Rg.nA jj L) * Real.exp (2 * L ^ β)) * Real.exp (2 * L ^ β) + 1)))
        ≤ 2 ^ k * (U * (U ^ (4 * k) * (U ^ 2) ^ 2 * (3 * (U ^ (2 * k) * U ^ 2 * U ^ 2)))) := by gcongr
      _ = 3 * 2 ^ k * U ^ (6 * k + 9) := by ring
  have hU4 : U ^ (4 * k + 2) ≤ U ^ (6 * k + 9) := pow_le_pow_right₀ hU1 (by omega)
  unfold Rg.Nbb Rg.G
  have hfin : (2 + 3 * 2 ^ k) * U ^ (6 * k + 9) ≤ Real.exp (L ^ γ₀) := by
    rw [hU, exp_pow', ← Real.exp_log (show (0 : ℝ) < 2 + 3 * 2 ^ k by positivity), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast; push_cast at h1
    linarith
  nlinarith

theorem ev_gFQ {β jj γ₀ : ℝ} (hβ : 0 ≤ β) (hjj : 0 ≤ jj) (hβj : β + jj ≤ 1 / 2) (h12 : 1 / 2 < γ₀) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, (((2 * Rg.R L : ℕ) : ℝ) + 1) * (2 + 2 * (Rg.Fcb β jj k L *
      (2 * (2 * Rg.Qb β jj k L * 1024 + 2 * 100 + 1)))) ≤ Rg.G γ₀ L := by
  set c : ℝ := 3 * (2 + 4 * 6747 * (1 + 2 ^ k)) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  filter_upwards [ev_dom h12 h12 (16 * k + 3) 0 (Real.log c), eventually_ge_atTop (1 : ℝ)] with L h1 hL
  rw [zero_mul, add_zero] at h1
  have hL0 : 0 < L := by linarith
  obtain ⟨t1, t2, t3, t4, t5⟩ := fatos_T hβ hjj hL
  obtain ⟨p1, -⟩ := pots_le_meio hβ hjj hβj hL
  set T := L ^ (β + jj) with hT
  have hT0 : 0 ≤ T := by linarith
  set U := Real.exp T with hU
  have hU1 : 1 ≤ U := Real.one_le_exp hT0
  have hU0 : 0 ≤ U := by linarith
  have hn : (Rg.nA jj L : ℝ) + 1 ≤ U ^ 2 := by
    rw [hU, exp_pow']; push_cast
    exact t4.trans (by have := le_exp_self' (2 * T); linarith)
  have he5 : Real.exp (2 * L ^ β / 5) ≤ U := Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (2 * L ^ β) ≤ U ^ 2 := by rw [hU, exp_pow']; exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hekn : Real.exp (2 * L ^ β) ^ (k * Rg.nA jj L) ≤ U ^ (2 * k) := by
    rw [exp_pow', hU, exp_pow']
    apply Real.exp_le_exp.mpr
    push_cast
    have : (k : ℝ) * (Rg.nA jj L) * (2 * L ^ β) = 2 * k * ((Rg.nA jj L : ℝ) * L ^ β) := by ring
    rw [this]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have hek : Real.exp (2 * L ^ β) ^ k ≤ U ^ (2 * k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) he2 k
  have hFc : Rg.Fcb β jj k L ≤ (1 + 2 ^ k) * U ^ (10 * k + 1) := by
    unfold Rg.Fcb
    have a : ((Rg.nA jj L : ℝ) + 1) ^ k ≤ U ^ (2 * k) := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hn k
    have b : ((Rg.nA jj L : ℝ) + 1) ^ (2 * k) ≤ U ^ (4 * k) := by
      calc ((Rg.nA jj L : ℝ) + 1) ^ (2 * k) = (((Rg.nA jj L : ℝ) + 1) ^ k) ^ 2 := by ring
        _ ≤ (U ^ (2 * k)) ^ 2 := pow_le_pow_left₀ (by positivity) a 2
        _ = U ^ (4 * k) := by ring
    have hle1 : U ^ (2 * k) * U ≤ U ^ (10 * k + 1) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hU1 (by omega)
    calc ((Rg.nA jj L : ℝ) + 1) ^ k * Real.exp (2 * L ^ β / 5) + 2 ^ k * (Real.exp (2 * L ^ β) ^ k *
          (((Rg.nA jj L : ℝ) + 1) ^ (2 * k) * (Real.exp (2 * L ^ β) ^ k) ^ 2))
        ≤ U ^ (2 * k) * U + 2 ^ k * (U ^ (2 * k) * (U ^ (4 * k) * (U ^ (2 * k)) ^ 2)) := by gcongr
      _ = U ^ (2 * k) * U + 2 ^ k * U ^ (10 * k) := by ring
      _ ≤ U ^ (10 * k + 1) + 2 ^ k * U ^ (10 * k + 1) :=
          add_le_add hle1 (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (by omega)) (by positivity))
      _ = (1 + 2 ^ k) * U ^ (10 * k + 1) := by ring
  have hQ : Rg.Qb β jj k L ≤ 3 * U ^ (6 * k + 1) := by
    unfold Rg.Qb
    have hle : U * U ^ (2 * k) ≤ U ^ (6 * k + 1) := by
      rw [mul_comm, ← pow_succ]; exact pow_le_pow_right₀ hU1 (by omega)
    calc Real.exp (2 * L ^ β / 5) * Real.exp (2 * L ^ β) ^ (k * Rg.nA jj L) +
          2 * (Real.exp (2 * L ^ β) ^ (k * Rg.nA jj L) * Real.exp (2 * L ^ β) ^ k * Real.exp (2 * L ^ β) ^ k)
        ≤ U * U ^ (2 * k) + 2 * (U ^ (2 * k) * U ^ (2 * k) * U ^ (2 * k)) := by gcongr
      _ ≤ U ^ (6 * k + 1) + 2 * U ^ (6 * k + 1) := by
          have hh : U ^ (2 * k) * U ^ (2 * k) * U ^ (2 * k) ≤ U ^ (6 * k + 1) := by
            rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hU1 (by omega)
          linarith
      _ = 3 * U ^ (6 * k + 1) := by ring
  have hFc0 : 0 ≤ Rg.Fcb β jj k L := by unfold Rg.Fcb; positivity
  have hQ0 : 0 ≤ Rg.Qb β jj k L := by unfold Rg.Qb; positivity
  have hR := Rg.R_le hL0.le
  have hR1 : (((2 * Rg.R L : ℕ) : ℝ) + 1) ≤ 3 * Real.exp (L ^ (1 / 2 : ℝ)) := by
    have h12' : 1 ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have := le_exp_self' (L ^ (1 / 2 : ℝ))
    push_cast; linarith
  have hU6 : 1 ≤ U ^ (6 * k + 1) := one_le_pow₀ hU1
  have hU10 : 1 ≤ U ^ (10 * k + 1) := one_le_pow₀ hU1
  have hin : 2 + 2 * (Rg.Fcb β jj k L * (2 * (2 * Rg.Qb β jj k L * 1024 + 2 * 100 + 1))) ≤
      (2 + 4 * 6747 * (1 + 2 ^ k)) * (U ^ (10 * k + 1) * U ^ (6 * k + 1)) := by
    have a : 2 * Rg.Qb β jj k L * 1024 + 2 * 100 + 1 ≤ 6747 * U ^ (6 * k + 1) := by nlinarith
    have b := mul_le_mul hFc a (by positivity) (by positivity)
    have hp : 1 ≤ U ^ (10 * k + 1) * U ^ (6 * k + 1) := one_le_mul_of_one_le_of_one_le hU10 hU6
    have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
    nlinarith
  have hUU : U ^ (10 * k + 1) * U ^ (6 * k + 1) = Real.exp ((16 * k + 2 : ℝ) * T) := by
    rw [← pow_add, hU, exp_pow']; congr 1; push_cast; ring
  rw [hUU] at hin
  unfold Rg.G
  have hfin : c * (Real.exp (L ^ (1 / 2 : ℝ)) * Real.exp ((16 * k + 2 : ℝ) * T)) ≤ Real.exp (L ^ γ₀) := by
    rw [← Real.exp_add, ← Real.exp_log hc0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left p1 (show (0 : ℝ) ≤ 16 * k + 2 by positivity)
    nlinarith
  have hE0 : 0 ≤ Real.exp ((16 * k + 2 : ℝ) * T) := (Real.exp_pos _).le
  have hin0 : 0 ≤ 2 + 2 * (Rg.Fcb β jj k L * (2 * (2 * Rg.Qb β jj k L * 1024 + 2 * 100 + 1))) := by positivity
  calc (((2 * Rg.R L : ℕ) : ℝ) + 1) * (2 + 2 * (Rg.Fcb β jj k L * (2 * (2 * Rg.Qb β jj k L * 1024 + 2 * 100 + 1))))
      ≤ (3 * Real.exp (L ^ (1 / 2 : ℝ))) * ((2 + 4 * 6747 * (1 + 2 ^ k)) * Real.exp ((16 * k + 2 : ℝ) * T)) :=
        mul_le_mul hR1 hin hin0 (by positivity)
    _ = c * (Real.exp (L ^ (1 / 2 : ℝ)) * Real.exp ((16 * k + 2 : ℝ) * T)) := by rw [hc]; ring
    _ ≤ Real.exp (L ^ γ₀) := hfin

end H1Lichtman

#print axioms H1Lichtman.ev_gPP
#print axioms H1Lichtman.ev_gW
#print axioms H1Lichtman.ev_gNb
#print axioms H1Lichtman.ev_gFQ
