/-
# Parâmetros do bloco: B, primos médios, R, J₀ e os níveis   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

O QUE ESTÁ PROVADO
  Desigualdades elementares sobre B = nB α β A, λ_j, os primos de P_j, R = ⌊u^κ⌋, jmax, e as
  condições de nível (tipo I e Bombieri–Vinogradov), sob hipóteses numéricas sobre u = ln A.
-/
import VazamentoParamFatos
import Mathlib.Tactic

open Filter Topology MostradoresEHLonga

namespace CotaDoVazamento

/-! ## B -/

theorem B_le_two_log {α β : ℝ} (hαβ0 : 0 ≤ β - α) (hαβ1 : β - α ≤ 1) {A : ℕ}
    (hu : 1 ≤ Real.log A) : (nB α β A : ℝ) ≤ 2 * Real.log (Real.log A) := by
  have hl : 0 ≤ Real.log (Real.log A) := Real.log_nonneg hu
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h1 : (nB α β A : ℝ) ≤ (β - α) * Real.log (Real.log A) / Real.log 2 :=
    Nat.floor_le (by positivity)
  have h2 : (β - α) * Real.log (Real.log A) / Real.log 2 ≤ 2 * Real.log (Real.log A) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem exp_nat_mul_log_two (n : ℕ) : Real.exp (n * Real.log 2) = (2 : ℝ) ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

theorem two_pow_B_le {α β : ℝ} (hαβ0 : 0 ≤ β - α) {A : ℕ} (hu : 1 ≤ Real.log A) :
    (2 : ℝ) ^ (nB α β A) ≤ (Real.log A) ^ (β - α) := by
  have hl : 0 ≤ Real.log (Real.log A) := Real.log_nonneg hu
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (nB α β A : ℝ) ≤ (β - α) * Real.log (Real.log A) / Real.log 2 :=
    Nat.floor_le (by positivity)
  rw [← exp_nat_mul_log_two, Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  rw [le_div_iff₀ hl2] at h1
  linarith

theorem two_pow_B_ge {α β : ℝ} {A : ℕ} (hu : 1 ≤ Real.log A) :
    (Real.log A) ^ (β - α) ≤ 2 * (2 : ℝ) ^ (nB α β A) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (β - α) * Real.log (Real.log A) / Real.log 2 < nB α β A + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hl2] at h1
  have e : 2 * (2 : ℝ) ^ (nB α β A) = Real.exp (((nB α β A + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [exp_nat_mul_log_two, pow_succ]; ring
  rw [e, Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith

theorem two_pow_B_le_u {α β : ℝ} (hαβ0 : 0 ≤ β - α) (hαβ1 : β - α ≤ 1) {A : ℕ}
    (hu : 1 ≤ Real.log A) : (2 : ℝ) ^ (nB α β A) ≤ Real.log A := by
  calc (2 : ℝ) ^ (nB α β A) ≤ (Real.log A) ^ (β - α) := two_pow_B_le hαβ0 hu
    _ ≤ (Real.log A) ^ (1 : ℝ) := rpow_le_rpow_exp hu hαβ1
    _ = Real.log A := Real.rpow_one _

/-! ## λ_j e os primos médios -/

theorem lam_ge {α : ℝ} {A j : ℕ} (hj : 1 ≤ j) (hu : 0 ≤ Real.log A) :
    (Real.log A) ^ α ≤ lam α A j := by
  unfold lam
  have h1 : (1 : ℝ) ≤ 2 ^ (j - 1) := one_le_pow₀ (by norm_num)
  have h2 : 0 ≤ (Real.log A) ^ α := Real.rpow_nonneg hu α
  nlinarith

theorem two_lam_le {α β : ℝ} (hαβ0 : 0 ≤ β - α) {A : ℕ} (hu : 1 ≤ Real.log A) {j : ℕ}
    (hj1 : 1 ≤ j) (hjB : j ≤ nB α β A) : 2 * lam α A j ≤ (Real.log A) ^ β := by
  unfold lam
  have h1 : (2 : ℝ) * 2 ^ (j - 1) ≤ 2 ^ (nB α β A) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := two_pow_B_le hαβ0 hu
  have hpos : 0 ≤ (Real.log A) ^ α := Real.rpow_nonneg (by linarith) α
  have e : (Real.log A) ^ β = (Real.log A) ^ (β - α) * (Real.log A) ^ α := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  calc 2 * (2 ^ (j - 1) * (Real.log A) ^ α) = (2 * 2 ^ (j - 1)) * (Real.log A) ^ α := by ring
    _ ≤ 2 ^ (nB α β A) * (Real.log A) ^ α := mul_le_mul_of_nonneg_right h1 hpos
    _ ≤ (Real.log A) ^ (β - α) * (Real.log A) ^ α := mul_le_mul_of_nonneg_right h2 hpos
    _ = (Real.log A) ^ β := e.symm

theorem primos_medios {α β c : ℝ} (hαβ0 : 0 ≤ β - α) {A : ℕ} (hu : 1 ≤ Real.log A)
    (hcα : 3 * (Real.log A) ^ c ≤ (Real.log A) ^ α) {Y : ℝ}
    (hY : Y ≤ Real.exp (3 * (Real.log A) ^ c)) :
    ∀ j ∈ Finset.Icc 1 (nB α β A), ∀ p ∈ Pint α A j,
      Y < p ∧ Plowf α A ≤ p ∧ (p : ℝ) ≤ Pmaxf β A := by
  intro j hj p hp
  have hj' := Finset.mem_Icc.mp hj
  have hP := mem_Pint.mp hp
  have hl := lam_ge (α := α) (A := A) hj'.1 (by linarith)
  have h2l := two_lam_le hαβ0 hu hj'.1 hj'.2
  refine ⟨?_, ?_, ?_⟩
  · calc Y ≤ Real.exp (3 * (Real.log A) ^ c) := hY
      _ ≤ Real.exp ((Real.log A) ^ α) := Real.exp_le_exp.mpr hcα
      _ ≤ Real.exp (lam α A j) := Real.exp_le_exp.mpr hl
      _ < p := hP.2.1
  · unfold Plowf
    exact (Real.exp_le_exp.mpr hl).trans hP.2.1.le
  · unfold Pmaxf
    exact hP.2.2.trans (Real.exp_le_exp.mpr h2l)

theorem lam_ge_one {α β : ℝ} (hα : 0 ≤ α) {A : ℕ} (hu : 1 ≤ Real.log A) :
    ∀ j ∈ Finset.Icc 1 (nB α β A), 1 ≤ lam α A j :=
  fun j hj => (rpow_ge_one hu hα).trans (lam_ge (Finset.mem_Icc.mp hj).1 (by linarith))

theorem lam_ge_30B {α β : ℝ} (hαβ0 : 0 ≤ β - α) (hαβ1 : β - α ≤ 1) {A : ℕ}
    (hu : 1 ≤ Real.log A) (h60 : 60 * Real.log (Real.log A) ≤ (Real.log A) ^ α) :
    ∀ j ∈ Finset.Icc 1 (nB α β A), 30 * (nB α β A : ℝ) ≤ lam α A j := by
  intro j hj
  have h1 := B_le_two_log hαβ0 hαβ1 hu
  have h2 := lam_ge (α := α) (A := A) (Finset.mem_Icc.mp hj).1 (by linarith)
  linarith

theorem soma_PSall_le {α β : ℝ} {A : ℕ} (hu : 1 ≤ Real.log A) (hα : 0 ≤ α) :
    ∑ p ∈ (Finset.Icc 1 (nB α β A)).biUnion (Pint α A), (1 : ℝ) / p ≤ 62 * (nB α β A : ℝ) := by
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast um_le_A hu
  have hlam := lam_ge_one (β := β) hα hu
  have h1 := soma_x_PS hA1 (Finset.Icc 1 (nB α β A)) (fun j hj => (Finset.mem_Icc.mp hj).1) hlam
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) h1
  obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
  have hp2 : (2 : ℝ) < p := p_maior_que_dois (hlam j hj) hpj
  rw [abs_of_nonneg (by apply div_nonneg <;> linarith)]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem card_PSall_le {α β : ℝ} {A : ℕ} {Pm : ℝ} (hPm : 1 ≤ Pm)
    (hP : ∀ j ∈ Finset.Icc 1 (nB α β A), ∀ p ∈ Pint α A j, (p : ℝ) ≤ Pm) :
    (((Finset.Icc 1 (nB α β A)).biUnion (Pint α A)).card : ℝ) ≤ Pm := by
  have hsub : (Finset.Icc 1 (nB α β A)).biUnion (Pint α A) ⊆ Finset.Icc 1 ⌊Pm⌋₊ := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_Icc.mpr ⟨(prime_of_mem_Pint hpj).one_lt.le, Nat.le_floor (hP j hj p hpj)⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  calc (((Finset.Icc 1 (nB α β A)).biUnion (Pint α A)).card : ℝ) ≤ ⌊Pm⌋₊ := by exact_mod_cast h1
    _ ≤ Pm := Nat.floor_le (by linarith)

/-! ## Os primos pequenos -/

theorem card_Pz_le {z : ℝ} (hz : 0 ≤ z) : ((Pz z).card : ℝ) ≤ z := by
  have h1 : (Pz z).card ≤ ⌊z⌋₊ := by
    unfold Pz
    calc ((Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime).card ≤ (Finset.Icc 1 ⌊z⌋₊).card :=
          Finset.card_filter_le _ _
      _ = ⌊z⌋₊ := by rw [Nat.card_Icc]; omega
  calc ((Pz z).card : ℝ) ≤ ⌊z⌋₊ := by exact_mod_cast h1
    _ ≤ z := Nat.floor_le hz

theorem soma_Pz_zz {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) {A : ℕ} (hu : 1 ≤ Real.log A) :
    ∑ p ∈ Pz (zz ζ A), (1 : ℝ) / p ≤ Real.log (Real.log A) + 40 := by
  have hz := soma_Pz_le (z := zz ζ A) (Real.exp_pos _)
    (by rw [zz_eq, Real.log_exp]; exact rpow_ge_one hu hζ0)
  have hlz : Real.log (Real.log (zz ζ A)) = ζ * Real.log (Real.log A) := by
    rw [zz_eq, Real.log_exp, Real.log_rpow (by linarith)]
  rw [hlz] at hz
  have hl : 0 ≤ Real.log (Real.log A) := Real.log_nonneg hu
  nlinarith

/-! ## O fatorial -/

theorem pow_div_fact_le {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : Real.exp 2 * x ≤ n) :
    x ^ n / n.factorial ≤ Real.exp (-(n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  have h1 := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hn0.le n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hxn : Real.exp 1 * x / n ≤ Real.exp (-1) := by
    rw [div_le_iff₀ hn0]
    have h2 : Real.exp (-1) * (Real.exp 2 * x) ≤ Real.exp (-1) * n :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    have e : Real.exp (-1) * (Real.exp 2 * x) = Real.exp 1 * x := by
      rw [← mul_assoc, ← Real.exp_add]; norm_num
    linarith
  have e1 : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul]; ring_nf
  calc x ^ n / n.factorial = (x / n) ^ n * ((n : ℝ) ^ n / n.factorial) := by
        rw [div_pow]; field_simp
    _ ≤ (x / n) ^ n * Real.exp n := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (Real.exp 1 * x / n) ^ n := by rw [e1, mul_div_assoc, mul_pow]; ring
    _ ≤ (Real.exp (-1)) ^ n := pow_le_pow_left₀ (by positivity) hxn n
    _ = Real.exp (-(n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem fat_R {κ : ℝ} {A : ℕ} (hu : 1 ≤ Real.log A)
    (hκ : 1000 * (Real.log (Real.log A) + 40) ≤ (Real.log A) ^ κ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 125 * (Real.log (Real.log A) + 40)) :
    x ^ (Rf κ A + 1) / (Rf κ A + 1).factorial ≤ Real.exp (-(Real.log A) ^ κ) := by
  have hl : 0 ≤ Real.log (Real.log A) := Real.log_nonneg hu
  have he2 : Real.exp 2 < 7.4 := by
    have := Real.exp_one_lt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith [Real.exp_pos 1]
  have hR := Nat.lt_floor_add_one ((Real.log A) ^ κ)
  have hn : Real.exp 2 * x ≤ ((Rf κ A + 1 : ℕ) : ℝ) := by
    push_cast
    unfold Rf
    nlinarith [Real.exp_pos 2]
  refine (pow_div_fact_le hx0 hn).trans (Real.exp_le_exp.mpr ?_)
  push_cast; unfold Rf; linarith

theorem R_le_u {κ : ℝ} {A : ℕ} (hu : 0 ≤ Real.log A) : (Rf κ A : ℝ) ≤ (Real.log A) ^ κ :=
  Nat.floor_le (Real.rpow_nonneg hu κ)

theorem hR_exc {α β κ : ℝ} (hαβ0 : 0 ≤ β - α) (hαβ1 : β - α ≤ 1) {A : ℕ} (hu : 1 ≤ Real.log A)
    (hκ : 1000 * (Real.log (Real.log A) + 40) ≤ (Real.log A) ^ κ) :
    124 * (nB α β A : ℝ) ≤ Rf κ A + 2 := by
  have h1 := B_le_two_log hαβ0 hαβ1 hu
  have hR := Nat.lt_floor_add_one ((Real.log A) ^ κ)
  have hl : 0 ≤ Real.log (Real.log A) := Real.log_nonneg hu
  unfold Rf; linarith

/-! ## J₀ -/

theorem jmax_spec {β : ℝ} {k A : ℕ} (hu : 0 ≤ Real.log A) :
    Pmaxf β A ^ k < (2 : ℝ) ^ (jmaxf β k A + 1) := by
  unfold Pmaxf jmaxf
  set m := ⌈2 * (k : ℝ) * (Real.log A) ^ β⌉₊ with hmdef
  have hm : 2 * (k : ℝ) * (Real.log A) ^ β ≤ m := Nat.le_ceil _
  have e1 : (2 : ℝ) ^ (((m : ℕ) : ℤ) + 1) = 2 ^ (m + 1) := by
    rw [show ((m : ℕ) : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [e1, ← Real.exp_nat_mul, ← exp_nat_mul_log_two]
  apply Real.exp_lt_exp.mpr
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hb : 0 ≤ (Real.log A) ^ β := Real.rpow_nonneg hu β
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  nlinarith [mul_nonneg hk hb]

theorem card_J0_le {β : ℝ} (hβ : β ≤ 1) {k A : ℕ} (hu : 1 ≤ Real.log A) :
    ((Finset.Icc (-2 : ℤ) (jmaxf β k A)).card : ℝ) ≤ (2 * k + 4) * Real.log A := by
  rw [Int.card_Icc]
  unfold jmaxf
  set m := ⌈2 * (k : ℝ) * (Real.log A) ^ β⌉₊ with hmdef
  have e : ((m : ℤ) + 1 - (-2)).toNat = m + 3 := by
    have : (m : ℤ) + 1 - (-2) = ((m + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [e]
  have hb0 : 0 ≤ (Real.log A) ^ β := Real.rpow_nonneg (by linarith) β
  have hm : (m : ℝ) < 2 * (k : ℝ) * (Real.log A) ^ β + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb : (Real.log A) ^ β ≤ Real.log A := by
    calc (Real.log A) ^ β ≤ (Real.log A) ^ (1 : ℝ) := rpow_le_rpow_exp hu hβ
      _ = Real.log A := Real.rpow_one _
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left hb hk]

end CotaDoVazamento

#print axioms CotaDoVazamento.two_pow_B_ge
#print axioms CotaDoVazamento.primos_medios
#print axioms CotaDoVazamento.fat_R
#print axioms CotaDoVazamento.jmax_spec
#print axioms CotaDoVazamento.card_J0_le
