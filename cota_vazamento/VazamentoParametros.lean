/-
# Parâmetros do bloco em função de A, e fatos eventuais   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

DEFINIÇÕES (u = ln A)
  W0f A = ⌊A^{1/50}⌋,  t0f = log₂ W₀,  t1f = log₂(2A/W₀),  Pf A = ⌊u^{10}⌋,  Rf κ A = ⌊u^κ⌋,
  Pmaxf β A = exp(u^β),  Plowf α A = exp(u^α),  jmaxf β k A = ⌈2k·u^β⌉.

O QUE ESTÁ PROVADO (sem hipótese)
  * `Pz_eq`, `mertens_const_le` (constante de Meissel–Mertens ≤ 25), `soma_Pz_le`
    (Σ_{p ≤ z} 1/p ≤ ln ln z + 40 para ln z ≥ 1), da PaperLib.
  * Fatos eventuais G1–G4 em u.
-/
import VazamentoAssint
import Mathlib.Tactic

open Filter Topology MostradoresEHLonga

namespace CotaDoVazamento

/-! ## 1. Mertens por cima para os primos pequenos -/

theorem Pz_eq (z : ℝ) : Pz z = Nat.primesLE ⌊z⌋₊ := by
  unfold Pz
  rw [Nat.primesLE_eq_filter_range]
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨h1, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

theorem mertens_const_le : EulerProduct.meisselMertensConstant ≤ 25 := by
  have h := NumberTheory.TuranKubilius.abs_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_le
    (x := 2) le_rfl
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfl] at h
  have hS : ∑ p ∈ Nat.primesLE 2, (1 : ℝ) / p ≤ 3 / 2 := by
    have hsub : Nat.primesLE 2 ⊆ Finset.range 3 := by
      rw [Nat.primesLE_eq_filter_range]; exact Finset.filter_subset _ _
    calc ∑ p ∈ Nat.primesLE 2, (1 : ℝ) / p ≤ ∑ p ∈ Nat.primesLE 2, (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := by
            have := (Nat.prime_of_mem_primesLE hp).two_le
            exact_mod_cast this
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      _ = (Nat.primesLE 2).card * (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (1 / 2 : ℝ) := by
          have := Finset.card_le_card hsub
          rw [Finset.card_range] at this
          have : ((Nat.primesLE 2).card : ℝ) ≤ 3 := by exact_mod_cast this
          linarith
      _ = 3 / 2 := by norm_num
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 1 := log_dois_lt_um
  have hll : -1 ≤ Real.log (Real.log 2) := by
    have h1 : Real.log (1 / 2) ≤ Real.log (Real.log 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h2 : Real.log (1 / 2) = - Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have h15 : 15 / Real.log 2 ≤ 22 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have := (abs_le.mp h).1
  linarith

theorem soma_Pz_le {z : ℝ} (hz0 : 0 < z) (hz : 1 ≤ Real.log z) :
    ∑ p ∈ Pz z, (1 : ℝ) / p ≤ Real.log (Real.log z) + 40 := by
  have hz2 : (2 : ℝ) ≤ z := by
    have h1 : Real.exp 1 ≤ z := by
      rw [← Real.exp_log hz0]; exact Real.exp_le_exp.mpr hz
    linarith [dois_lt_exp_um]
  have h := NumberTheory.TuranKubilius.abs_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_le hz2
  rw [← Pz_eq] at h
  have h15 : 15 / Real.log z ≤ 15 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have := (abs_le.mp h).2
  have := mertens_const_le
  linarith

/-! ## 2. Fatos eventuais em u -/

theorem G1 {γ θ C : ℝ} (hγ : γ < 1) (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∀ᶠ u : ℝ in atTop, C * u ^ γ ≤ θ * u := by
  rcases eq_or_lt_of_le hC with h0 | hpos
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [← h0, zero_mul]; positivity
  · filter_upwards [ev_rpow_le_mul hγ (div_pos hθ hpos)] with u hu
    have := mul_le_mul_of_nonneg_left hu hpos.le
    calc C * u ^ γ ≤ C * (θ / C * u) := this
      _ = θ * u := by field_simp

theorem log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * x ^ ((1 : ℝ) / 2) := by
  have := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
  calc Real.log x ≤ x ^ ((1 : ℝ) / 2) / (1 / 2) := this
    _ = 2 * x ^ ((1 : ℝ) / 2) := by ring

theorem G2 {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∀ᶠ u : ℝ in atTop, C * Real.log (2 * u) ≤ θ * u := by
  have h := G1 (γ := (1 : ℝ) / 2) (θ := θ) (C := 2 * C * 2 ^ ((1 : ℝ) / 2)) (by norm_num) hθ
    (by positivity)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with u hu hu0
  have h1 := log_le_two_sqrt (by linarith : (0 : ℝ) ≤ 2 * u)
  rw [Real.mul_rpow (by norm_num) hu0.le] at h1
  calc C * Real.log (2 * u) ≤ C * (2 * (2 ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left h1 hC
    _ = 2 * C * 2 ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2) := by ring
    _ ≤ θ * u := hu

theorem G3 {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) :
    ∀ᶠ u : ℝ in atTop, C * (Real.log u + 40) ≤ u ^ κ := by
  have hv := (tendsto_rpow_atTop (by linarith : 0 < κ / 2)).eventually_ge_atTop
    (C * (2 / κ) + 40 * C + 1)
  filter_upwards [hv, eventually_ge_atTop (1 : ℝ)] with u hv hu1
  have hu0 : (0 : ℝ) ≤ u := by linarith
  set v := u ^ (κ / 2) with hvdef
  have hv1 : 1 ≤ v := by
    have : (0 : ℝ) ≤ C * (2 / κ) + 40 * C := by positivity
    linarith
  have hlog : Real.log u ≤ (2 / κ) * v := by
    have := Real.log_le_rpow_div hu0 (by linarith : 0 < κ / 2)
    calc Real.log u ≤ u ^ (κ / 2) / (κ / 2) := this
      _ = (2 / κ) * v := by rw [hvdef]; field_simp
  have hsq : u ^ κ = v * v := by
    rw [hvdef, ← Real.rpow_add' hu0 (by linarith)]; congr 1; ring
  rw [hsq]
  calc C * (Real.log u + 40) ≤ C * ((2 / κ) * v + 40) := by
        apply mul_le_mul_of_nonneg_left _ hC; linarith
    _ = (C * (2 / κ)) * v + 40 * C := by ring
    _ ≤ (C * (2 / κ)) * v + 40 * C * v := by nlinarith [mul_nonneg hC (le_refl (0:ℝ))]
    _ = (C * (2 / κ) + 40 * C) * v := by ring
    _ ≤ v * v := by nlinarith

theorem G4 (p : ℕ) {θ : ℝ} (hθ : 0 < θ) (C : ℝ) :
    ∀ᶠ u : ℝ in atTop, C * u ^ p ≤ Real.exp (θ * u) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) θ hθ
  have h' : Tendsto (fun u : ℝ => |C| * (u ^ (p : ℝ) * Real.exp (-θ * u))) atTop (𝓝 0) := by
    simpa using h.const_mul |C|
  filter_upwards [ev_le_of_tendsto h' one_pos, eventually_gt_atTop (0 : ℝ)] with u hu hu0
  rw [Real.rpow_natCast] at hu
  have he : Real.exp (-θ * u) * Real.exp (θ * u) = 1 := by
    rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (θ * u)
  have hup : 0 ≤ u ^ p := pow_nonneg hu0.le p
  calc C * u ^ p ≤ |C| * u ^ p := mul_le_mul_of_nonneg_right (le_abs_self C) hup
    _ = |C| * (u ^ p * Real.exp (-θ * u)) * Real.exp (θ * u) := by
        rw [mul_assoc, mul_assoc, he, mul_one]
    _ ≤ 1 * Real.exp (θ * u) := mul_le_mul_of_nonneg_right hu hE.le
    _ = Real.exp (θ * u) := one_mul _

end CotaDoVazamento

#print axioms CotaDoVazamento.soma_Pz_le
#print axioms CotaDoVazamento.G1
#print axioms CotaDoVazamento.G2
#print axioms CotaDoVazamento.G3
#print axioms CotaDoVazamento.G4
