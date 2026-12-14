/-
# Assintótica da cota do bloco: as três formas pequenas   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

DEFINIÇÕES
  Peq f : para todo ε > 0, f(A) ≤ ε·A para A grande (f = o(A) por cima).

O QUE ESTÁ PROVADO (sem hipótese)
  * `K1` : C·A·(ln A)^a, a < 0.
  * `K2` : C·A·(ln A)^p·exp(−(ln A)^κ), κ > 0.
  * `K3` : C·(ln A)^p·exp(θ ln A + D (ln A)^γ), θ < 1, γ < 1.
  As três são Peq. `Peq_add`, `Peq_le`: fechamento.
-/
import VazamentoBlocoCota
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Topology MostradoresEHLonga

namespace CotaDoVazamento

/-- `f(A) ≤ ε·A` para A grande, para todo ε > 0. -/
def Peq (f : ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ A : ℕ in atTop, f A ≤ ε * A

theorem tendsto_log_nat : Tendsto (fun A : ℕ => Real.log A) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem ev_log {P : ℝ → Prop} (h : ∀ᶠ u in atTop, P u) :
    ∀ᶠ A : ℕ in atTop, P (Real.log A) :=
  tendsto_log_nat.eventually h

theorem Peq_le {f g : ℕ → ℝ} (hg : Peq g) (h : ∀ᶠ A in atTop, f A ≤ g A) : Peq f := by
  intro ε hε
  filter_upwards [hg ε hε, h] with A h1 h2
  linarith

theorem Peq_add {f g : ℕ → ℝ} (hf : Peq f) (hg : Peq g) : Peq (fun A => f A + g A) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (by linarith), hg (ε / 2) (by linarith)] with A h1 h2
  linarith

theorem Peq_smul {f : ℕ → ℝ} (hf : Peq f) {C : ℝ} (hC : 0 ≤ C) : Peq (fun A => C * f A) := by
  intro ε hε
  rcases eq_or_lt_of_le hC with h0 | hpos
  · filter_upwards [eventually_ge_atTop 0] with A _
    rw [← h0, zero_mul]; positivity
  · filter_upwards [hf (ε / C) (div_pos hε hpos)] with A h1
    have := mul_le_mul_of_nonneg_left h1 hC
    calc C * f A ≤ C * (ε / C * A) := this
      _ = ε * A := by field_simp

/-- Do limite zero a "≤ ε". -/
theorem ev_le_of_tendsto {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in atTop, g u ≤ ε :=
  (hg.eventually (gt_mem_nhds hε)).mono fun _ h => h.le

theorem K1 {C : ℝ} (hC : 0 ≤ C) {a : ℝ} (ha : a < 0) :
    Peq (fun A => C * A * (Real.log A) ^ a) := by
  have h := tendsto_rpow_neg_atTop (y := -a) (by linarith)
  simp only [neg_neg] at h
  have h' : Tendsto (fun u : ℝ => C * u ^ a) atTop (𝓝 0) := by
    simpa using h.const_mul C
  intro ε hε
  filter_upwards [ev_log (ev_le_of_tendsto h' hε)] with A hA
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc C * A * (Real.log A) ^ a = A * (C * (Real.log A) ^ a) := by ring
    _ ≤ A * ε := mul_le_mul_of_nonneg_left hA hA0
    _ = ε * A := by ring

theorem tendsto_pow_exp_neg_rpow (p : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun u : ℝ => u ^ p * Real.exp (-(u ^ κ))) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p : ℝ) / κ) 1 one_pos).comp
    (tendsto_rpow_atTop hκ)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  simp only [Function.comp, neg_mul, one_mul]
  congr 1
  rw [← Real.rpow_mul hu.le, mul_div_cancel₀ _ hκ.ne', Real.rpow_natCast]

theorem K2 {C : ℝ} (hC : 0 ≤ C) {κ : ℝ} (hκ : 0 < κ) (p : ℕ) :
    Peq (fun A => C * A * (Real.log A) ^ p * Real.exp (-(Real.log A) ^ κ)) := by
  have h' : Tendsto (fun u : ℝ => C * (u ^ p * Real.exp (-(u ^ κ)))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_exp_neg_rpow p hκ).const_mul C
  intro ε hε
  filter_upwards [ev_log (ev_le_of_tendsto h' hε)] with A hA
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc C * A * (Real.log A) ^ p * Real.exp (-(Real.log A) ^ κ)
      = A * (C * ((Real.log A) ^ p * Real.exp (-(Real.log A) ^ κ))) := by ring
    _ ≤ A * ε := mul_le_mul_of_nonneg_left hA hA0
    _ = ε * A := by ring

theorem ev_rpow_le_mul {γ θ : ℝ} (hγ : γ < 1) (hθ : 0 < θ) :
    ∀ᶠ u : ℝ in atTop, u ^ γ ≤ θ * u := by
  have h := tendsto_rpow_neg_atTop (y := 1 - γ) (by linarith)
  filter_upwards [ev_le_of_tendsto h hθ, eventually_gt_atTop (0 : ℝ)] with u hu hu0
  have e : u ^ γ = u ^ (-(1 - γ)) * u := by
    rw [← Real.rpow_add_one hu0.ne']; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hu hu0.le

theorem K3 {C : ℝ} (hC : 0 ≤ C) {θ D γ : ℝ} (hθ : θ < 1) (hD : 0 ≤ D) (hγ : γ < 1) (p : ℕ) :
    Peq (fun A => C * (Real.log A) ^ p * Real.exp (θ * Real.log A + D * (Real.log A) ^ γ)) := by
  set b := (1 - θ) / 2 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  have h' : Tendsto (fun u : ℝ => C * (u ^ (p : ℝ) * Real.exp (-b * u))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) b hb0).const_mul C
  have hDu : ∀ᶠ u : ℝ in atTop, D * u ^ γ ≤ b * u := by
    rcases eq_or_lt_of_le hD with h0 | hpos
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [← h0, zero_mul]; positivity
    · filter_upwards [ev_rpow_le_mul hγ (div_pos hb0 hpos)] with u hu
      have := mul_le_mul_of_nonneg_left hu hpos.le
      calc D * u ^ γ ≤ D * (b / D * u) := this
        _ = b * u := by field_simp
  intro ε hε
  filter_upwards [ev_log (ev_le_of_tendsto h' hε), ev_log hDu, eventually_ge_atTop 1,
    ev_log (eventually_gt_atTop (0 : ℝ))] with A h1 h2 hA1 hu0
  have hA : Real.exp (Real.log A) = A := Real.exp_log (by exact_mod_cast hA1)
  set u := Real.log A
  have hexp : Real.exp (θ * u + D * u ^ γ) ≤ Real.exp (-b * u) * A := by
    rw [← hA, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : θ = 1 - 2 * b := by rw [hb]; ring
    rw [this]; linarith
  have hup : (0 : ℝ) ≤ u ^ p := pow_nonneg hu0.le p
  calc C * u ^ p * Real.exp (θ * u + D * u ^ γ)
      ≤ C * u ^ p * (Real.exp (-b * u) * A) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (C * (u ^ (p : ℝ) * Real.exp (-b * u))) * A := by rw [Real.rpow_natCast]; ring
    _ ≤ ε * A := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg A)

end CotaDoVazamento

#print axioms CotaDoVazamento.K1
#print axioms CotaDoVazamento.K2
#print axioms CotaDoVazamento.K3
