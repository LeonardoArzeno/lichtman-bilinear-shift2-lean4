/-
# Condições de nível e cotas elementares dos átomos da cota do bloco   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

O QUE ESTÁ PROVADO
  * `nivel_TI` : 2·W₀²·z^R·Pmax^R ≤ √(A/Y)/(ln 3A)^{B₂}.
  * `nivel_BV` : ⌊Y⌋·Pmax^{R+1} ≤ √(2A)/(ln 2A)^{B₃}.
  * `fato_AY`, `fato_log2`, `fato_logAY`, e cotas de Hm, ⌊Y⌋, ln⌊Y⌋, ln 2A, B, 2^B.
  Todas sob hipóteses numéricas sobre u = ln A (verdadeiras para A grande).
-/
import VazamentoParamFatos2
import Mathlib.Tactic

open Filter Topology MostradoresEHLonga

namespace CotaDoVazamento

theorem sqrt_exp (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
  rw [show Real.exp t = Real.exp (t / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  exact Real.sqrt_sq (Real.exp_pos _).le

theorem log3_le_two : Real.log 3 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith

theorem nivel_TI {ζ β κ γ₀ c B₂ : ℝ} {A : ℕ} (hu : 1000 ≤ Real.log A) (hB₂ : 0 ≤ B₂)
    (hκζ : κ + ζ ≤ γ₀) (hκβ : κ + β ≤ γ₀)
    (hc : 3 * (Real.log A) ^ c ≤ Real.log A / 400)
    (hγ : 4 * (Real.log A) ^ γ₀ ≤ Real.log A / 100)
    (hB : B₂ * Real.log (2 * Real.log A) ≤ Real.log A / 100)
    {Y : ℝ} (hY1 : 1 ≤ Y) (hY : Y ≤ Real.exp (3 * (Real.log A) ^ c)) :
    2 * ((W0f A ^ 2 : ℕ) : ℝ) * (zz ζ A) ^ (Rf κ A) * (Pmaxf β A) ^ (Rf κ A)
      ≤ Real.sqrt (A / Y) / (Real.log (3 * A)) ^ B₂ := by
  have hu1 : 1 ≤ Real.log A := by linarith
  have hA := A_exp hu1
  have hR := R_le_u (κ := κ) (A := A) (by linarith)
  have hA0 : (0 : ℝ) < A := by have := um_le_A hu1; exact_mod_cast this
  have hlog3 : Real.log (3 * (A : ℝ)) = Real.log 3 + Real.log A :=
    Real.log_mul (by norm_num) hA0.ne'
  have hW := W0_le A
  unfold Pmaxf
  rw [zz_eq]
  set u := Real.log (A : ℝ) with hudef
  have hu0 : 0 < u := by linarith
  have hW2 : ((W0f A ^ 2 : ℕ) : ℝ) ≤ Real.exp (u / 25) := by
    push_cast
    calc (W0f A : ℝ) ^ 2 ≤ Real.exp (u / 50) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW 2
      _ = Real.exp (u / 25) := by rw [← Real.exp_nat_mul]; ring_nf
  have hzR : Real.exp (u ^ ζ) ^ (Rf κ A) ≤ Real.exp (u ^ γ₀) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc (Rf κ A : ℝ) * u ^ ζ ≤ u ^ κ * u ^ ζ :=
          mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hu0.le _)
      _ = u ^ (κ + ζ) := (Real.rpow_add hu0 _ _).symm
      _ ≤ u ^ γ₀ := rpow_le_rpow_exp hu1 hκζ
  have hPR : Real.exp (u ^ β) ^ (Rf κ A) ≤ Real.exp (u ^ γ₀) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc (Rf κ A : ℝ) * u ^ β ≤ u ^ κ * u ^ β :=
          mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hu0.le _)
      _ = u ^ (κ + β) := (Real.rpow_add hu0 _ _).symm
      _ ≤ u ^ γ₀ := rpow_le_rpow_exp hu1 hκβ
  have hLHS : 2 * ((W0f A ^ 2 : ℕ) : ℝ) * Real.exp (u ^ ζ) ^ (Rf κ A) * Real.exp (u ^ β) ^ (Rf κ A)
      ≤ Real.exp (Real.log 2 + u / 25 + 2 * u ^ γ₀) := by
    have e : Real.exp (Real.log 2 + u / 25 + 2 * u ^ γ₀)
        = 2 * Real.exp (u / 25) * Real.exp (u ^ γ₀) * Real.exp (u ^ γ₀) := by
      rw [show Real.log 2 + u / 25 + 2 * u ^ γ₀ = Real.log 2 + u / 25 + u ^ γ₀ + u ^ γ₀ by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
    rw [e]
    gcongr
  have hY0 : 0 < Y := by linarith
  have hAY : Real.exp (u - 3 * u ^ c) ≤ (A : ℝ) / Y := by
    rw [hA, Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hY0 hY
  have hpos3 : 0 < Real.log (3 * (A : ℝ)) := by
    rw [hlog3]; have := Real.log_pos (by norm_num : (1 : ℝ) < 3); linarith
  have hden : (Real.log (3 * (A : ℝ))) ^ B₂ ≤ Real.exp (B₂ * Real.log (2 * u)) := by
    calc (Real.log (3 * (A : ℝ))) ^ B₂ ≤ (2 * u) ^ B₂ :=
          Real.rpow_le_rpow hpos3.le (by rw [hlog3]; linarith [log3_le_two]) hB₂
      _ = Real.exp (B₂ * Real.log (2 * u)) := by
          rw [Real.rpow_def_of_pos (by linarith)]; ring_nf
  have hdenpos : 0 < (Real.log (3 * (A : ℝ))) ^ B₂ := Real.rpow_pos_of_pos hpos3 _
  have hnum : Real.exp ((u - 3 * u ^ c) / 2) ≤ Real.sqrt (A / Y) := by
    rw [← sqrt_exp]; exact Real.sqrt_le_sqrt hAY
  have hRHS : Real.exp ((u - 3 * u ^ c) / 2 - B₂ * Real.log (2 * u))
      ≤ Real.sqrt (A / Y) / (Real.log (3 * A)) ^ B₂ := by
    rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) hdenpos]
    exact mul_le_mul hnum hden hdenpos.le (Real.sqrt_nonneg _)
  refine hLHS.trans (le_trans (Real.exp_le_exp.mpr ?_) hRHS)
  have := log_dois_lt_um
  linarith

theorem nivel_BV {β κ γ₀ c B₃ : ℝ} {A : ℕ} (hu : 1000 ≤ Real.log A) (hB₃ : 0 ≤ B₃)
    (hκβ : κ + β ≤ γ₀) (hκ1 : 1 ≤ (Real.log A) ^ κ)
    (hc : 3 * (Real.log A) ^ c ≤ Real.log A / 400)
    (hγ : 4 * (Real.log A) ^ γ₀ ≤ Real.log A / 100)
    (hB : B₃ * Real.log (2 * Real.log A) ≤ Real.log A / 100)
    {Y : ℝ} (hY1 : 1 ≤ Y) (hY : Y ≤ Real.exp (3 * (Real.log A) ^ c)) :
    (⌊Y⌋₊ : ℝ) * (Pmaxf β A) ^ (Rf κ A + 1)
      ≤ Real.sqrt (2 * A) / (Real.log (2 * A)) ^ B₃ := by
  have hu1 : 1 ≤ Real.log A := by linarith
  have hA := A_exp hu1
  have hR := R_le_u (κ := κ) (A := A) (by linarith)
  have hA0 : (0 : ℝ) < A := by have := um_le_A hu1; exact_mod_cast this
  have hlog2 : Real.log (2 * (A : ℝ)) = Real.log 2 + Real.log A :=
    Real.log_mul (by norm_num) hA0.ne'
  have hfl : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
  unfold Pmaxf
  set u := Real.log (A : ℝ) with hudef
  have hu0 : 0 < u := by linarith
  have hPR : Real.exp (u ^ β) ^ (Rf κ A + 1) ≤ Real.exp (2 * u ^ γ₀) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    calc ((Rf κ A : ℝ) + 1) * u ^ β ≤ (2 * u ^ κ) * u ^ β :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu0.le _)
      _ = 2 * u ^ (κ + β) := by rw [Real.rpow_add hu0]; ring
      _ ≤ 2 * u ^ γ₀ := by linarith [rpow_le_rpow_exp (a := κ + β) (b := γ₀) hu1 hκβ]
  have hLHS : (⌊Y⌋₊ : ℝ) * Real.exp (u ^ β) ^ (Rf κ A + 1) ≤ Real.exp (3 * u ^ c + 2 * u ^ γ₀) := by
    rw [Real.exp_add]
    exact mul_le_mul (hfl.trans hY) hPR (by positivity) (Real.exp_pos _).le
  have hpos2 : 0 < Real.log (2 * (A : ℝ)) := by
    rw [hlog2]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  have hden : (Real.log (2 * (A : ℝ))) ^ B₃ ≤ Real.exp (B₃ * Real.log (2 * u)) := by
    calc (Real.log (2 * (A : ℝ))) ^ B₃ ≤ (2 * u) ^ B₃ :=
          Real.rpow_le_rpow hpos2.le (by rw [hlog2]; linarith [log_dois_lt_um]) hB₃
      _ = Real.exp (B₃ * Real.log (2 * u)) := by
          rw [Real.rpow_def_of_pos (by linarith)]; ring_nf
  have hdenpos : 0 < (Real.log (2 * (A : ℝ))) ^ B₃ := Real.rpow_pos_of_pos hpos2 _
  have hnum : Real.exp (u / 2) ≤ Real.sqrt (2 * A) := by
    rw [← sqrt_exp, ← hA]; exact Real.sqrt_le_sqrt (by linarith)
  have hRHS : Real.exp (u / 2 - B₃ * Real.log (2 * u)) ≤ Real.sqrt (2 * A) / (Real.log (2 * A)) ^ B₃ := by
    rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) hdenpos]
    exact mul_le_mul hnum hden hdenpos.le (Real.sqrt_nonneg _)
  refine hLHS.trans (le_trans (Real.exp_le_exp.mpr ?_) hRHS)
  linarith

theorem fato_AY {c : ℝ} {A : ℕ} (hu : 1000 ≤ Real.log A)
    (hc : 3 * (Real.log A) ^ c ≤ Real.log A / 400) {Y : ℝ}
    (hY : Y ≤ Real.exp (3 * (Real.log A) ^ c)) : 2 * Y ≤ A := by
  have hu1 : 1 ≤ Real.log A := by linarith
  rw [A_exp hu1]
  have h1 : Real.exp (3 * (Real.log A) ^ c) ≤ Real.exp (Real.log A / 400) := Real.exp_le_exp.mpr hc
  have h2 : 2 * Real.exp (Real.log A / 400) ≤ Real.exp (Real.log A) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [log_dois_lt_um]
  linarith

theorem fato_log2 {A : ℕ} (hu : 2 ≤ Real.log A) : Real.log (2 * A) ≤ (Real.log A) ^ (2 : ℝ) := by
  have hu1 : 1 ≤ Real.log A := by linarith
  have hA0 : (0 : ℝ) < A := by have := um_le_A hu1; exact_mod_cast this
  rw [Real.log_mul (by norm_num) hA0.ne', Real.rpow_two]
  nlinarith [log_dois_lt_um]

theorem fato_logAY {c : ℝ} {A : ℕ} (hu : 1 ≤ Real.log A)
    (hc : 3 * (Real.log A) ^ c ≤ Real.log A / 2) {Y : ℝ} (hY1 : 1 ≤ Y)
    (hY : Y ≤ Real.exp (3 * (Real.log A) ^ c)) : Real.log A / 2 ≤ Real.log (A / Y) := by
  have hA0 : (0 : ℝ) < A := by have := um_le_A hu; exact_mod_cast this
  rw [Real.log_div hA0.ne' (by linarith)]
  have : Real.log Y ≤ 3 * (Real.log A) ^ c := by
    calc Real.log Y ≤ Real.log (Real.exp (3 * (Real.log A) ^ c)) := Real.log_le_log (by linarith) hY
      _ = 3 * (Real.log A) ^ c := Real.log_exp _
  linarith

/-! ## Átomos -/

theorem atom_floorY {c : ℝ} {A : ℕ} {Y : ℝ} (hY1 : 1 ≤ Y)
    (hY : Y ≤ Real.exp (3 * (Real.log A) ^ c)) :
    (⌊Y⌋₊ : ℝ) ≤ Real.exp (3 * (Real.log A) ^ c) ∧ 0 ≤ Real.log ⌊Y⌋₊ ∧
      Real.log ⌊Y⌋₊ ≤ 3 * (Real.log A) ^ c := by
  have hfl : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hfl1 : (1 : ℝ) ≤ ⌊Y⌋₊ := by
    have : 1 ≤ ⌊Y⌋₊ := Nat.one_le_floor_iff _ |>.mpr hY1
    exact_mod_cast this
  refine ⟨hfl.trans hY, Real.log_nonneg hfl1, ?_⟩
  calc Real.log ⌊Y⌋₊ ≤ Real.log (Real.exp (3 * (Real.log A) ^ c)) :=
        Real.log_le_log (by linarith) (hfl.trans hY)
    _ = 3 * (Real.log A) ^ c := Real.log_exp _

theorem atom_log2A {A : ℕ} (hu : 1 ≤ Real.log A) :
    0 ≤ Real.log (2 * A) ∧ Real.log (2 * A) ≤ 2 * Real.log A := by
  have hA0 : (0 : ℝ) < A := by have := um_le_A hu; exact_mod_cast this
  rw [Real.log_mul (by norm_num) hA0.ne']
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  constructor <;> linarith [log_dois_lt_um]

theorem atom_sqrt2A {A : ℕ} (hu : 1 ≤ Real.log A) :
    Real.sqrt (2 * A) ≤ 2 * Real.exp (Real.log A / 2) := by
  have hA := A_exp hu
  have h1 : Real.sqrt (2 * (A : ℝ)) ≤ Real.sqrt (4 * A) :=
    Real.sqrt_le_sqrt (by have : (0 : ℝ) ≤ A := Nat.cast_nonneg A; linarith)
  have h2 : Real.sqrt (4 * (A : ℝ)) = 2 * Real.sqrt A := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt (A : ℝ) = Real.exp (Real.log A / 2) := by
    conv_lhs => rw [hA]
    exact sqrt_exp _
  linarith

theorem atom_B {α β : ℝ} (hαβ0 : 0 ≤ β - α) (hαβ1 : β - α ≤ 1) {A : ℕ} (hu : 1 ≤ Real.log A) :
    (nB α β A : ℝ) + 1 ≤ 3 * Real.log A := by
  have h1 := B_le_two_log hαβ0 hαβ1 hu
  have h2 : Real.log (Real.log A) ≤ Real.log A - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith

theorem atom_NH {α β : ℝ} (hαβ0 : 0 ≤ β - α) (hαβ1 : β - α ≤ 1) {A : ℕ} (hu : 1 ≤ Real.log A)
    (k : ℕ) :
    (3 * (k : ℝ) + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)
      ≤ ((3 * k + 1) * 3 ^ (3 * k)) * (Real.log A) ^ (3 * k) := by
  have h1 := atom_B hαβ0 hαβ1 hu
  have h2 : ((nB α β A : ℝ) + 1) ^ (3 * k) ≤ (3 * Real.log A) ^ (3 * k) :=
    pow_le_pow_left₀ (by positivity) h1 _
  rw [mul_pow] at h2
  calc (3 * (k : ℝ) + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)
      ≤ (3 * (k : ℝ) + 1) * (3 ^ (3 * k) * (Real.log A) ^ (3 * k)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((3 * k + 1) * 3 ^ (3 * k)) * (Real.log A) ^ (3 * k) := by ring

/-- A cota fina de NH: (B+1)^{3k} ≤ C·u^σ. -/
theorem atom_NH_fino {α β σ : ℝ} (hαβ0 : 0 ≤ β - α) (hαβ1 : β - α ≤ 1) (hσ : 0 < σ) {A : ℕ}
    (hu : 1 ≤ Real.log A) {k : ℕ} (hk : 1 ≤ k) :
    (3 * (k : ℝ) + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)
      ≤ ((3 * k + 1) * (2 / (σ / (3 * k)) + 1) ^ (3 * k)) * (Real.log A) ^ σ := by
  set θ := σ / (3 * k) with hθ
  have hk0 : (0 : ℝ) < 3 * k := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                   linarith
  have hθ0 : 0 < θ := div_pos hσ hk0
  have hu0 : 0 ≤ Real.log A := by linarith
  have h1 := B_le_two_log hαβ0 hαβ1 hu
  have h2 : Real.log (Real.log A) ≤ (Real.log A) ^ θ / θ := Real.log_le_rpow_div hu0 hθ0
  have h3 : 1 ≤ (Real.log A) ^ θ := rpow_ge_one hu hθ0.le
  have h4 : (nB α β A : ℝ) + 1 ≤ (2 / θ + 1) * (Real.log A) ^ θ := by
    have : (nB α β A : ℝ) ≤ 2 / θ * (Real.log A) ^ θ := by
      calc (nB α β A : ℝ) ≤ 2 * Real.log (Real.log A) := h1
        _ ≤ 2 * ((Real.log A) ^ θ / θ) := by linarith
        _ = 2 / θ * (Real.log A) ^ θ := by ring
    nlinarith
  have h5 : ((nB α β A : ℝ) + 1) ^ (3 * k) ≤ ((2 / θ + 1) * (Real.log A) ^ θ) ^ (3 * k) :=
    pow_le_pow_left₀ (by positivity) h4 _
  have e : ((Real.log A) ^ θ) ^ (3 * k) = (Real.log A) ^ σ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0]
    congr 1; rw [hθ]; push_cast; field_simp
  rw [mul_pow, e] at h5
  calc (3 * (k : ℝ) + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)
      ≤ (3 * (k : ℝ) + 1) * ((2 / θ + 1) ^ (3 * k) * (Real.log A) ^ σ) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

end CotaDoVazamento

#print axioms CotaDoVazamento.nivel_TI
#print axioms CotaDoVazamento.nivel_BV
#print axioms CotaDoVazamento.atom_NH_fino
