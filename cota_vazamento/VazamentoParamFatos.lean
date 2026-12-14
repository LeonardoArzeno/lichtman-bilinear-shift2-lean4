/-
# Os parâmetros do bloco e as suas propriedades   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

DEFINIÇÕES (u = ln A)
  W0f A = ⌊exp(u/50)⌋,  t0f = log₂ W₀,  t1f = log₂(2A/W₀),  Pf A = ⌊u^{10}⌋,  Rf κ A = ⌊u^κ⌋,
  Pmaxf β A = exp(u^β),  Plowf α A = exp(u^α),  jmaxf β k A = ⌈2k·u^β⌉.

O QUE ESTÁ PROVADO
  Desigualdades elementares sobre esses parâmetros, sob hipóteses numéricas sobre u
  (todas verdadeiras para A grande; ver VazamentoParametros.lean, G1–G4).
-/
import VazamentoParametros
import Mathlib.Tactic

open Filter Topology MostradoresEHLonga

namespace CotaDoVazamento

noncomputable def W0f (A : ℕ) : ℕ := ⌊Real.exp (Real.log A / 50)⌋₊
noncomputable def t0f (A : ℕ) : ℕ := Nat.log 2 (W0f A)
noncomputable def t1f (A : ℕ) : ℕ := Nat.log 2 (2 * A / W0f A)
noncomputable def Pf (A : ℕ) : ℕ := ⌊(Real.log A) ^ 10⌋₊
noncomputable def Rf (κ : ℝ) (A : ℕ) : ℕ := ⌊(Real.log A) ^ κ⌋₊
noncomputable def Pmaxf (β : ℝ) (A : ℕ) : ℝ := Real.exp ((Real.log A) ^ β)
noncomputable def Plowf (α : ℝ) (A : ℕ) : ℝ := Real.exp ((Real.log A) ^ α)
noncomputable def jmaxf (β : ℝ) (k : ℕ) (A : ℕ) : ℤ := ((⌈2 * (k : ℝ) * (Real.log A) ^ β⌉₊ : ℕ) : ℤ)

theorem um_le_A {A : ℕ} (hu : 1 ≤ Real.log A) : 1 ≤ A := by
  by_contra h
  push Not at h
  interval_cases A
  norm_num at hu

theorem A_exp {A : ℕ} (hu : 1 ≤ Real.log A) : (A : ℝ) = Real.exp (Real.log A) :=
  (Real.exp_log (by exact_mod_cast um_le_A hu)).symm

theorem rpow_le_rpow_exp {u a b : ℝ} (hu : 1 ≤ u) (hab : a ≤ b) : u ^ a ≤ u ^ b :=
  Real.rpow_le_rpow_of_exponent_le hu hab

theorem rpow_ge_one {u a : ℝ} (hu : 1 ≤ u) (ha : 0 ≤ a) : 1 ≤ u ^ a :=
  Real.one_le_rpow hu ha

/-! ## W₀ e t₀, t₁ -/

theorem W0_le (A : ℕ) : (W0f A : ℝ) ≤ Real.exp (Real.log A / 50) :=
  Nat.floor_le (Real.exp_pos _).le

theorem W0_ge {A : ℕ} (h : 2 ≤ Real.exp (Real.log A / 50)) :
    Real.exp (Real.log A / 50) / 2 ≤ W0f A := by
  have := Nat.lt_floor_add_one (Real.exp (Real.log A / 50))
  unfold W0f; linarith

theorem W0_pos {A : ℕ} (h : 2 ≤ Real.exp (Real.log A / 50)) : 1 ≤ W0f A := by
  have h1 := W0_ge h
  have : (1 : ℝ) ≤ W0f A := by linarith
  exact_mod_cast this

theorem W0_sq {A : ℕ} (hu : 1 ≤ Real.log A) : W0f A ^ 2 ≤ 2 * A := by
  have h1 := W0_le A
  have h2 : (W0f A : ℝ) ^ 2 ≤ (A : ℝ) := by
    calc (W0f A : ℝ) ^ 2 ≤ Real.exp (Real.log A / 50) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = Real.exp (Real.log A / 25) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (Real.log A) := Real.exp_le_exp.mpr (by linarith)
      _ = A := (A_exp hu).symm
  have : (W0f A : ℝ) ^ 2 ≤ 2 * A := by
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    linarith
  exact_mod_cast this

theorem log_W0_le {A : ℕ} (h : 2 ≤ Real.exp (Real.log A / 50)) :
    Real.log (W0f A) ≤ Real.log A / 50 := by
  have h1 : (0 : ℝ) < W0f A := by have := W0_pos h; exact_mod_cast this
  calc Real.log (W0f A) ≤ Real.log (Real.exp (Real.log A / 50)) := Real.log_le_log h1 (W0_le A)
    _ = Real.log A / 50 := Real.log_exp _

theorem t0_spec {A : ℕ} (hW : 1 ≤ W0f A) : 2 ^ t0f A ≤ W0f A ∧ W0f A < 2 ^ (t0f A + 1) :=
  ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩

theorem divW_pos {A : ℕ} (hu : 1 ≤ Real.log A) (hW : 1 ≤ W0f A) : 1 ≤ 2 * A / W0f A := by
  have h1 := W0_sq hu
  have h2 : W0f A ≤ 2 * A := by nlinarith
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

theorem t1_spec {A : ℕ} (hu : 1 ≤ Real.log A) (hW : 1 ≤ W0f A) :
    2 ^ t1f A ≤ 2 * A / W0f A ∧ 2 * A / W0f A < 2 ^ (t1f A + 1) :=
  ⟨Nat.pow_log_le_self 2 (by have := divW_pos hu hW; omega),
    Nat.lt_pow_succ_log_self (by norm_num) _⟩

theorem t0_le_t1 {A : ℕ} (hu : 1 ≤ Real.log A) (hW : 1 ≤ W0f A) : t0f A ≤ t1f A := by
  unfold t0f t1f
  apply Nat.log_mono_right
  have h1 := W0_sq hu
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)

theorem two_pow_t0_ge {A : ℕ} (h : 2 ≤ Real.exp (Real.log A / 50)) :
    Real.exp (Real.log A / 50) / 4 ≤ (2 : ℝ) ^ t0f A := by
  have hW := W0_pos h
  have h1 := (t0_spec hW).2
  have h2 : (W0f A : ℝ) < (2 : ℝ) ^ (t0f A + 1) := by exact_mod_cast h1
  have h3 := W0_ge h
  rw [pow_succ] at h2
  linarith

theorem two_pow_t1_le {A : ℕ} (hu : 1 ≤ Real.log A) (h : 2 ≤ Real.exp (Real.log A / 50)) :
    (2 : ℝ) ^ (t1f A + 1) ≤ 8 * Real.exp (49 / 50 * Real.log A) := by
  have hW := W0_pos h
  have h1 := (t1_spec hu hW).1
  have h2 : ((2 : ℝ) ^ t1f A) ≤ ((2 * A / W0f A : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : ((2 * A / W0f A : ℕ) : ℝ) ≤ (2 * A : ℝ) / W0f A := by
    have := Nat.cast_div_le (m := 2 * A) (n := W0f A) (α := ℝ)
    push_cast at this; exact this
  have hW0 : (0 : ℝ) < W0f A := by exact_mod_cast hW
  have h4 : (2 * A : ℝ) / W0f A ≤ 4 * Real.exp (49 / 50 * Real.log A) := by
    rw [div_le_iff₀ hW0]
    have h5 := W0_ge h
    have hA := A_exp hu
    have e : Real.exp (Real.log A) = Real.exp (49 / 50 * Real.log A) * Real.exp (Real.log A / 50) := by
      rw [← Real.exp_add]; ring_nf
    have hE := Real.exp_pos (49 / 50 * Real.log A)
    nlinarith
  rw [pow_succ]
  linarith

theorem nT_le {A : ℕ} (hu : 2 ≤ Real.log A) (h : 2 ≤ Real.exp (Real.log A / 50)) :
    (((t1f A + 1 - t0f A : ℕ) : ℝ)) ≤ 3 * Real.log A := by
  have hu1 : 1 ≤ Real.log A := by linarith
  have hW := W0_pos h
  have h1 := (t1_spec hu1 hW).1
  have h2 : 2 * A / W0f A ≤ 2 * A := Nat.div_le_self _ _
  have h3 : ((2 : ℝ) ^ t1f A) ≤ 2 * A := by exact_mod_cast h1.trans h2
  have hA0 : (0 : ℝ) < A := by have := um_le_A hu1; exact_mod_cast this
  have h4 : (t1f A : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log A := by
    have := Real.log_le_log (by positivity) h3
    rw [Real.log_pow, Real.log_mul (by norm_num) hA0.ne'] at this
    exact this
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 1 := log_dois_lt_um
  have h5 : (t1f A : ℝ) ≤ 1 + 2 * Real.log A := by
    by_contra hc
    push Not at hc
    have : (1 + 2 * Real.log A) * Real.log 2 < (t1f A : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_right hc (by linarith)
    nlinarith
  have h6 : (((t1f A + 1 - t0f A : ℕ) : ℝ)) ≤ (t1f A : ℝ) + 1 := by
    have : t1f A + 1 - t0f A ≤ t1f A + 1 := Nat.sub_le _ _
    exact_mod_cast this
  linarith

/-! ## P -/

theorem P_le (A : ℕ) (hu : 0 ≤ Real.log A) : (Pf A : ℝ) ≤ (Real.log A) ^ 10 :=
  Nat.floor_le (by positivity)

theorem P_ge {A : ℕ} (hu : 2 ≤ Real.log A) : (Real.log A) ^ 10 / 2 ≤ (Pf A : ℝ) := by
  have h1 := Nat.lt_floor_add_one ((Real.log A) ^ 10)
  have h2 : (2 : ℝ) ≤ (Real.log A) ^ 10 := by
    calc (2 : ℝ) ≤ Real.log A := hu
      _ ≤ (Real.log A) ^ 10 := by
          have : 1 ≤ Real.log A := by linarith
          exact le_self_pow₀ this (by norm_num)
  unfold Pf; linarith

theorem P_pos {A : ℕ} (hu : 2 ≤ Real.log A) : 1 ≤ Pf A := by
  have h1 := P_ge hu
  have h2 : (2 : ℝ) ≤ (Real.log A) ^ 10 := by
    calc (2 : ℝ) ≤ Real.log A := hu
      _ ≤ (Real.log A) ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  have : (1 : ℝ) ≤ Pf A := by linarith
  exact_mod_cast this

theorem P_le_t0 {A : ℕ} (hu : 0 ≤ Real.log A) (h : 2 ≤ Real.exp (Real.log A / 50))
    (h10 : 4 * (Real.log A) ^ 10 ≤ Real.exp (Real.log A / 50)) : Pf A ≤ 2 ^ t0f A := by
  have h1 := P_le A hu
  have h2 := two_pow_t0_ge h
  have : (Pf A : ℝ) ≤ (2 : ℝ) ^ t0f A := by linarith
  exact_mod_cast this

/-! ## δ = 1/100 -/

theorem rpow_cent {A : ℕ} (hu : 1 ≤ Real.log A) :
    (A : ℝ) ^ ((1 : ℝ) / 100) = Real.exp (Real.log A / 100) := by
  rw [Real.rpow_def_of_pos (by have := um_le_A hu; exact_mod_cast this)]; ring_nf

theorem delta_M {A : ℕ} (hu : 1000 ≤ Real.log A) :
    (A : ℝ) ^ ((1 : ℝ) / 100) ≤ 2 ^ t0f A := by
  have hu1 : 1 ≤ Real.log A := by linarith
  have he : (8 : ℝ) ≤ Real.exp (Real.log A / 100) := by
    have := Real.add_one_le_exp (Real.log A / 100); linarith
  have e2 : Real.exp (Real.log A / 50)
      = Real.exp (Real.log A / 100) * Real.exp (Real.log A / 100) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 2 ≤ Real.exp (Real.log A / 50) := by rw [e2]; nlinarith
  have h4 := two_pow_t0_ge h2
  rw [rpow_cent hu1]
  rw [e2] at h4
  nlinarith

theorem delta_N {A : ℕ} (hu : 1000 ≤ Real.log A) :
    (A : ℝ) ^ ((1 : ℝ) / 100) ≤ (A : ℝ) / 2 ^ (t1f A + 1) := by
  have hu1 : 1 ≤ Real.log A := by linarith
  have he : (8 : ℝ) ≤ Real.exp (Real.log A / 100) := by
    have := Real.add_one_le_exp (Real.log A / 100); linarith
  have e2 : Real.exp (Real.log A / 50)
      = Real.exp (Real.log A / 100) * Real.exp (Real.log A / 100) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 2 ≤ Real.exp (Real.log A / 50) := by rw [e2]; nlinarith
  have h4 := two_pow_t1_le hu1 h2
  have hA := A_exp hu1
  have hpos : (0 : ℝ) < 2 ^ (t1f A + 1) := by positivity
  rw [rpow_cent hu1, le_div_iff₀ hpos]
  set u := Real.log (A : ℝ) with hudef
  rw [hA]
  have e3 : Real.exp u = Real.exp (49 / 50 * u) * (Real.exp (u / 100) * Real.exp (u / 100)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hE := Real.exp_pos (49 / 50 * u)
  have hE2 := Real.exp_pos (u / 100)
  rw [e3]
  calc Real.exp (u / 100) * 2 ^ (t1f A + 1)
      ≤ Real.exp (u / 100) * (8 * Real.exp (49 / 50 * u)) :=
        mul_le_mul_of_nonneg_left h4 hE2.le
    _ ≤ Real.exp (u / 100) * (Real.exp (u / 100) * Real.exp (49 / 50 * u)) := by
        apply mul_le_mul_of_nonneg_left _ hE2.le
        exact mul_le_mul_of_nonneg_right he hE.le
    _ = Real.exp (49 / 50 * u) * (Real.exp (u / 100) * Real.exp (u / 100)) := by ring

/-! ## z -/

theorem zz_eq (ζ : ℝ) (A : ℕ) : zz ζ A = Real.exp ((Real.log A) ^ ζ) := rfl

theorem z_ge_two {ζ : ℝ} {A : ℕ} (hu : 1 ≤ Real.log A) (hζ : 0 ≤ ζ) : 2 ≤ zz ζ A := by
  rw [zz_eq]
  have h1 := rpow_ge_one hu hζ
  have h2 : Real.exp 1 ≤ Real.exp ((Real.log A) ^ ζ) := Real.exp_le_exp.mpr h1
  linarith [dois_lt_exp_um]

theorem z_le_A {ζ : ℝ} {A : ℕ} (hu : 1 ≤ Real.log A) (hζ : ζ ≤ 1) : zz ζ A ≤ A := by
  rw [zz_eq]
  calc Real.exp ((Real.log A) ^ ζ) ≤ Real.exp (Real.log A) := by
        apply Real.exp_le_exp.mpr
        calc (Real.log A) ^ ζ ≤ (Real.log A) ^ (1 : ℝ) := rpow_le_rpow_exp hu hζ
          _ = Real.log A := Real.rpow_one _
    _ = A := (A_exp hu).symm

end CotaDoVazamento

#print axioms CotaDoVazamento.two_pow_t1_le
#print axioms CotaDoVazamento.nT_le
#print axioms CotaDoVazamento.delta_M
#print axioms CotaDoVazamento.delta_N
#print axioms CotaDoVazamento.P_le_t0
