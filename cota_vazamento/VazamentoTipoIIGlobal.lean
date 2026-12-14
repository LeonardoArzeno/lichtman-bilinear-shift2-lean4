/-
# Tipo II do vazamento num bloco (A, 2A], para um padrão típico   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".
  Monta, para um padrão típico H, a soma de tipo II da identidade de Vaughan contra o vazamento:
      TII = Σ_{A < n ≤ 2A} (b * (Λ_> * R_z))(n) · gV h (n + 2) · ψ_H(n + 2),
  e dá uma cota explícita a partir da hipótese bilinear (VazamentoBilinear.lean).

DEFINIÇÕES
  Bc z W = (Λ restrito a n > W, áspero) * R_z ;  tauY Y v = #{k | v : k < Y}.

O QUE ESTÁ PROVADO (as hipóteses estão no enunciado de cada teorema)
  * `Bc_le_log`, `Bc_zero` : 0 ≤ Bc(r) ≤ ln r, e Bc(r) = 0 para r ≤ W.
  * `soma_tauY_ap` : Σ_{r ∈ (lo, hi]} τ_Y(m·r + 2) ≤ 2(hi − lo)(1 + ln⌊Y⌋) + 2⌊Y⌋.
  * `sobra_peca`   : a sobra de uma peça (a, a'] da subdivisão.
  * `ruim_tau_le`  : [v tem p² ativo]·τ_Y(v) ≤ Σ_{p ativo} Σ_{k < Y} [p²k | v].
  * `ruins_le`     : a soma dos termos com p² ativo.
  * `peca_bilinear`: o núcleo de uma peça, pela caixa bilinear, em duas caixas diádicas.
  * `tipoII_padrao`: |TII| ≤ caixas + sobras + ruins, explícito.
-/
import VazamentoTipoII
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "μ" => ArithmeticFunction.moebius
local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## 1. Os coeficientes de tipo II -/

/-- `(Λ_> * R_z)`: o coeficiente da variável longa no tipo II. -/
noncomputable def Bc (z W : ℝ) : ArithmeticFunction ℝ := LamGt z W * Rz z

theorem bV_apply (z W : ℝ) (m : ℕ) : bV z W m = if W < (m : ℝ) then nuZ z m else 0 := rfl

theorem abs_bV_le (z W : ℝ) (m : ℕ) : |bV z W m| ≤ 1 := by
  rw [bV_apply]
  split_ifs
  · exact abs_nuZ_le z m
  · simp

theorem LamGt_apply (z W : ℝ) (d : ℕ) :
    LamGt z W d = if W < (d : ℝ) then Λ d * Rz z d else 0 := by
  show (if W < (d : ℝ) then LamZ z d else 0) = _
  rw [LamZ_apply]

theorem LamGt_nonneg (z W : ℝ) (d : ℕ) : 0 ≤ LamGt z W d := by
  rw [LamGt_apply]
  split_ifs
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Rz_nonneg z d)
  · exact le_rfl

theorem LamGt_le (z W : ℝ) (d : ℕ) : LamGt z W d ≤ Λ d := by
  rw [LamGt_apply]
  split_ifs
  · calc Λ d * Rz z d ≤ Λ d * 1 :=
          mul_le_mul_of_nonneg_left (Rz_le_one z d) ArithmeticFunction.vonMangoldt_nonneg
      _ = Λ d := mul_one _
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem Bc_nonneg (z W : ℝ) (r : ℕ) : 0 ≤ Bc z W r := by
  unfold Bc
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (LamGt_nonneg z W _) (Rz_nonneg z _)

theorem Bc_le_log (z W : ℝ) (r : ℕ) : Bc z W r ≤ Real.log r := by
  unfold Bc
  rw [ArithmeticFunction.mul_apply]
  calc ∑ x ∈ r.divisorsAntidiagonal, LamGt z W x.1 * Rz z x.2
      ≤ ∑ x ∈ r.divisorsAntidiagonal, Λ x.1 := by
        refine Finset.sum_le_sum fun x _ => ?_
        calc LamGt z W x.1 * Rz z x.2 ≤ Λ x.1 * 1 :=
              mul_le_mul (LamGt_le z W x.1) (Rz_le_one z x.2) (Rz_nonneg z x.2)
                ArithmeticFunction.vonMangoldt_nonneg
          _ = Λ x.1 := mul_one _
    _ = ∑ d ∈ r.divisors, Λ d := Nat.sum_divisorsAntidiagonal (fun a _ => Λ a)
    _ = Real.log r := ArithmeticFunction.vonMangoldt_sum

theorem Bc_zero (z W : ℝ) {r : ℕ} (hr : (r : ℝ) ≤ W) : Bc z W r = 0 := by
  unfold Bc
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx1 : x.1 ≤ r := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hx)
  have : ¬ W < (x.1 : ℝ) := by
    have : (x.1 : ℝ) ≤ r := by exact_mod_cast hx1
    linarith
  rw [LamGt_apply, ite_eq_right this, zero_mul]

/-! ## 2. Divisores pequenos em progressão -/

/-- `τ_Y(v) = #{k | v : k < Y}`. -/
noncomputable def tauY (Y : ℝ) (v : ℕ) : ℝ := ((v.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℝ)

theorem tauY_nonneg (Y : ℝ) (v : ℕ) : 0 ≤ tauY Y v := Nat.cast_nonneg _

theorem tauY_le (Y : ℝ) (v : ℕ) :
    tauY Y v ≤ ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if k ∣ v then (1 : ℝ) else 0) := by
  unfold tauY
  rcases Nat.eq_zero_or_pos v with hv | hv
  · rw [hv]; simp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  have hk1 := Nat.mem_divisors.mp hk.1
  refine ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hk1.1 hv, Nat.le_floor hk.2.le⟩, hk1.1⟩

theorem soma_tauY_ap (Y : ℝ) (m lo hi : ℕ) :
    ∑ r ∈ Finset.Ioc lo hi, tauY Y (m * r + 2)
      ≤ 2 * ((hi - lo : ℕ) : ℝ) * (1 + Real.log ⌊Y⌋₊) + 2 * ⌊Y⌋₊ := by
  calc ∑ r ∈ Finset.Ioc lo hi, tauY Y (m * r + 2)
      ≤ ∑ r ∈ Finset.Ioc lo hi, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
          (if k ∣ m * r + 2 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun r _ => tauY_le Y _
    _ = ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (((Finset.Ioc lo hi).filter
          (fun r => k ∣ m * r + 2)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (2 * ((hi - lo : ℕ) : ℝ) / k + 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact card_dvd_mul_add_two_le lo hi k m (Finset.mem_Icc.mp hk).1
    _ = 2 * ((hi - lo : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (k : ℝ)) + 2 * ⌊Y⌋₊ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          ring
        · simp; ring
    _ ≤ 2 * ((hi - lo : ℕ) : ℝ) * (1 + Real.log ⌊Y⌋₊) + 2 * ⌊Y⌋₊ := by
        have := harm_le ⌊Y⌋₊
        have h0 : (0 : ℝ) ≤ 2 * ((hi - lo : ℕ) : ℝ) := by positivity
        nlinarith

/-- `A/a − A/a' ≤ A(a' − a)/(a a') + 1` (divisões inteiras). -/
theorem div_sub_div_le (A a a' : ℕ) (ha : 1 ≤ a) (haa : a ≤ a') :
    ((A / a - A / a' : ℕ) : ℝ) ≤ (A : ℝ) * (a' - a) / (a * a') + 1 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have ha'0 : (0 : ℝ) < a' := by exact_mod_cast (show 0 < a' by omega)
  have hle : A / a' ≤ A / a := Nat.div_le_div_left haa (by omega)
  rw [Nat.cast_sub hle]
  have e1 : ((A / a : ℕ) : ℝ) ≤ (A : ℝ) / a := Nat.cast_div_le
  have e2 : (A : ℝ) / a' - 1 ≤ ((A / a' : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := A) (show 0 < a' by omega)
    rw [div_sub_one ha'0.ne', div_le_iff₀ ha'0]
    have : (A : ℝ) < (A / a' : ℕ) * a' + a' := by exact_mod_cast this
    linarith
  have e3 : (A : ℝ) / a - A / a' = (A : ℝ) * (a' - a) / (a * a') := by
    field_simp
  linarith

/-! ## 3. A sobra de uma peça -/

theorem sobra_peca (z : ℝ) (W₀ : ℕ) {Y Hm : ℝ} (hHm : 0 ≤ Hm) {A a a' : ℕ} (ha : 1 ≤ a)
    (haa : a ≤ a') :
    ∑ m ∈ Finset.Ioc a a',
        (∑ r ∈ Finset.Ioc (A / a') (A / a), |bV z W₀ m| * Bc z W₀ r * Hm * tauY Y (m * r + 2)
          + ∑ r ∈ Finset.Ioc (2 * A / a') (2 * A / a),
              |bV z W₀ m| * Bc z W₀ r * Hm * tauY Y (m * r + 2))
      ≤ ((a' - a : ℕ) : ℝ) * (Real.log (2 * A) * Hm *
          (2 * (3 * (A : ℝ) * (a' - a) / (a * a') + 2) * (1 + Real.log ⌊Y⌋₊) + 4 * ⌊Y⌋₊)) := by
  have hlog : ∀ r ∈ Finset.Ioc (A / a') (2 * A / a), Bc z W₀ r ≤ Real.log (2 * A) := by
    intro r hr
    have hr' := Finset.mem_Ioc.mp hr
    have h1 : r ≤ 2 * A := hr'.2.trans (Nat.div_le_self _ _)
    have h0 : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hr'.1
    calc Bc z W₀ r ≤ Real.log r := Bc_le_log z W₀ r
      _ ≤ Real.log (2 * A) := by
          apply Real.log_le_log (by exact_mod_cast h0)
          exact_mod_cast h1
  have hL0 : 0 ≤ Real.log (2 * (A : ℝ)) := by
    rcases Nat.eq_zero_or_pos A with h | h
    · rw [h]; simp
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ A := by exact_mod_cast h
      linarith
  have hterm : ∀ m ∈ Finset.Ioc a a', ∀ lo hi : ℕ, lo ≥ A / a' → hi ≤ 2 * A / a →
      ∑ r ∈ Finset.Ioc lo hi, |bV z W₀ m| * Bc z W₀ r * Hm * tauY Y (m * r + 2)
        ≤ Real.log (2 * A) * Hm * ∑ r ∈ Finset.Ioc lo hi, tauY Y (m * r + 2) := by
    intro m _ lo hi hlo hhi
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' := Finset.mem_Ioc.mp hr
    have hrr : r ∈ Finset.Ioc (A / a') (2 * A / a) :=
      Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hlo hr'.1, hr'.2.trans hhi⟩
    have hb := abs_bV_le z W₀ m
    have hc := hlog r hrr
    have hc0 := Bc_nonneg z W₀ r
    have ht := tauY_nonneg Y (m * r + 2)
    calc |bV z W₀ m| * Bc z W₀ r * Hm * tauY Y (m * r + 2)
        ≤ 1 * Real.log (2 * A) * Hm * tauY Y (m * r + 2) := by
          apply mul_le_mul_of_nonneg_right _ ht
          apply mul_le_mul_of_nonneg_right _ hHm
          exact mul_le_mul hb hc hc0 zero_le_one
      _ = Real.log (2 * A) * Hm * tauY Y (m * r + 2) := by ring
  have hAa : A / a' ≤ A / a := Nat.div_le_div_left haa (by omega)
  have h2Aa : 2 * A / a' ≤ 2 * A / a := Nat.div_le_div_left haa (by omega)
  have hAa2 : A / a ≤ 2 * A / a := Nat.div_le_div_right (by omega)
  have hA'2 : A / a' ≤ 2 * A / a' := Nat.div_le_div_right (by omega)
  have hd1 := div_sub_div_le A a a' ha haa
  have hd2 := div_sub_div_le (2 * A) a a' ha haa
  have hlen : ((A / a - A / a' : ℕ) : ℝ) + ((2 * A / a - 2 * A / a' : ℕ) : ℝ)
      ≤ 3 * (A : ℝ) * (a' - a) / (a * a') + 2 := by
    push_cast at hd2
    have : (2 * (A : ℝ)) * (a' - a) / (a * a') = 2 * ((A : ℝ) * (a' - a) / (a * a')) := by ring
    have e : 3 * (A : ℝ) * (a' - a) / (a * a') = 3 * ((A : ℝ) * (a' - a) / (a * a')) := by ring
    linarith
  have hY0 : (0 : ℝ) ≤ 1 + Real.log ⌊Y⌋₊ := by have := log_nonneg_nat ⌊Y⌋₊; linarith
  calc ∑ m ∈ Finset.Ioc a a',
        (∑ r ∈ Finset.Ioc (A / a') (A / a), |bV z W₀ m| * Bc z W₀ r * Hm * tauY Y (m * r + 2)
          + ∑ r ∈ Finset.Ioc (2 * A / a') (2 * A / a),
              |bV z W₀ m| * Bc z W₀ r * Hm * tauY Y (m * r + 2))
      ≤ ∑ m ∈ Finset.Ioc a a', Real.log (2 * A) * Hm *
          (2 * (3 * (A : ℝ) * (a' - a) / (a * a') + 2) * (1 + Real.log ⌊Y⌋₊) + 4 * ⌊Y⌋₊) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have t1 := hterm m hm (A / a') (A / a) le_rfl hAa2
        have t2 := hterm m hm (2 * A / a') (2 * A / a) hA'2 le_rfl
        have s1 := soma_tauY_ap Y m (A / a') (A / a)
        have s2 := soma_tauY_ap Y m (2 * A / a') (2 * A / a)
        have hLH : 0 ≤ Real.log (2 * A) * Hm := mul_nonneg hL0 hHm
        calc _ ≤ Real.log (2 * A) * Hm * ∑ r ∈ Finset.Ioc (A / a') (A / a), tauY Y (m * r + 2)
              + Real.log (2 * A) * Hm * ∑ r ∈ Finset.Ioc (2 * A / a') (2 * A / a),
                  tauY Y (m * r + 2) := add_le_add t1 t2
          _ ≤ Real.log (2 * A) * Hm *
                ((2 * ((A / a - A / a' : ℕ) : ℝ) * (1 + Real.log ⌊Y⌋₊) + 2 * ⌊Y⌋₊)
                  + (2 * ((2 * A / a - 2 * A / a' : ℕ) : ℝ) * (1 + Real.log ⌊Y⌋₊) + 2 * ⌊Y⌋₊)) := by
              rw [mul_add]
              exact add_le_add (mul_le_mul_of_nonneg_left s1 hLH) (mul_le_mul_of_nonneg_left s2 hLH)
          _ ≤ Real.log (2 * A) * Hm *
                (2 * (3 * (A : ℝ) * (a' - a) / (a * a') + 2) * (1 + Real.log ⌊Y⌋₊) + 4 * ⌊Y⌋₊) := by
              apply mul_le_mul_of_nonneg_left _ hLH
              nlinarith
    _ = ((a' - a : ℕ) : ℝ) * (Real.log (2 * A) * Hm *
          (2 * (3 * (A : ℝ) * (a' - a) / (a * a') + 2) * (1 + Real.log ⌊Y⌋₊) + 4 * ⌊Y⌋₊)) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]

/-! ## 4. Os termos com quadrado ativo -/

/-- O conjunto dos primos ativos. -/
noncomputable def ativos (α x : ℝ) (J : Finset ℕ) : Finset ℕ := J.biUnion (Pint α x)

theorem ruim_tau_le {α x : ℝ} {J : Finset ℕ} {Y : ℝ}
    (hJY : ∀ j ∈ J, ∀ p ∈ Pint α x j, Y ≤ p) (v : ℕ) (hv : v ≠ 0) :
    (if ruim α x J v then tauY Y v else 0)
      ≤ ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
          (if (k : ℝ) < Y ∧ p ^ 2 * k ∣ v then (1 : ℝ) else 0) := by
  have hnn : ∀ p ∈ ativos α x J, 0 ≤ ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
      (if (k : ℝ) < Y ∧ p ^ 2 * k ∣ v then (1 : ℝ) else 0) :=
    fun p _ => Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  by_cases hr : ruim α x J v
  · rw [ite_eq_left hr]
    obtain ⟨j, hj, p, hp, hpv⟩ := hr
    have hpA : p ∈ ativos α x J := Finset.mem_biUnion.mpr ⟨j, hj, hp⟩
    have hpY := hJY j hj p hp
    have hpp := prime_of_mem_Pint hp
    calc tauY Y v
        = ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if (k : ℝ) < Y ∧ k ∣ v then (1 : ℝ) else 0) := by
          unfold tauY
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext k
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hk, _⟩, hkY⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hv), Nat.le_floor hkY.le⟩, hkY, hk⟩
          · rintro ⟨_, hkY, hk⟩; exact ⟨⟨hk, hv⟩, hkY⟩
      _ = ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if (k : ℝ) < Y ∧ p ^ 2 * k ∣ v then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          by_cases hkY : (k : ℝ) < Y
          · have hcop : Nat.Coprime (p ^ 2) k := by
              apply Nat.Coprime.pow_left
              apply (Nat.Prime.coprime_iff_not_dvd hpp).mpr
              intro hd
              have hk1 := (Finset.mem_Icc.mp hk).1
              have := Nat.le_of_dvd (by omega) hd
              have : (p : ℝ) ≤ k := by exact_mod_cast this
              linarith
            have : k ∣ v ↔ p ^ 2 * k ∣ v :=
              ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd hpv h, fun h => (dvd_mul_left k _).trans h⟩
            simp only [hkY, true_and, this]
          · simp [hkY]
      _ ≤ _ := Finset.single_le_sum hnn hpA
  · rw [ite_eq_right hr]
    exact Finset.sum_nonneg hnn

theorem ruins_le (z : ℝ) (W₀ : ℕ) {α x Y Hm : ℝ} (hHm : 0 ≤ Hm) {J : Finset ℕ}
    (hJY : ∀ j ∈ J, ∀ p ∈ Pint α x j, Y ≤ p) (A : ℕ) :
    ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
      (if A < m * r ∧ m * r ≤ 2 * A then
        |bV z W₀ m| * Bc z W₀ r *
          (if ruim α x J (m * r + 2) then 2 * Hm * tauY Y (m * r + 2) else 0)
       else 0)
    ≤ 2 * Hm * Real.log (2 * A) * ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
        (2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), (2 * ((A : ℝ) / u + 1) / (p ^ 2 * k : ℕ) + 2)) := by
  have hpos : ∀ (c : Prop) [Decidable c], (0 : ℝ) ≤ (if c then (1 : ℝ) else 0) := by
    intro c _; split_ifs <;> norm_num
  have hL0 : 0 ≤ Real.log (2 * (A : ℝ)) := by
    rcases Nat.eq_zero_or_pos A with h | h
    · rw [h]; simp
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ A := by exact_mod_cast h
      linarith
  have hc : 0 ≤ 2 * Hm * Real.log (2 * A) := by positivity
  -- termo a termo
  have hterm : ∀ m ∈ Finset.Icc 1 (2 * A), ∀ r ∈ Finset.Icc 1 (2 * A),
      (if A < m * r ∧ m * r ≤ 2 * A then
        |bV z W₀ m| * Bc z W₀ r *
          (if ruim α x J (m * r + 2) then 2 * Hm * tauY Y (m * r + 2) else 0) else 0)
      ≤ 2 * Hm * Real.log (2 * A) * ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
          (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0) := by
    intro m _ r hr
    have hS0 : 0 ≤ ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
        (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun k _ => hpos _
    by_cases hin : A < m * r ∧ m * r ≤ 2 * A
    · rw [ite_eq_left hin]
      have hr1 := Finset.mem_Icc.mp hr
      have hBc : Bc z W₀ r ≤ Real.log (2 * A) := by
        calc Bc z W₀ r ≤ Real.log r := Bc_le_log z W₀ r
          _ ≤ Real.log (2 * A) := by
              apply Real.log_le_log (by exact_mod_cast (show 0 < r by omega))
              exact_mod_cast hr1.2
      have hbB : |bV z W₀ m| * Bc z W₀ r ≤ Real.log (2 * A) := by
        calc |bV z W₀ m| * Bc z W₀ r ≤ 1 * Real.log (2 * A) :=
              mul_le_mul (abs_bV_le z W₀ m) hBc (Bc_nonneg z W₀ r) zero_le_one
          _ = Real.log (2 * A) := one_mul _
      have hR : (if ruim α x J (m * r + 2) then 2 * Hm * tauY Y (m * r + 2) else 0)
          = 2 * Hm * (if ruim α x J (m * r + 2) then tauY Y (m * r + 2) else 0) := by
        split_ifs <;> ring
      have hrt := ruim_tau_le hJY (m * r + 2) (by omega)
      have hsub : ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
            (if (k : ℝ) < Y ∧ p ^ 2 * k ∣ m * r + 2 then (1 : ℝ) else 0)
          ≤ ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
            (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ => ?_
        by_cases h1 : (k : ℝ) < Y ∧ p ^ 2 * k ∣ m * r + 2
        · rw [ite_eq_left h1, ite_eq_left ⟨hin.1, hin.2, h1.2⟩]
        · rw [ite_eq_right h1]; exact hpos _
      have hτ0 : 0 ≤ (if ruim α x J (m * r + 2) then tauY Y (m * r + 2) else 0) := by
        split_ifs
        · exact tauY_nonneg _ _
        · exact le_rfl
      rw [hR]
      calc |bV z W₀ m| * Bc z W₀ r *
            (2 * Hm * (if ruim α x J (m * r + 2) then tauY Y (m * r + 2) else 0))
          ≤ Real.log (2 * A) * (2 * Hm * ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
              (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0)) := by
            apply mul_le_mul hbB _ (by positivity) hL0
            exact mul_le_mul_of_nonneg_left (hrt.trans hsub) (by positivity)
        _ = 2 * Hm * Real.log (2 * A) * ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
              (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0) := by ring
    · rw [ite_eq_right hin]
      exact mul_nonneg hc hS0
  calc _ ≤ ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
          2 * Hm * Real.log (2 * A) * ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
            (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr => hterm m hm r hr
    _ = 2 * Hm * Real.log (2 * A) * ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
          ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
            (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0) := by
        simp_rw [← Finset.mul_sum]
        congr 1
        calc ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
              ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
                (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0)
            = ∑ m ∈ Finset.Icc 1 (2 * A), ∑ p ∈ ativos α x J, ∑ r ∈ Finset.Icc 1 (2 * A),
                ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = ∑ p ∈ ativos α x J, ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
                ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0) :=
              Finset.sum_comm
          _ = ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ m ∈ Finset.Icc 1 (2 * A),
                ∑ r ∈ Finset.Icc 1 (2 * A), (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              calc ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
                    ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0)
                  = ∑ m ∈ Finset.Icc 1 (2 * A), ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
                    ∑ r ∈ Finset.Icc 1 (2 * A), (if condPar A (p ^ 2 * k) m r then (1 : ℝ) else 0) :=
                    Finset.sum_congr rfl fun m _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
    _ ≤ 2 * Hm * Real.log (2 * A) * ∑ p ∈ ativos α x J, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
          (2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), (2 * ((A : ℝ) / u + 1) / (p ^ 2 * k : ℕ) + 2)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk => ?_
        have hp0 : 0 < p := by
          obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
          exact (prime_of_mem_Pint hpj).pos
        have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
        exact conta_pares A (p ^ 2 * k) (by positivity)

/-- `(A : ℕ)/a < r` (divisão inteira) dá `A/a < r` em ℝ. -/
theorem lt_of_nat_div_lt {A a r : ℕ} (ha : 0 < a) (h : A / a < r) : (A : ℝ) / a < r := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  rw [div_lt_iff₀ ha0]
  have h1 : A < a * (A / a + 1) := Nat.lt_mul_div_succ A ha
  have h2 : a * (A / a + 1) ≤ a * r := Nat.mul_le_mul_left a h
  have : A < a * r := lt_of_lt_of_le h1 h2
  have : (A : ℝ) < a * r := by exact_mod_cast this
  linarith

/-! ## 5. O núcleo de uma peça -/

theorem peca_bilinear {α ζ : ℝ} {A : ℕ} (hA : 4 ≤ A) (W₀ : ℕ) {h : ℕ → ℝ} {Y Hm : ℝ}
    (hY : ∀ k : ℕ, Y ≤ k → h k = 0) (hH : ∀ k, |h k| ≤ Hm)
    {J : Finset ℕ} {phiM : ℕ → ℝ} (hphi1 : ∀ N, |phiM N| ≤ 1)
    {η : ℝ → ℝ} (hη : ParticaoUnidade η) (J₀ : Finset ℤ)
    (hJ₀ : ∀ f ∈ Afam α A J, ∀ j : ℤ, j ∉ J₀ → η ((aProd f : ℝ) / 2 ^ j) = 0)
    {K AH δ : ℝ} (hK : 0 ≤ K)
    (hbil : ∀ M N : ℝ, (A : ℝ) ^ δ ≤ M → (A : ℝ) ^ δ ≤ N → (A : ℝ) / 4 ≤ M * N →
      M * N ≤ 3 * A →
      ∀ u₁ v₁ u₂ v₂ : ℕ, (∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M) →
        (∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N) →
      ∀ b : ℕ → ℝ, (∀ n, |b n| ≤ (Real.log A) ^ (2 : ℝ)) →
      ∀ j : ℤ, ∑ q ∈ Finset.Icc 1 (⌊4 * M * N⌋₊ + 2),
          (SY α ζ A η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
          ≤ K * (M * N) * 2 ^ j * (Real.log A) ^ (-AH))
    {T a a' : ℕ} (hTa : 2 ^ T ≤ a) (haa : a ≤ a') (ha' : a' ≤ 2 ^ (T + 1))
    (hδM : (A : ℝ) ^ δ ≤ 2 ^ T) (hδN : (A : ℝ) ^ δ ≤ (A : ℝ) / 2 ^ (T + 1))
    (hlog2 : Real.log (2 * A) ≤ (Real.log A) ^ (2 : ℝ)) :
    |∑ m ∈ Finset.Ioc a a', ∑ r ∈ Finset.Ioc (A / a) (2 * A / a'),
        bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r * somaRamare α A h J phiM (m * r + 2)|
      ≤ 2 * ((J₀.card : ℝ) * Real.sqrt (5 * Hm ^ 2 * (1 + Real.log ⌊Y⌋₊) ^ 3 * K *
          (A : ℝ) ^ 2 * (Real.log A) ^ (-AH))) := by
  set z := zz ζ A
  have hT0 : 0 < 2 ^ T := by positivity
  have ha0 : 0 < a := lt_of_lt_of_le hT0 hTa
  have ha'0 : 0 < a' := lt_of_lt_of_le ha0 haa
  have hAr : (4 : ℝ) ≤ A := by exact_mod_cast hA
  have hTr : (0 : ℝ) < 2 ^ T := by positivity
  -- b: o coeficiente Bc cortado em 2A
  set b : ℕ → ℝ := fun r => if r ≤ 2 * A then Bc z W₀ r else 0 with hb
  have hbb : ∀ n, |b n| ≤ (Real.log A) ^ (2 : ℝ) := by
    intro n
    simp only [hb]
    split_ifs with hn
    · rw [abs_of_nonneg (Bc_nonneg z W₀ n)]
      refine (Bc_le_log z W₀ n).trans (le_trans ?_ hlog2)
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by linarith)
      · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hn)
    · simp only [abs_zero]
      exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  -- o m em (max a W₀, a']
  have hsplit_r : A / a ≤ A / 2 ^ T ∧ A / 2 ^ T ≤ 2 * A / a' := by
    constructor
    · exact Nat.div_le_div_left hTa hT0
    · calc A / 2 ^ T = 2 * A / 2 ^ (T + 1) := by
            rw [pow_succ, mul_comm (2 ^ T) 2, Nat.mul_div_mul_left A (2 ^ T) (by norm_num)]
        _ ≤ 2 * A / a' := Nat.div_le_div_left ha' ha'0
  have hm_rest : ∀ lo hi : ℕ, ∑ m ∈ Finset.Ioc a a', ∑ r ∈ Finset.Ioc lo hi,
        bV z W₀ m * Bc z W₀ r * somaRamare α A h J phiM (m * r + 2)
      = ∑ m ∈ Finset.Ioc (max a W₀) a', ∑ r ∈ Finset.Ioc lo hi,
        nuZ z m * Bc z W₀ r * somaRamare α A h J phiM (m * r + 2) := by
    intro lo hi
    have e : Finset.Ioc (max a W₀) a' = (Finset.Ioc a a').filter (fun m : ℕ => (W₀ : ℝ) < m) := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, by exact_mod_cast h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, by exact_mod_cast h2⟩, h3⟩
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [bV_apply]
    split_ifs
    · rfl
    · simp
  have hbox_b : ∀ lo hi : ℕ, hi ≤ 2 * A → ∑ m ∈ Finset.Ioc (max a W₀) a', ∑ r ∈ Finset.Ioc lo hi,
        nuZ z m * Bc z W₀ r * somaRamare α A h J phiM (m * r + 2)
      = ∑ m ∈ Finset.Ioc (max a W₀) a', ∑ r ∈ Finset.Ioc lo hi,
        nuZ z m * b r * somaRamare α A h J phiM (m * r + 2) := by
    intro lo hi hhi
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r hr => ?_
    have : r ≤ 2 * A := (Finset.mem_Ioc.mp hr).2.trans hhi
    simp only [hb, ite_eq_left this]
  have hM : ∀ m ∈ Finset.Ioc (max a W₀) a', ((2 : ℝ) ^ T) < m ∧ (m : ℝ) ≤ 2 * 2 ^ T := by
    intro m hm
    have hm' := Finset.mem_Ioc.mp hm
    constructor
    · have : 2 ^ T < m := lt_of_le_of_lt hTa (lt_of_le_of_lt (le_max_left a W₀) hm'.1)
      exact_mod_cast this
    · have : m ≤ 2 ^ (T + 1) := hm'.2.trans ha'
      have : (m : ℝ) ≤ 2 ^ (T + 1) := by exact_mod_cast this
      rw [pow_succ] at this; linarith
  set C := 5 * Hm ^ 2 * (1 + Real.log ⌊Y⌋₊) ^ 3 * K with hC
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hC0 : 0 ≤ C := by
    have := log_nonneg_nat ⌊Y⌋₊
    positivity
  have hLA : 0 ≤ (Real.log A) ^ (-AH) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  -- as duas caixas em r
  have hNA : ∀ r ∈ Finset.Ioc (A / a) (A / 2 ^ T),
      (A : ℝ) / 2 ^ (T + 1) < r ∧ (r : ℝ) ≤ 2 * ((A : ℝ) / 2 ^ (T + 1)) := by
    intro r hr
    have hr' := Finset.mem_Ioc.mp hr
    constructor
    · have h1 := lt_of_nat_div_lt ha0 hr'.1
      have : (A : ℝ) / 2 ^ (T + 1) ≤ (A : ℝ) / a := by
        apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast ha0)
        exact_mod_cast haa.trans ha'
      linarith
    · have h1 : (r : ℝ) ≤ ((A / 2 ^ T : ℕ) : ℝ) := by exact_mod_cast hr'.2
      have h2 : ((A / 2 ^ T : ℕ) : ℝ) ≤ (A : ℝ) / 2 ^ T := by
        have := Nat.cast_div_le (m := A) (n := 2 ^ T) (α := ℝ); push_cast at this; exact this
      have e : 2 * ((A : ℝ) / 2 ^ (T + 1)) = (A : ℝ) / 2 ^ T := by rw [pow_succ]; field_simp
      linarith
  have hNB : ∀ r ∈ Finset.Ioc (A / 2 ^ T) (2 * A / a'),
      (A : ℝ) / 2 ^ T < r ∧ (r : ℝ) ≤ 2 * ((A : ℝ) / 2 ^ T) := by
    intro r hr
    have hr' := Finset.mem_Ioc.mp hr
    constructor
    · have := lt_of_nat_div_lt hT0 hr'.1; push_cast at this; exact this
    · have h1 : (r : ℝ) ≤ ((2 * A / a' : ℕ) : ℝ) := by exact_mod_cast hr'.2
      have h2 : ((2 * A / a' : ℕ) : ℝ) ≤ (2 * (A : ℝ)) / a' := by
        have := Nat.cast_div_le (m := 2 * A) (n := a') (α := ℝ); push_cast at this; exact this
      have h3 : (2 * (A : ℝ)) / a' ≤ 2 * ((A : ℝ) / 2 ^ T) := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply div_le_div_of_nonneg_left (by positivity) hTr
        exact_mod_cast hTa.trans haa
      linarith
  have eA : (2 : ℝ) ^ T * ((A : ℝ) / 2 ^ (T + 1)) = A / 2 := by rw [pow_succ]; field_simp
  have eB : (2 : ℝ) ^ T * ((A : ℝ) / 2 ^ T) = A := by field_simp
  have hδNB : (A : ℝ) ^ δ ≤ (A : ℝ) / 2 ^ T := by
    have : (A : ℝ) / 2 ^ (T + 1) ≤ (A : ℝ) / 2 ^ T := by
      apply div_le_div_of_nonneg_left (by positivity) hTr
      rw [pow_succ]; linarith
    linarith
  have hboxA := caixa_bilinear (α := α) (ζ := ζ) (x := (A : ℝ)) (by linarith) hη hY hH hphi1 hM
    hNA hTr (by positivity) (by rw [eA]; linarith) b J₀ hJ₀ hK
    (hbil _ _ hδM hδN (by rw [eA]; linarith) (by rw [eA]; linarith) _ _ _ _ hM hNA b hbb)
  have hboxB := caixa_bilinear (α := α) (ζ := ζ) (x := (A : ℝ)) (by linarith) hη hY hH hphi1 hM
    hNB hTr (by positivity) (by rw [eB]; linarith) b J₀ hJ₀ hK
    (hbil _ _ hδM hδNB (by rw [eB]; linarith) (by rw [eB]; linarith) _ _ _ _ hM hNB b hbb)
  rw [eA] at hboxA
  rw [eB] at hboxB
  have hsq : ∀ X : ℝ, 0 ≤ X → X ≤ A → (J₀.card : ℝ) * Real.sqrt (C * X ^ 2 * (Real.log A) ^ (-AH))
      ≤ (J₀.card : ℝ) * Real.sqrt (C * (A : ℝ) ^ 2 * (Real.log A) ^ (-AH)) := by
    intro X hX0 hXA
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_right _ hLA
    apply mul_le_mul_of_nonneg_left _ hC0
    exact pow_le_pow_left₀ hX0 hXA 2
  have hA2 := hsq (A / 2) (by positivity) (by linarith)
  have hAA := hsq A (by positivity) le_rfl
  have hspl : ∑ m ∈ Finset.Ioc a a', ∑ r ∈ Finset.Ioc (A / a) (2 * A / a'),
        bV z W₀ m * Bc z W₀ r * somaRamare α A h J phiM (m * r + 2)
      = ∑ m ∈ Finset.Ioc a a', ∑ r ∈ Finset.Ioc (A / a) (A / 2 ^ T),
          bV z W₀ m * Bc z W₀ r * somaRamare α A h J phiM (m * r + 2)
        + ∑ m ∈ Finset.Ioc a a', ∑ r ∈ Finset.Ioc (A / 2 ^ T) (2 * A / a'),
          bV z W₀ m * Bc z W₀ r * somaRamare α A h J phiM (m * r + 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => (Finset.sum_Ioc_consecutive _ hsplit_r.1 hsplit_r.2).symm)
  rw [hspl, hm_rest, hm_rest,
    hbox_b _ _ ((Nat.div_le_self A _).trans (by omega)),
    hbox_b _ _ (Nat.div_le_self _ _)]
  calc _ ≤ |∑ m ∈ Finset.Ioc (max a W₀) a', ∑ r ∈ Finset.Ioc (A / a) (A / 2 ^ T),
          nuZ z m * b r * somaRamare α A h J phiM (m * r + 2)|
        + |∑ m ∈ Finset.Ioc (max a W₀) a', ∑ r ∈ Finset.Ioc (A / 2 ^ T) (2 * A / a'),
          nuZ z m * b r * somaRamare α A h J phiM (m * r + 2)| := abs_add_le _ _
    _ ≤ (J₀.card : ℝ) * Real.sqrt (C * (A : ℝ) ^ 2 * (Real.log A) ^ (-AH))
        + (J₀.card : ℝ) * Real.sqrt (C * (A : ℝ) ^ 2 * (Real.log A) ^ (-AH)) := by
        apply add_le_add
        · exact hboxA.trans hA2
        · exact hboxB.trans hAA
    _ = 2 * ((J₀.card : ℝ) * Real.sqrt (5 * Hm ^ 2 * (1 + Real.log ⌊Y⌋₊) ^ 3 * K *
          (A : ℝ) ^ 2 * (Real.log A) ^ (-AH))) := by ring

/-! ## 6. A sobra simplificada e a soma geométrica -/

theorem sobra_simpl {A P T a a' : ℕ} (hP : 1 ≤ P) (hTa : 2 ^ T ≤ a) (haa : a ≤ a')
    (hd : ((a' - a : ℕ) : ℝ) ≤ 2 * 2 ^ T / P) {L₂ Hm Y₁ Yf : ℝ} (hL₂ : 0 ≤ L₂) (hHm : 0 ≤ Hm)
    (hY₁ : 0 ≤ Y₁) (hYf : 0 ≤ Yf) :
    ((a' - a : ℕ) : ℝ) * (L₂ * Hm * (2 * (3 * (A : ℝ) * ((a' : ℝ) - a) / (a * a') + 2) * Y₁ + 4 * Yf))
      ≤ L₂ * Hm * (24 * A * Y₁ / (P : ℝ) ^ 2 + 8 * 2 ^ T * (Y₁ + Yf) / P) := by
  set d : ℝ := ((a' - a : ℕ) : ℝ) with hdd
  set t : ℝ := (2 : ℝ) ^ T with ht
  have ht0 : 0 < t := by positivity
  have hp0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hda : (a' : ℝ) - a = d := by rw [hdd, Nat.cast_sub haa]
  have hta : t ≤ a := by rw [ht]; exact_mod_cast hTa
  have hta' : t ≤ a' := by rw [ht]; exact_mod_cast hTa.trans haa
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have haa0 : 0 < (a : ℝ) * a' := mul_pos (lt_of_lt_of_le ht0 hta) (lt_of_lt_of_le ht0 hta')
  have h1 : d ^ 2 / ((a : ℝ) * a') ≤ 4 / (P : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ haa0 (pow_pos hp0 2)]
    have : d ^ 2 ≤ (2 * t / P) ^ 2 := pow_le_pow_left₀ hd0 hd 2
    have h2 : t ^ 2 ≤ (a : ℝ) * a' := by nlinarith
    calc d ^ 2 * (P : ℝ) ^ 2 ≤ (2 * t / P) ^ 2 * (P : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 4 * t ^ 2 := by field_simp; ring
      _ ≤ 4 * ((a : ℝ) * a') := by linarith
  have hexp : d * (L₂ * Hm * (2 * (3 * (A : ℝ) * ((a' : ℝ) - a) / (a * a') + 2) * Y₁ + 4 * Yf))
      = L₂ * Hm * (6 * A * Y₁ * (d ^ 2 / ((a : ℝ) * a')) + 4 * Y₁ * d + 4 * Yf * d) := by
    rw [hda]; field_simp; ring
  rw [hexp]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL₂ hHm)
  have e1 : 6 * A * Y₁ * (d ^ 2 / ((a : ℝ) * a')) ≤ 6 * A * Y₁ * (4 / (P : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have e2 : 4 * Y₁ * d ≤ 4 * Y₁ * (2 * t / P) := mul_le_mul_of_nonneg_left hd (by positivity)
  have e3 : 4 * Yf * d ≤ 4 * Yf * (2 * t / P) := mul_le_mul_of_nonneg_left hd (by positivity)
  have e4 : 6 * A * Y₁ * (4 / (P : ℝ) ^ 2) + 4 * Y₁ * (2 * t / P) + 4 * Yf * (2 * t / P)
      = 24 * A * Y₁ / (P : ℝ) ^ 2 + 8 * t * (Y₁ + Yf) / P := by field_simp; ring
  linarith

theorem soma_geom (t₀ n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ) ^ (t₀ + i) ≤ 2 ^ (t₀ + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show t₀ + (n + 1) = (t₀ + n) + 1 by ring, pow_succ]
    linarith

/-! ## 7. Peças, restrição e ladrilhos -/

/-- Os extremos da subdivisão fina do bloco diádico `(2^T, 2^{T+1}]` em `P` peças. -/
def eT (P T s : ℕ) : ℕ := 2 ^ T + s * 2 ^ T / P

theorem eT_mono (P T : ℕ) : Monotone (eT P T) := by
  intro s s' hss
  unfold eT
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ hss)) _

theorem eT_zero (P T : ℕ) : eT P T 0 = 2 ^ T := by simp [eT]

theorem eT_P {P : ℕ} (hP : 1 ≤ P) (T : ℕ) : eT P T P = 2 ^ (T + 1) := by
  unfold eT
  rw [Nat.mul_div_cancel_left _ (by omega), pow_succ]; ring

theorem eT_le {P T s : ℕ} (hs : s ≤ P) (hP : 1 ≤ P) : eT P T s ≤ 2 ^ (T + 1) := by
  calc eT P T s ≤ eT P T P := eT_mono P T hs
    _ = 2 ^ (T + 1) := eT_P hP T

theorem eT_dif {P T s : ℕ} (hP : 1 ≤ P) (hPT : P ≤ 2 ^ T) :
    ((eT P T (s + 1) - eT P T s : ℕ) : ℝ) ≤ 2 * 2 ^ T / P := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hle : eT P T s ≤ eT P T (s + 1) := eT_mono P T (Nat.le_succ s)
  rw [Nat.cast_sub hle]
  unfold eT
  push_cast
  have h1 : (((s + 1) * 2 ^ T / P : ℕ) : ℝ) ≤ ((s + 1) * 2 ^ T : ℕ) / (P : ℝ) := Nat.cast_div_le
  have h2 : ((s * 2 ^ T : ℕ) : ℝ) / P - 1 ≤ ((s * 2 ^ T / P : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := s * 2 ^ T) (show 0 < P by omega)
    rw [div_sub_one hP0.ne', div_le_iff₀ hP0]
    have : ((s * 2 ^ T : ℕ) : ℝ) < (s * 2 ^ T / P : ℕ) * P + P := by exact_mod_cast this
    linarith
  have h3 : (1 : ℝ) ≤ 2 ^ T / P := by
    rw [le_div_iff₀ hP0, one_mul]; exact_mod_cast hPT
  push_cast at h1 h2
  have e : ((s : ℝ) + 1) * 2 ^ T / P - (s : ℝ) * 2 ^ T / P = 2 ^ T / P := by ring
  have e2 : 2 * (2 : ℝ) ^ T / P = 2 ^ T / P + 2 ^ T / P := by ring
  linarith

/-- Se `Φ` se anula fora de `(2^{t₀}, 2^{t₁+1})` e para `m > 2A`, a soma em `[1, 2A]` é a soma em
`(2^{t₀}, 2^{t₁+1}]`. -/
theorem restringe_m (Φ : ℕ → ℝ) {A t₀ t₁ : ℕ}
    (h0 : ∀ m, m ≤ 2 ^ t₀ ∨ 2 ^ (t₁ + 1) ≤ m → Φ m = 0) (hbig : ∀ m, 2 * A < m → Φ m = 0) :
    ∑ m ∈ Finset.Icc 1 (2 * A), Φ m = ∑ m ∈ Finset.Ioc (2 ^ t₀) (2 ^ (t₁ + 1)), Φ m := by
  have h1 : Finset.Icc 1 (2 * A) ∩ Finset.Ioc (2 ^ t₀) (2 ^ (t₁ + 1)) ⊆ Finset.Icc 1 (2 * A) :=
    Finset.inter_subset_left
  have h2 : Finset.Icc 1 (2 * A) ∩ Finset.Ioc (2 ^ t₀) (2 ^ (t₁ + 1))
      ⊆ Finset.Ioc (2 ^ t₀) (2 ^ (t₁ + 1)) := Finset.inter_subset_right
  rw [← Finset.sum_subset h1 ?_, ← Finset.sum_subset h2 ?_]
  · intro m hm hmn
    apply hbig
    by_contra hc
    push Not at hc
    have hm' := Finset.mem_Ioc.mp hm
    have : 1 ≤ 2 ^ t₀ := Nat.one_le_two_pow
    exact hmn (Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hc⟩, hm⟩)
  · intro m hm hmn
    apply h0
    by_contra hc
    push Not at hc
    exact hmn (Finset.mem_inter.mpr ⟨hm, Finset.mem_Ioc.mpr ⟨hc.1, hc.2.le⟩⟩)

theorem ladrilhos_m (Φ : ℕ → ℝ) {P t₀ t₁ : ℕ} (hP : 1 ≤ P) (ht : t₀ ≤ t₁) :
    ∑ m ∈ Finset.Ioc (2 ^ t₀) (2 ^ (t₁ + 1)), Φ m
      = ∑ i ∈ Finset.range (t₁ + 1 - t₀), ∑ s ∈ Finset.range P,
          ∑ m ∈ Finset.Ioc (eT P (t₀ + i) s) (eT P (t₀ + i) (s + 1)), Φ m := by
  have hn : t₀ + (t₁ + 1 - t₀) = t₁ + 1 := by omega
  have h1 := soma_ladrilho (fun i => 2 ^ (t₀ + i))
    (fun i j hij => Nat.pow_le_pow_right (by norm_num) (by omega)) Φ (t₁ + 1 - t₀)
  simp only [add_zero, hn] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := soma_ladrilho (eT P (t₀ + i)) (eT_mono P (t₀ + i)) Φ P
  rw [eT_zero, eT_P hP] at h2
  rw [show t₀ + (i + 1) = t₀ + i + 1 by ring, h2]

end CotaDoVazamento
