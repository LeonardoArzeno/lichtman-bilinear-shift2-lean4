/-
# Tipo I do vazamento (Lichtman, Proposição 5.5, com o vazamento no lugar de μ(n+1))   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

DEFINIÇÕES
  XI n = gV h (n+2) · crivo_S(n+2) · [n ímpar]    (o vazamento com o padrão, na variável n = q·h).
  As somas de tipo I:  Σ_{q ≤ Q₁} c(q) Σ_{A < n ≤ t, q | n} R_z(n/q) · XI(n).

O QUE ESTÁ PROVADO (hipóteses no enunciado)
  * `TI_bonf1` : Bonferroni para R_z(n/q) (inclusão–exclusão truncada em R primos ≤ z).
  * `TI_bonf2` : Bonferroni para o crivo do padrão (inclusão–exclusão truncada em R primos médios).
  * `TI_I_le`  : para k, q·∏T, ∏T' fixos, a soma de μ na progressão é diferença de duas somas
                 iniciais numa classe módulo 2·q·∏T·∏T'.
  * `TI_main`  : o termo principal, por BVMoebius.
-/
import VazamentoTipoIBase
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "μ" => ArithmeticFunction.moebius

/-- O vazamento com o crivo do padrão e a paridade de `n`. -/
noncomputable def XI (α x : ℝ) (h : ℕ → ℝ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  gV h (n + 2) * crivo α x S (n + 2) * (if n % 2 = 1 then 1 else 0)

theorem abs_XI_le {α x : ℝ} {h : ℕ → ℝ} {Y Hm : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    (hH : ∀ k, |h k| ≤ Hm) (S : Finset ℕ) (n : ℕ) :
    |XI α x h S n| ≤ Hm * tauY Y (n + 2) := by
  unfold XI
  rw [abs_mul, abs_mul]
  have h1 := abs_gV_le hY hH (n + 2)
  have h2 : |crivo α x S (n + 2)| ≤ 1 := by
    rw [abs_of_nonneg (crivo_nonneg S _)]; exact crivo_le_one S _
  have h3 : |(if n % 2 = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  calc |gV h (n + 2)| * |crivo α x S (n + 2)| * |(if n % 2 = 1 then (1 : ℝ) else 0)|
      ≤ (Hm * tauY Y (n + 2)) * 1 * 1 := by
        apply mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)) h3
          (abs_nonneg _) (by have := tauY_nonneg Y (n + 2); have := (abs_nonneg _).trans (hH 0)
                             positivity)
    _ = Hm * tauY Y (n + 2) := by ring

/-! ## 1. Bonferroni para R_z -/

theorem TI_bonf1 {α x z : ℝ} (hz : 0 ≤ z) {h : ℕ → ℝ} (S : Finset ℕ) (c : ℕ → ℝ) {C₁ : ℝ}
    (hc : ∀ q, |c q| ≤ C₁) (Q₁ R A t : ℕ) :
    |∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ n ∈ Finset.Ioc A t,
        (if q ∣ n then Rz z (n / q) * XI α x h S n else 0)
      - ∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
          ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then XI α x h S n else 0)|
      ≤ C₁ * ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card = R + 1,
          ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then |XI α x h S n| else 0) := by
  have hPz : ∀ p ∈ Pz z, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hc 0)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  rw [← mul_sub, abs_mul]
  -- por n
  have hdiv : ∀ n T, q ∣ n → ((∏ p ∈ T, p) ∣ n / q ↔ q * (∏ p ∈ T, p) ∣ n) := by
    intro n T hqn
    rw [Nat.dvd_div_iff_mul_dvd hqn, mul_comm]
  have key : ∀ n ∈ Finset.Ioc A t,
      |(if q ∣ n then Rz z (n / q) * XI α x h S n else 0)
        - ∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
            (if q * (∏ p ∈ T, p) ∣ n then XI α x h S n else 0)|
      ≤ ∑ T ∈ (Pz z).powerset with T.card = R + 1,
          (if q * (∏ p ∈ T, p) ∣ n then |XI α x h S n| else 0) := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    by_cases hqn : q ∣ n
    · have hnq0 : n / q ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn) hq1; omega
      rw [ite_eq_left hqn, Rz_eq z hz hnq0]
      have hb := bonf_dvd (Pz z) hPz (n / q) R
      have e1 : ∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
            (if q * (∏ p ∈ T, p) ∣ n then XI α x h S n else 0)
          = (∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
              (if (∏ p ∈ T, p) ∣ n / q then 1 else 0)) * XI α x h S n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hT : (∏ p ∈ T, p) ∣ n / q
        · rw [ite_eq_left hT, ite_eq_left ((hdiv n T hqn).mp hT)]; ring
        · rw [ite_eq_right hT, ite_eq_right (fun h' => hT ((hdiv n T hqn).mpr h'))]; ring
      have e2 : ∑ T ∈ (Pz z).powerset with T.card = R + 1,
            (if q * (∏ p ∈ T, p) ∣ n then |XI α x h S n| else 0)
          = (∑ T ∈ (Pz z).powerset with T.card = R + 1,
              (if (∏ p ∈ T, p) ∣ n / q then (1 : ℝ) else 0)) * |XI α x h S n| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hT : (∏ p ∈ T, p) ∣ n / q
        · rw [ite_eq_left hT, ite_eq_left ((hdiv n T hqn).mp hT)]; ring
        · rw [ite_eq_right hT, ite_eq_right (fun h' => hT ((hdiv n T hqn).mpr h'))]; ring
      rw [e1, e2, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    · rw [ite_eq_right hqn, zero_sub, abs_neg]
      have h0 : ∀ T, ¬ q * (∏ p ∈ T, p) ∣ n := fun T hd => hqn ((dvd_mul_right q _).trans hd)
      simp [h0]
  have e3 : ∑ n ∈ Finset.Ioc A t, (if q ∣ n then Rz z (n / q) * XI α x h S n else 0)
      - ∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
          ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then XI α x h S n else 0)
      = ∑ n ∈ Finset.Ioc A t, ((if q ∣ n then Rz z (n / q) * XI α x h S n else 0)
        - ∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
            (if q * (∏ p ∈ T, p) ∣ n then XI α x h S n else 0)) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [e3]
  calc |c q| * |∑ n ∈ Finset.Ioc A t, ((if q ∣ n then Rz z (n / q) * XI α x h S n else 0)
        - ∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
            (if q * (∏ p ∈ T, p) ∣ n then XI α x h S n else 0))|
      ≤ C₁ * ∑ n ∈ Finset.Ioc A t, ∑ T ∈ (Pz z).powerset with T.card = R + 1,
          (if q * (∏ p ∈ T, p) ∣ n then |XI α x h S n| else 0) := by
        apply mul_le_mul (hc q) _ (abs_nonneg _) hC₁
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum key)
    _ = C₁ * ∑ T ∈ (Pz z).powerset with T.card = R + 1,
          ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then |XI α x h S n| else 0) := by
        rw [Finset.sum_comm]

/-! ## 2. Bonferroni para o crivo do padrão -/

theorem TI_bonf2 {α x z : ℝ} {h : ℕ → ℝ} (S : Finset ℕ) (c : ℕ → ℝ) {C₁ : ℝ}
    (hc : ∀ q, |c q| ≤ C₁) (Q₁ R A t : ℕ) :
    |∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
          ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then XI α x h S n else 0)
      - ∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
          ∑ T' ∈ (S.biUnion (Pint α x)).powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
            ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then
              gV h (n + 2) * (if n % 2 = 1 then 1 else 0) else 0)|
      ≤ C₁ * ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card ≤ R,
          ∑ T' ∈ (S.biUnion (Pint α x)).powerset with T'.card = R + 1,
            ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then
              |gV h (n + 2)| else 0) := by
  set PS := S.biUnion (Pint α x)
  have hPS : ∀ p ∈ PS, p.Prime := by
    intro p hp
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    exact prime_of_mem_Pint hpj
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hc 0)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  apply mul_le_mul (hc q) _ (abs_nonneg _) hC₁
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  -- por n
  have key : ∀ n ∈ Finset.Ioc A t,
      |(if q * (∏ p ∈ T, p) ∣ n then XI α x h S n else 0)
        - ∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
            (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then
              gV h (n + 2) * (if n % 2 = 1 then 1 else 0) else 0)|
      ≤ ∑ T' ∈ PS.powerset with T'.card = R + 1,
          (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then |gV h (n + 2)| else 0) := by
    intro n _
    by_cases hd : q * (∏ p ∈ T, p) ∣ n
    · rw [ite_eq_left hd]
      have hb := bonf_dvd PS hPS (n + 2) R
      have e1 : ∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
            (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then
              gV h (n + 2) * (if n % 2 = 1 then 1 else 0) else 0)
          = (∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
              (if (∏ p ∈ T', p) ∣ n + 2 then 1 else 0)) *
              (gV h (n + 2) * (if n % 2 = 1 then 1 else 0)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T' _ => ?_
        by_cases h2 : (∏ p ∈ T', p) ∣ n + 2
        · rw [ite_eq_left ⟨hd, h2⟩, ite_eq_left h2]; ring
        · rw [ite_eq_right (fun h' => h2 h'.2), ite_eq_right h2]; ring
      have e2 : ∑ T' ∈ PS.powerset with T'.card = R + 1,
            (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then |gV h (n + 2)| else 0)
          = (∑ T' ∈ PS.powerset with T'.card = R + 1,
              (if (∏ p ∈ T', p) ∣ n + 2 then (1 : ℝ) else 0)) * |gV h (n + 2)| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T' _ => ?_
        by_cases h2 : (∏ p ∈ T', p) ∣ n + 2
        · rw [ite_eq_left ⟨hd, h2⟩, ite_eq_left h2]; ring
        · rw [ite_eq_right (fun h' => h2 h'.2), ite_eq_right h2]; ring
      have eX : XI α x h S n = (if ∀ p ∈ PS, ¬ p ∣ n + 2 then (1 : ℝ) else 0) *
          (gV h (n + 2) * (if n % 2 = 1 then 1 else 0)) := by
        unfold XI; rw [crivo_eq]; ring
      rw [e1, e2, eX, ← sub_mul, abs_mul]
      have hodd : |gV h (n + 2) * (if n % 2 = 1 then (1 : ℝ) else 0)| ≤ |gV h (n + 2)| := by
        rw [abs_mul]
        have : |(if n % 2 = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        calc |gV h (n + 2)| * |(if n % 2 = 1 then (1 : ℝ) else 0)| ≤ |gV h (n + 2)| * 1 :=
              mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = |gV h (n + 2)| := mul_one _
      exact mul_le_mul hb hodd (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · rw [ite_eq_right hd, zero_sub, abs_neg]
      have h0 : ∀ T' : Finset ℕ, ¬ (q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2) :=
        fun T' h' => hd h'.1
      simp [h0]
  have e3 : ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then XI α x h S n else 0)
      - ∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
          ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then
            gV h (n + 2) * (if n % 2 = 1 then 1 else 0) else 0)
      = ∑ n ∈ Finset.Ioc A t, ((if q * (∏ p ∈ T, p) ∣ n then XI α x h S n else 0)
        - ∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
            (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then
              gV h (n + 2) * (if n % 2 = 1 then 1 else 0) else 0)) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [e3]
  calc _ ≤ ∑ n ∈ Finset.Ioc A t, ∑ T' ∈ PS.powerset with T'.card = R + 1,
          (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then |gV h (n + 2)| else 0) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum key)
    _ = _ := Finset.sum_comm

/-! ## 3. O termo principal -/

/-- Múltiplos de `k` num intervalo. -/
theorem soma_multiplos_Ioc (G : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (a b : ℕ) :
    ∑ N ∈ Finset.Ioc a b, (if k ∣ N then G N else 0) = ∑ j ∈ Finset.Ioc (a / k) (b / k), G (k * j) := by
  rw [← Finset.sum_filter]
  have hset : (Finset.Ioc a b).filter (k ∣ ·) = (Finset.Ioc (a / k) (b / k)).image (k * ·) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm]; exact h1
      · rw [Nat.le_div_iff_mul_le (by omega)]; rw [mul_comm]; exact h2
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right k j⟩
      · rw [Nat.div_lt_iff_lt_mul (by omega)] at h1; rw [mul_comm]; exact h1
      · rw [Nat.le_div_iff_mul_le (by omega)] at h2; rw [mul_comm]; exact h2
  rw [hset, Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]

theorem mod2_sub2 {w : ℕ} (hw : 2 ≤ w) : (w - 2) % 2 = w % 2 := by omega

theorem Icc_um_eq_Ioc (b : ℕ) : Finset.Icc 1 b = Finset.Ioc 0 b := by
  ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem soma_filtro_Ioc (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ (Finset.Ioc a b).filter P, f m
      = ∑ m ∈ (Finset.Icc 1 b).filter P, f m - ∑ m ∈ (Finset.Icc 1 a).filter P, f m := by
  rw [Icc_um_eq_Ioc, Icc_um_eq_Ioc, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab]
  ring

/-- A soma de μ na progressão de um termo do tipo I. -/
theorem TI_I_le {k Q D : ℕ} (hk : 1 ≤ k) (hD : D % 2 = 1) (hkD : Nat.Coprime k D) (A t : ℕ) :
    ∃ c₀ : ℕ, |∑ n ∈ Finset.Ioc A t, (if Q ∣ n ∧ D ∣ n + 2 ∧ n % 2 = 1 ∧ k ∣ n + 2 then
          ((μ ((n + 2) / k) : ℤ) : ℝ) else 0)|
      ≤ |∑ m ∈ (Finset.Icc 1 ((t + 2) / k)).filter (fun m => m % (2 * Q * D) = c₀ % (2 * Q * D)),
            ((μ m : ℤ) : ℝ)|
        + |∑ m ∈ (Finset.Icc 1 ((A + 2) / k)).filter (fun m => m % (2 * Q * D) = c₀ % (2 * Q * D)),
            ((μ m : ℤ) : ℝ)| := by
  -- passagem a N = n + 2 e a m = N / k
  have hshift : ∑ n ∈ Finset.Ioc A t, (if Q ∣ n ∧ D ∣ n + 2 ∧ n % 2 = 1 ∧ k ∣ n + 2 then
        ((μ ((n + 2) / k) : ℤ) : ℝ) else 0)
      = ∑ N ∈ Finset.Ioc (A + 2) (t + 2), (if k ∣ N then
          (if Q ∣ N - 2 ∧ D ∣ N ∧ (N - 2) % 2 = 1 then ((μ (N / k) : ℤ) : ℝ) else 0) else 0) := by
    have e : Finset.Ioc (A + 2) (t + 2) = (Finset.Ioc A t).map (addRightEmbedding 2) := by
      rw [Finset.map_add_right_Ioc]
    rw [e, Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [addRightEmbedding_apply, Nat.add_sub_cancel]
    by_cases h1 : k ∣ n + 2
    · rw [ite_eq_left h1]
      by_cases h2 : Q ∣ n ∧ D ∣ n + 2 ∧ n % 2 = 1
      · rw [ite_eq_left ⟨h2.1, h2.2.1, h2.2.2, h1⟩, ite_eq_left h2]
      · rw [ite_eq_right (fun h' => h2 ⟨h'.1, h'.2.1, h'.2.2.1⟩), ite_eq_right h2]
    · rw [ite_eq_right (fun h' => h1 h'.2.2.2), ite_eq_right h1]
  rw [hshift, soma_multiplos_Ioc _ hk]
  -- agora a soma é em m ∈ ((A+2)/k, (t+2)/k]
  set P : ℕ → Prop := fun m => Q ∣ k * m - 2 ∧ D ∣ k * m ∧ (k * m - 2) % 2 = 1 with hP
  have hsum : ∑ j ∈ Finset.Ioc ((A + 2) / k) ((t + 2) / k), (if Q ∣ k * j - 2 ∧ D ∣ k * j ∧
        (k * j - 2) % 2 = 1 then ((μ (k * j / k) : ℤ) : ℝ) else 0)
      = ∑ j ∈ Finset.Ioc ((A + 2) / k) ((t + 2) / k), (if Q ∣ k * j - 2 ∧ D ∣ k * j ∧
        (k * j - 2) % 2 = 1 then ((μ j : ℤ) : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.mul_div_cancel_left j (by omega)]
  rw [hsum]
  by_cases hex : ∃ m₀ ∈ Finset.Ioc ((A + 2) / k) ((t + 2) / k), Q ∣ k * m₀ - 2 ∧ D ∣ k * m₀ ∧
      (k * m₀ - 2) % 2 = 1
  · obtain ⟨m₀, hm₀, hP₀⟩ := hex
    refine ⟨m₀, ?_⟩
    have hkm₀ : 2 ≤ k * m₀ := by
      have h1 := (Finset.mem_Ioc.mp hm₀).1
      rw [Nat.div_lt_iff_lt_mul (by omega)] at h1
      rw [mul_comm]; omega
    have hk2 : k % 2 = 1 ∧ m₀ % 2 = 1 := by
      have h3 := hP₀.2.2
      rw [mod2_sub2 hkm₀] at h3
      obtain ⟨hk', hm'⟩ := Nat.odd_mul.mp (Nat.odd_iff.mpr h3)
      exact ⟨Nat.odd_iff.mp hk', Nat.odd_iff.mp hm'⟩
    have hQ : Q % 2 = 1 := by
      have h3 := hP₀.2.2
      rcases Nat.mod_two_eq_zero_or_one Q with hQ0 | hQ0
      · exfalso
        have h2 : 2 ∣ Q := Nat.dvd_of_mod_eq_zero hQ0
        rw [Nat.mod_eq_zero_of_dvd (h2.trans hP₀.1)] at h3
        exact absurd h3 (by norm_num)
      · exact hQ0
    -- a condição P em cada m do intervalo equivale à congruência
    have hiff : ∀ m ∈ Finset.Ioc ((A + 2) / k) ((t + 2) / k),
        (Q ∣ k * m - 2 ∧ D ∣ k * m ∧ (k * m - 2) % 2 = 1) ↔ m % (2 * Q * D) = m₀ % (2 * Q * D) := by
      intro m hm
      have hkm : 2 ≤ k * m := by
        have h1 := (Finset.mem_Ioc.mp hm).1
        rw [Nat.div_lt_iff_lt_mul (by omega)] at h1
        rw [mul_comm]; omega
      have hconv : ∀ m', 2 ≤ k * m' → ((Q ∣ k * m' - 2 ∧ D ∣ k * m' ∧ (k * m' - 2) % 2 = 1) ↔
          (k * m' ≡ 2 [MOD Q] ∧ m' % 2 = 1 ∧ D ∣ m')) := by
        intro m' hm'
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨(Nat.modEq_iff_dvd' hm').mpr h1 |>.symm, ?_, ?_⟩
          · rw [mod2_sub2 hm'] at h3
            exact Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr h3)).2
          · exact (Nat.Coprime.dvd_of_dvd_mul_left hkD.symm h2)
        · rintro ⟨h1, h2, h3⟩
          refine ⟨(Nat.modEq_iff_dvd' hm').mp h1.symm, dvd_mul_of_dvd_right h3 k, ?_⟩
          rw [mod2_sub2 hm']
          exact Nat.odd_iff.mp (Nat.odd_mul.mpr ⟨Nat.odd_iff.mpr hk2.1, Nat.odd_iff.mpr h2⟩)
      rw [hconv m hkm, classe_unica hQ hD ((hconv m₀ hkm₀).mp hP₀) m]
      rfl
    rw [Finset.sum_congr rfl (fun m hm => if_congr (hiff m hm) rfl rfl)]
    rw [← Finset.sum_filter]
    have hle : (A + 2) / k ≤ (t + 2) / k ∨ (t + 2) / k < (A + 2) / k := le_or_gt _ _
    rcases hle with hle | hlt
    · rw [soma_filtro_Ioc _ _ hle]
      exact abs_sub _ _
    · have : Finset.Ioc ((A + 2) / k) ((t + 2) / k) = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hlt.le)
      rw [this, Finset.filter_empty, Finset.sum_empty, abs_zero]
      positivity
  · refine ⟨0, ?_⟩
    push Not at hex
    rw [Finset.sum_eq_zero (fun m hm => by
      rw [ite_eq_right]; intro h'; exact hex m hm h'.1 h'.2.1 h'.2.2)]
    simp only [abs_zero]
    positivity

/-- O vazamento como soma nas linhas `k ≤ ⌊Y⌋`. -/
theorem gV_expande {h : ℕ → ℝ} {Y : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0) {N : ℕ} (hN : N ≠ 0) :
    gV h N = ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if k ∣ N then h k * ((μ (N / k) : ℤ) : ℝ) else 0) := by
  rw [gV_linha]
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc 1 ⌊Y⌋₊).filter (· ∣ N) ⊆ N.divisors := by
    intro k hk
    rw [Finset.mem_filter] at hk
    exact Nat.mem_divisors.mpr ⟨hk.2, hN⟩
  symm
  refine Finset.sum_subset hsub ?_
  intro k hk hkn
  have hk' := Nat.mem_divisors.mp hk
  have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hk'.1 (Nat.pos_of_ne_zero hN)
  have hkY : ⌊Y⌋₊ < k := by
    by_contra hc
    push Not at hc
    exact hkn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hc⟩, hk'.1⟩)
  have : Y ≤ k := by
    rcases le_or_gt Y 0 with hY0 | hY0
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    · exact (Nat.lt_floor_add_one Y).le.trans (by exact_mod_cast hkY)
  rw [hY k this, zero_mul]

/-- Uma linha `k` do termo principal, por BVMoebius. -/
theorem linha_BV {A₂ B K : ℝ}
    (hbv : ∀ {ι : Type} (I : Finset ι) (M c t : ι → ℕ) (Y Q : ℝ), 2 ≤ Y →
      Q ≤ Real.sqrt Y / (Real.log Y) ^ B → (∀ i ∈ I, 1 ≤ M i ∧ (M i : ℝ) ≤ Q) →
      (∀ i ∈ I, (t i : ℝ) ≤ Y) →
      (∀ m, ((I.filter (fun i => M i = m)).card : ℝ) ≤ tau4 m) →
      ∑ i ∈ I, |∑ n ∈ (Finset.Icc 1 (t i)).filter (fun n => n % M i = c i % M i), ((μ n : ℤ) : ℝ)|
        ≤ K * Y / (Real.log Y) ^ A₂)
    {z : ℝ} (PS : Finset ℕ) (hPS : ∀ p ∈ PS, p.Prime ∧ 2 < p)
    {Q₁ R A t k : ℕ} (hAt : A ≤ t) (hk : 1 ≤ k) (hkPS : ∀ p ∈ PS, ¬ p ∣ k)
    {Qz : ℝ} (hMQ : ∀ q ∈ Finset.Icc 1 Q₁, ∀ T ∈ (Pz z).powerset.filter (fun T => T.card ≤ R),
      ∀ T' ∈ PS.powerset.filter (fun T => T.card ≤ R),
        ((2 * (q * ∏ p ∈ T, p) * ∏ p ∈ T', p : ℕ) : ℝ) ≤ Qz)
    (hY2 : 2 ≤ ((t + 2 : ℕ) : ℝ) / k)
    (hlev : Qz ≤ Real.sqrt (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ B) :
    ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card ≤ R,
      ∑ T' ∈ PS.powerset with T'.card ≤ R,
        |∑ n ∈ Finset.Ioc A t, (if (q * ∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 ∧ n % 2 = 1 ∧
            k ∣ n + 2 then ((μ ((n + 2) / k) : ℤ) : ℝ) else 0)|
      ≤ 2 * (K * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂) := by
  classical
  have hPz : ∀ p ∈ Pz z, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  set Tup := Finset.Icc 1 Q₁ ×ˢ ((Pz z).powerset.filter (fun T => T.card ≤ R) ×ˢ
    PS.powerset.filter (fun T => T.card ≤ R)) with hTup
  set Mf : ℕ × Finset ℕ × Finset ℕ → ℕ := fun i => 2 * (i.1 * ∏ p ∈ i.2.1, p) * ∏ p ∈ i.2.2, p
  -- a cota de TI_I_le em cada tupla
  have hD : ∀ T' ∈ PS.powerset.filter (fun T => T.card ≤ R), (∏ p ∈ T', p) % 2 = 1 := by
    intro T' hT'
    have hT'PS := Finset.mem_powerset.mp (Finset.mem_filter.mp hT').1
    refine Finset.prod_induction (fun p => p) (fun n => n % 2 = 1)
      (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) (by norm_num) (fun p hp => ?_)
    have := hPS p (hT'PS hp)
    exact Nat.odd_iff.mp (this.1.odd_of_ne_two (by omega))
  have hcop : ∀ T' ∈ PS.powerset.filter (fun T => T.card ≤ R), Nat.Coprime k (∏ p ∈ T', p) := by
    intro T' hT'
    have hT'PS := Finset.mem_powerset.mp (Finset.mem_filter.mp hT').1
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hPS p (hT'PS hp)).1).mpr
      (hkPS p (hT'PS hp))))
  have hI : ∀ i ∈ Tup, ∃ c₀ : ℕ,
      |∑ n ∈ Finset.Ioc A t, (if (i.1 * ∏ p ∈ i.2.1, p) ∣ n ∧ (∏ p ∈ i.2.2, p) ∣ n + 2 ∧
          n % 2 = 1 ∧ k ∣ n + 2 then ((μ ((n + 2) / k) : ℤ) : ℝ) else 0)|
        ≤ |∑ m ∈ (Finset.Icc 1 ((t + 2) / k)).filter (fun m => m % Mf i = c₀ % Mf i),
              ((μ m : ℤ) : ℝ)|
          + |∑ m ∈ (Finset.Icc 1 ((A + 2) / k)).filter (fun m => m % Mf i = c₀ % Mf i),
              ((μ m : ℤ) : ℝ)| := by
    intro i hi
    have hi' := Finset.mem_product.mp hi
    have hi'' := Finset.mem_product.mp hi'.2
    exact TI_I_le hk (hD _ hi''.2) (hcop _ hi''.2) A t
  choose! c₀ hc₀ using hI
  have hsum3 : ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card ≤ R,
      ∑ T' ∈ PS.powerset with T'.card ≤ R,
        |∑ n ∈ Finset.Ioc A t, (if (q * ∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 ∧ n % 2 = 1 ∧
            k ∣ n + 2 then ((μ ((n + 2) / k) : ℤ) : ℝ) else 0)|
      = ∑ i ∈ Tup, |∑ n ∈ Finset.Ioc A t, (if (i.1 * ∏ p ∈ i.2.1, p) ∣ n ∧
          (∏ p ∈ i.2.2, p) ∣ n + 2 ∧ n % 2 = 1 ∧ k ∣ n + 2 then
            ((μ ((n + 2) / k) : ℤ) : ℝ) else 0)| := by
    rw [hTup, Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_product]
  rw [hsum3]
  -- as hipóteses de aplica_BV
  have hM : ∀ i ∈ Tup, 1 ≤ Mf i ∧ (Mf i : ℝ) ≤ Qz := by
    intro i hi
    have hi' := Finset.mem_product.mp hi
    have hi'' := Finset.mem_product.mp hi'.2
    have hq1 : 1 ≤ i.1 := (Finset.mem_Icc.mp hi'.1).1
    have hT1 : 1 ≤ ∏ p ∈ i.2.1, p := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      fun p hp => (hPz p (Finset.mem_powerset.mp (Finset.mem_filter.mp hi''.1).1 hp)).ne_zero)
    have hT2 : 1 ≤ ∏ p ∈ i.2.2, p := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      fun p hp => (hPS p (Finset.mem_powerset.mp (Finset.mem_filter.mp hi''.2).1 hp)).1.ne_zero)
    refine ⟨?_, hMQ _ hi'.1 _ hi''.1 _ hi''.2⟩
    simp only [Mf]
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) (Nat.mul_le_mul hq1 hT1)) hT2
    exact le_trans (by norm_num : (1 : ℕ) ≤ 2) (by simpa using this)
  have hmult : ∀ m, ((Tup.filter (fun i => Mf i = m)).card : ℝ) ≤ tau4 m := by
    intro m
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · have : Tup.filter (fun i => Mf i = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi heq
        have := (hM i hi).1
        omega
      rw [this]; simp
    · exact_mod_cast card_le_tau4 (Tup.filter (fun i => Mf i = m))
        (fun i => (i.1, ∏ p ∈ i.2.1, p, ∏ p ∈ i.2.2, p))
        (by
          intro i hi j hj heq
          simp only [Prod.mk.injEq] at heq
          have hi' := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
          have hi'' := Finset.mem_product.mp hi'.2
          have hj' := Finset.mem_product.mp (Finset.mem_filter.mp hj).1
          have hj'' := Finset.mem_product.mp hj'.2
          have e1 : i.2.1 = j.2.1 := by
            rw [← Nat.primeFactors_prod (fun p hp => hPz p
                (Finset.mem_powerset.mp (Finset.mem_filter.mp hi''.1).1 hp)),
              ← Nat.primeFactors_prod (fun p hp => hPz p
                (Finset.mem_powerset.mp (Finset.mem_filter.mp hj''.1).1 hp)), heq.2.1]
          have e2 : i.2.2 = j.2.2 := by
            rw [← Nat.primeFactors_prod (fun p hp => (hPS p
                (Finset.mem_powerset.mp (Finset.mem_filter.mp hi''.2).1 hp)).1),
              ← Nat.primeFactors_prod (fun p hp => (hPS p
                (Finset.mem_powerset.mp (Finset.mem_filter.mp hj''.2).1 hp)).1), heq.2.2]
          exact Prod.ext heq.1 (Prod.ext e1 e2))
        (Nat.pos_iff_ne_zero.mp hm0)
        (by
          intro i hi
          have := (Finset.mem_filter.mp hi).2
          simp only [Mf] at this
          rw [← this]; ring)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have htb : ∀ i ∈ Tup, (((t + 2) / k : ℕ) : ℝ) ≤ ((t + 2 : ℕ) : ℝ) / k :=
    fun _ _ => Nat.cast_div_le
  have hta : ∀ i ∈ Tup, (((A + 2) / k : ℕ) : ℝ) ≤ ((t + 2 : ℕ) : ℝ) / k := by
    intro _ _
    calc (((A + 2) / k : ℕ) : ℝ) ≤ ((A + 2 : ℕ) : ℝ) / k := Nat.cast_div_le
      _ ≤ ((t + 2 : ℕ) : ℝ) / k := by
          apply div_le_div_of_nonneg_right _ hk0.le
          exact_mod_cast Nat.add_le_add_right hAt 2
  have hb := hbv Tup Mf c₀ (fun _ => (t + 2) / k) _ _ hY2 hlev hM htb hmult
  have ha := hbv Tup Mf c₀ (fun _ => (A + 2) / k) _ _ hY2 hlev hM hta hmult
  calc ∑ i ∈ Tup, |∑ n ∈ Finset.Ioc A t, (if (i.1 * ∏ p ∈ i.2.1, p) ∣ n ∧
          (∏ p ∈ i.2.2, p) ∣ n + 2 ∧ n % 2 = 1 ∧ k ∣ n + 2 then
            ((μ ((n + 2) / k) : ℤ) : ℝ) else 0)|
      ≤ ∑ i ∈ Tup, (|∑ m ∈ (Finset.Icc 1 ((t + 2) / k)).filter (fun m => m % Mf i = c₀ i % Mf i),
              ((μ m : ℤ) : ℝ)|
          + |∑ m ∈ (Finset.Icc 1 ((A + 2) / k)).filter (fun m => m % Mf i = c₀ i % Mf i),
              ((μ m : ℤ) : ℝ)|) := Finset.sum_le_sum hc₀
    _ = ∑ i ∈ Tup, |∑ m ∈ (Finset.Icc 1 ((t + 2) / k)).filter (fun m => m % Mf i = c₀ i % Mf i),
              ((μ m : ℤ) : ℝ)|
          + ∑ i ∈ Tup, |∑ m ∈ (Finset.Icc 1 ((A + 2) / k)).filter
              (fun m => m % Mf i = c₀ i % Mf i), ((μ m : ℤ) : ℝ)| := Finset.sum_add_distrib
    _ ≤ K * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂
        + K * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂ := add_le_add hb ha
    _ = 2 * (K * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂) := by ring

/-- O termo principal do tipo I, por BVMoebius. -/
theorem TI_main (hBV : BVMoebius) {A₂ : ℝ} (hA₂ : 0 < A₂) :
    ∃ B K : ℝ, 0 < B ∧ 0 ≤ K ∧ ∀ {α x z Y Hm C₁ Qz : ℝ} {h : ℕ → ℝ} (S : Finset ℕ) (c : ℕ → ℝ)
      {Q₁ R A t : ℕ}, (∀ k : ℕ, Y ≤ k → h k = 0) → (∀ k, |h k| ≤ Hm) → (∀ q, |c q| ≤ C₁) →
      (∀ p ∈ S.biUnion (Pint α x), 2 < p ∧ Y ≤ p) → A ≤ t →
      (∀ q ∈ Finset.Icc 1 Q₁, ∀ T ∈ (Pz z).powerset.filter (fun T => T.card ≤ R),
        ∀ T' ∈ (S.biUnion (Pint α x)).powerset.filter (fun T => T.card ≤ R),
          ((2 * (q * ∏ p ∈ T, p) * ∏ p ∈ T', p : ℕ) : ℝ) ≤ Qz) →
      (∀ k ∈ Finset.Icc 1 ⌊Y⌋₊, (k : ℝ) < Y → 2 ≤ ((t + 2 : ℕ) : ℝ) / k ∧
        Qz ≤ Real.sqrt (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ B) →
      |∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
          ∑ T' ∈ (S.biUnion (Pint α x)).powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
            ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then
              gV h (n + 2) * (if n % 2 = 1 then 1 else 0) else 0)|
        ≤ Hm * C₁ * ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k : ℕ => (k : ℝ) < Y),
            2 * (K * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂) := by
  obtain ⟨B, K, hB, hK, hbv⟩ := aplica_BV hBV hA₂
  refine ⟨B, K, hB, hK, ?_⟩
  intro α x z Y Hm C₁ Qz h S c Q₁ R A t hY hH hc hPS hAt hMQ hlev
  set PS := S.biUnion (Pint α x) with hPSdef
  have hPSp : ∀ p ∈ PS, p.Prime ∧ 2 < p := by
    intro p hp
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    exact ⟨prime_of_mem_Pint hpj, (hPS p hp).1⟩
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hc 0)
  -- I(k, q, T, T')
  set I : ℕ → ℕ → Finset ℕ → Finset ℕ → ℝ := fun k q T T' =>
    ∑ n ∈ Finset.Ioc A t, (if (q * ∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 ∧ n % 2 = 1 ∧
      k ∣ n + 2 then ((μ ((n + 2) / k) : ℤ) : ℝ) else 0) with hIdef
  have hexp : ∀ q T T', ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then
        gV h (n + 2) * (if n % 2 = 1 then 1 else 0) else 0)
      = ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, h k * I k q T T' := by
    intro q T T'
    simp only [hIdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1 : q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2
    · rw [ite_eq_left h1, gV_expande hY (by omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h2 : n % 2 = 1
      · by_cases h3 : k ∣ n + 2
        · rw [ite_eq_left h3, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2, h3⟩]; ring
        · rw [ite_eq_right h3, ite_eq_right (show ¬ ((q * ∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 ∧
            n % 2 = 1 ∧ k ∣ n + 2) from fun h' => h3 h'.2.2.2)]; ring
      · rw [ite_eq_right h2, ite_eq_right (show ¬ ((q * ∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 ∧
            n % 2 = 1 ∧ k ∣ n + 2) from fun h' => h2 h'.2.2.1)]; ring
    · rw [ite_eq_right h1]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right (fun h' => h1 ⟨h'.1, h'.2.1⟩), mul_zero]
  -- cota por linhas
  have hlinha : ∀ k ∈ Finset.Icc 1 ⌊Y⌋₊, |h k| * ∑ q ∈ Finset.Icc 1 Q₁,
      ∑ T ∈ (Pz z).powerset with T.card ≤ R, ∑ T' ∈ PS.powerset with T'.card ≤ R, |I k q T T'|
      ≤ Hm * (if (k : ℝ) < Y then
          2 * (K * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂) else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hkY : (k : ℝ) < Y
    · rw [ite_eq_left hkY]
      have hkPS : ∀ p ∈ PS, ¬ p ∣ k := by
        intro p hp hd
        have := Nat.le_of_dvd (by omega) hd
        have : (p : ℝ) ≤ k := by exact_mod_cast this
        have := (hPS p hp).2
        linarith
      have hl := hlev k hk hkY
      have hb := linha_BV (fun {ι} => hbv (ι := ι)) PS hPSp hAt hk1 hkPS hMQ hl.1 hl.2
        (Q₁ := Q₁) (R := R) (z := z)
      exact mul_le_mul (hH k) hb (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) hHm
    · rw [ite_eq_right hkY, hY k (not_lt.mp hkY), abs_zero, zero_mul, mul_zero]
  calc _ ≤ ∑ q ∈ Finset.Icc 1 Q₁, |c q| * ∑ T ∈ (Pz z).powerset with T.card ≤ R,
          ∑ T' ∈ PS.powerset with T'.card ≤ R, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, |h k| * |I k q T T'| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T' _ => ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hexp]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
    _ ≤ ∑ q ∈ Finset.Icc 1 Q₁, C₁ * ∑ T ∈ (Pz z).powerset with T.card ≤ R,
          ∑ T' ∈ PS.powerset with T'.card ≤ R, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, |h k| * |I k q T T'| := by
        refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hc q) ?_
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    _ = C₁ * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, |h k| * ∑ q ∈ Finset.Icc 1 Q₁,
          ∑ T ∈ (Pz z).powerset with T.card ≤ R, ∑ T' ∈ PS.powerset with T'.card ≤ R,
            |I k q T T'| := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        calc ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card ≤ R,
              ∑ T' ∈ PS.powerset with T'.card ≤ R, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, |h k| * |I k q T T'|
            = ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card ≤ R,
                ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ T' ∈ PS.powerset with T'.card ≤ R, |h k| * |I k q T T'| :=
              Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun T _ => Finset.sum_comm
          _ = ∑ q ∈ Finset.Icc 1 Q₁, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
                ∑ T ∈ (Pz z).powerset with T.card ≤ R, ∑ T' ∈ PS.powerset with T'.card ≤ R,
                  |h k| * |I k q T T'| :=
              Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ ≤ C₁ * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, Hm * (if (k : ℝ) < Y then
          2 * (K * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlinha) hC₁
    _ = _ := by
        rw [← Finset.mul_sum, ← Finset.sum_filter]; ring

end CotaDoVazamento

#print axioms CotaDoVazamento.TI_bonf1
#print axioms CotaDoVazamento.TI_bonf2
#print axioms CotaDoVazamento.linha_BV
#print axioms CotaDoVazamento.TI_main
