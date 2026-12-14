/-
# Do padrão aos crivos, e das convoluções às somas de tipo I   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

O QUE ESTÁ PROVADO (sem hipótese)
  * `padrao_expande` : ψ_H = Σ_{G ⊆ H} (−1)^{|G|} · crivo_{G ∪ ([1,B]∖H)}.
  * `aV_LogZ_par`, `aVLe_Rz_par` : os coeficientes de tipo I se anulam em n par (z ≥ 2).
  * `conv_Rz_soma`  : Σ_{A<n≤t} ((c) * R_z)(n)·F(n) = Σ_q c(q) Σ_{A<n≤t, q | n} R_z(n/q)·F(n).
  * `conv_LogZ_soma`: Σ_{A<n≤t} (a * log·R_z)(n)·F(n) = Σ_{A<n≤t} ln n · w(n) − Σ_q a(q)·ln q·(…).
  * `abel_log`      : |Σ_{A<n≤B} ln n · w(n)| ≤ 2·ln B · max_t |Σ_{A<n≤t} w(n)|.
-/
import VazamentoTipoIRestos
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

/-! ## 1. O padrão como soma de crivos -/

theorem padrao_expande {α x : ℝ} {B : ℕ} {H : Finset ℕ} (hHB : H ⊆ Finset.Icc 1 B) (N : ℕ) :
    padrao α x B H N
      = ∑ G ∈ H.powerset, (-1 : ℝ) ^ G.card * crivo α x (G ∪ (Finset.Icc 1 B \ H)) N := by
  unfold padrao
  have h1 : ∏ j ∈ H, uu α x j N
      = ∑ G ∈ H.powerset, (-1 : ℝ) ^ G.card * ∏ j ∈ G, (1 - uu α x j N) := by
    have := Finset.prod_add (fun j => -(1 - uu α x j N)) (fun _ => (1 : ℝ)) H
    simp only [Finset.prod_const_one, mul_one] at this
    rw [show ∏ j ∈ H, uu α x j N = ∏ j ∈ H, (-(1 - uu α x j N) + 1) by
      refine Finset.prod_congr rfl fun j _ => by ring, this]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [Finset.prod_neg]
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hGH : G ⊆ H := Finset.mem_powerset.mp hG
  have hdisj : Disjoint G (Finset.Icc 1 B \ H) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact (Finset.mem_sdiff.mp hj').2 (hGH hj)
  unfold crivo
  rw [Finset.prod_union hdisj]
  ring

/-! ## 2. Os coeficientes de tipo I se anulam em n par -/

theorem Rz_par {z : ℝ} (hz : 2 ≤ z) {m : ℕ} (hm : 2 ∣ m) : Rz z m = 0 := by
  rw [Rz_apply, ite_eq_right]
  rintro ⟨hm0, h⟩
  have := h 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hm, hm0⟩)
  push_cast at this
  linarith

theorem aV_par {z W : ℝ} (hz : 2 ≤ z) {m : ℕ} (hm : 2 ∣ m) : aV z W m = 0 := by
  show (if (m : ℝ) ≤ W then nuZ z m else 0) = 0
  split_ifs
  · rw [nuZ_apply, Rz_par hz hm, mul_zero]
  · rfl

theorem LamLe_par {z W : ℝ} (hz : 2 ≤ z) {m : ℕ} (hm : 2 ∣ m) : LamLe z W m = 0 := by
  show (if (m : ℝ) ≤ W then LamZ z m else 0) = 0
  split_ifs
  · rw [LamZ_apply, Rz_par hz hm, mul_zero]
  · rfl

theorem conv_par {f g : ArithmeticFunction ℝ} (hf : ∀ m, 2 ∣ m → f m = 0)
    (hg : ∀ m, 2 ∣ m → g m = 0) {n : ℕ} (hn : 2 ∣ n) : (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← hp'] at hn
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hn with h | h
  · rw [hf _ h, zero_mul]
  · rw [hg _ h, mul_zero]

theorem aV_LogZ_par {z W : ℝ} (hz : 2 ≤ z) {n : ℕ} (hn : 2 ∣ n) : (aV z W * LogZ z) n = 0 :=
  conv_par (fun m hm => aV_par hz hm)
    (fun m hm => by rw [LogZ_apply, Rz_par hz hm, mul_zero]) hn

theorem aVLe_Rz_par {z W : ℝ} (hz : 2 ≤ z) {n : ℕ} (hn : 2 ∣ n) :
    (aV z W * LamLe z W * Rz z) n = 0 :=
  conv_par (fun m hm => conv_par (fun m' hm' => aV_par hz hm') (fun m' hm' => LamLe_par hz hm') hm)
    (fun m hm => Rz_par hz hm) hn

/-! ## 3. Convoluções como somas de tipo I -/

theorem conv_Rz_soma (c : ArithmeticFunction ℝ) (z : ℝ) (F : ℕ → ℝ) (A t Q₁ : ℕ) (htQ : t ≤ Q₁) :
    ∑ n ∈ Finset.Ioc A t, (c * Rz z) n * F n
      = ∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ n ∈ Finset.Ioc A t,
          (if q ∣ n then Rz z (n / q) * F n else 0) := by
  have e1 : ∀ n ∈ Finset.Ioc A t, (c * Rz z) n * F n
      = ∑ q ∈ Finset.Icc 1 Q₁, (if q ∣ n then c q * (Rz z (n / q) * F n) else 0) := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => c a * Rz z b),
      Finset.sum_mul, ← Finset.sum_filter]
    have hset : (Finset.Icc 1 Q₁).filter (· ∣ n) = n.divisors := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hq⟩; exact ⟨hq, hn0⟩
      · rintro ⟨hq, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hq (Nat.pos_of_ne_zero hn0),
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hq).trans
            ((Finset.mem_Ioc.mp hn).2.trans htQ)⟩, hq⟩
    rw [hset]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

theorem conv_LogZ_soma (a : ArithmeticFunction ℝ) (z : ℝ) (F : ℕ → ℝ) (A t Q₁ : ℕ) (htQ : t ≤ Q₁) :
    ∑ n ∈ Finset.Ioc A t, (a * LogZ z) n * F n
      = ∑ n ∈ Finset.Ioc A t, Real.log n * ∑ q ∈ Finset.Icc 1 Q₁,
          (if q ∣ n then a q * (Rz z (n / q) * F n) else 0)
        - ∑ q ∈ Finset.Icc 1 Q₁, (a q * Real.log q) * ∑ n ∈ Finset.Ioc A t,
          (if q ∣ n then Rz z (n / q) * F n else 0) := by
  have e1 : ∀ n ∈ Finset.Ioc A t, (a * LogZ z) n * F n
      = Real.log n * ∑ q ∈ Finset.Icc 1 Q₁, (if q ∣ n then a q * (Rz z (n / q) * F n) else 0)
        - ∑ q ∈ Finset.Icc 1 Q₁, (if q ∣ n then (a q * Real.log q) * (Rz z (n / q) * F n) else 0) := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a' b => a a' * LogZ z b),
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hset : (Finset.Icc 1 Q₁).filter (· ∣ n) = n.divisors := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hq⟩; exact ⟨hq, hn0⟩
      · rintro ⟨hq, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hq (Nat.pos_of_ne_zero hn0),
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hq).trans
            ((Finset.mem_Ioc.mp hn).2.trans htQ)⟩, hq⟩
    have e2 : ∑ q ∈ Finset.Icc 1 Q₁, (Real.log n * (if q ∣ n then a q * (Rz z (n / q) * F n) else 0)
        - (if q ∣ n then (a q * Real.log q) * (Rz z (n / q) * F n) else 0))
        = ∑ q ∈ (Finset.Icc 1 Q₁).filter (· ∣ n),
            (Real.log n * (a q * (Rz z (n / q) * F n)) - (a q * Real.log q) * (Rz z (n / q) * F n)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> ring
    rw [e2, hset]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Nat.mem_divisors.mp hq
    have hq0 : q ≠ 0 := by rintro rfl; exact hn0 (Nat.eq_zero_of_zero_dvd hq'.1)
    have hnq : n / q ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hq'.1) (Nat.pos_of_ne_zero hq0)
      omega
    rw [LogZ_apply]
    have hlog : Real.log ((n / q : ℕ) : ℝ) = Real.log n - Real.log q := by
      rw [Nat.cast_div hq'.1 (by exact_mod_cast hq0), Real.log_div (by exact_mod_cast hn0)
        (by exact_mod_cast hq0)]
    rw [hlog]
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

/-! ## 4. Soma parcial com o peso ln n -/

theorem abel_log (w : ℕ → ℝ) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) {M : ℝ}
    (hM : ∀ t ∈ Finset.Icc A B, |∑ n ∈ Finset.Ioc A t, w n| ≤ M) :
    |∑ n ∈ Finset.Ioc A B, Real.log n * w n| ≤ 2 * Real.log B * M := by
  set W : ℕ → ℝ := fun t => ∑ n ∈ Finset.Ioc A t, w n with hW
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM A (Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩))
  -- identidade de Abel
  have habel : ∀ C, A ≤ C → ∑ n ∈ Finset.Ioc A C, Real.log n * w n
      = Real.log C * W C - ∑ n ∈ Finset.Ico A C, (Real.log (n + 1) - Real.log n) * W n := by
    intro C hC
    induction C, hC using Nat.le_induction with
    | base => simp [hW]
    | succ C hC ih =>
      rw [Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hC]
      have : W (C + 1) = W C + w (C + 1) := by
        simp only [hW]; rw [Finset.sum_Ioc_succ_top (by omega)]
      rw [this]; push_cast; ring
  rw [habel B hAB]
  have hlogmono : ∀ n ∈ Finset.Ico A B, 0 ≤ Real.log (n + 1) - Real.log n := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hA.trans (Finset.mem_Ico.mp hn).1
    have := Real.log_le_log (by linarith) (by linarith : (n : ℝ) ≤ n + 1)
    linarith
  have htel : ∑ n ∈ Finset.Ico A B, (Real.log (n + 1) - Real.log n) = Real.log B - Real.log A := by
    have key : ∀ C, A ≤ C → ∑ n ∈ Finset.Ico A C, (Real.log ((n : ℝ) + 1) - Real.log n)
        = Real.log C - Real.log A := by
      intro C hC
      induction C, hC using Nat.le_induction with
      | base => simp
      | succ C hC ih =>
        rw [Finset.sum_Ico_succ_top hC, ih]; push_cast; ring
    exact key B hAB
  have hA0 : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast hA)
  have hB0 : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hA.trans hAB)
  calc |Real.log B * W B - ∑ n ∈ Finset.Ico A B, (Real.log (n + 1) - Real.log n) * W n|
      ≤ |Real.log B * W B| + |∑ n ∈ Finset.Ico A B, (Real.log (n + 1) - Real.log n) * W n| :=
        abs_sub _ _
    _ ≤ Real.log B * M + ∑ n ∈ Finset.Ico A B, (Real.log (n + 1) - Real.log n) * M := by
        apply add_le_add
        · rw [abs_mul, abs_of_nonneg hB0]
          exact mul_le_mul_of_nonneg_left (hM B (Finset.mem_Icc.mpr ⟨hAB, le_rfl⟩)) hB0
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          rw [abs_mul, abs_of_nonneg (hlogmono n hn)]
          exact mul_le_mul_of_nonneg_left (hM n (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hn).1,
            (Finset.mem_Ico.mp hn).2.le⟩)) (hlogmono n hn)
    _ = Real.log B * M + (Real.log B - Real.log A) * M := by rw [← Finset.sum_mul, htel]
    _ ≤ 2 * Real.log B * M := by nlinarith

end CotaDoVazamento

#print axioms CotaDoVazamento.padrao_expande
#print axioms CotaDoVazamento.aVLe_Rz_par
#print axioms CotaDoVazamento.conv_Rz_soma
#print axioms CotaDoVazamento.conv_LogZ_soma
#print axioms CotaDoVazamento.abel_log
