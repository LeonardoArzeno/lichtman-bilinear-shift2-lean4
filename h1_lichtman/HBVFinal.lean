/-
# BV para μ, parte 8: o peso τ₄ e BVMoebius provado   (15/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 15/12/2026: "BVMoebius é teorema de Murty–Vatwani (Prop. 3), mas não está formalizado
  aqui. faça". Último passo: o peso τ₄(q) por Cauchy–Schwarz e o enunciado `BVMoebius` de
  cota_vazamento (VazamentoTipoIBase), sem hipóteses.

DEFINIÇÕES
  gτ k d m = (τ(d)^k/d)·(τ(m)^k/m);   Hs N = Σ_{q≤N} 1/q;   Sτ N k = Σ_{q≤N} τ(q)^k/q.
  Eprog a t q = |Σ_{n ≤ t(q), n ≡ a(q) (q)} μ(n)|.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `card_prog_le`, `abs_prog_le`, `abs_prog_le_t` : #{n ≤ t : n ≡ c (q)} ≤ t/q + 1, logo
      |Σ_{n≤t, n≡a (q)} μ(n)| ≤ t/q + 1 e ≤ t.
  * `tau4_le_cube` : τ₄(m) ≤ τ(m)³;   `card_divisors_mul_le` : τ(mn) ≤ τ(m)·τ(n).
  * `sum_tau_pow_le` : Σ_{q≤N} τ(q)^k/q ≤ (Σ_{q≤N} 1/q)^{2^k}.
  * `tau4sq_le` : se E(q) ≤ 2Y/q, então Σ_{q≤N} τ₄(q)²·E(q) ≤ 2Y·(2 log Y)^{64}.
  * `bvMoebius_provado` : `CotaDoVazamento.BVMoebius`, isto é: para todo A > 0 existem B > 0 e
      K ≥ 0 tais que, para todo Y ≥ 2, todo Q ≤ √Y/(ln Y)^B e quaisquer a(q), t(q) ≤ Y,
        Σ_{q ≤ Q} τ₄(q)·|Σ_{n ≤ t(q), n ≡ a(q) (q)} μ(n)| ≤ K·Y/(ln Y)^A.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * O enunciado de BVMoebius e τ₄ são os de cota_vazamento/VazamentoTipoIBase (12/12/2026).
    A desigualdade de Cauchy–Schwarz é `Finset.sum_mul_sq_le_sq_mul_sq` (Mathlib);
    BV sem peso é `bv_sem_peso` (HBVSemPeso).
-/
import HBVSemPeso
import VazamentoTipoIBase
import Mathlib.Tactic

open Finset ArithmeticFunction

namespace BVMu

/-! ## 1. Contagem numa progressão -/

lemma card_prog_le {q : ℕ} (hq : 1 ≤ q) (c t : ℕ) :
    ((Icc 1 t).filter (fun n => n % q = c)).card ≤ t / q + 1 := by
  have hmaps : ∀ n ∈ (Icc 1 t).filter (fun n => n % q = c),
      n / q ∈ Finset.range (t / q + 1) := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2))
  have hinj : Set.InjOn (fun n => n / q) ((Icc 1 t).filter (fun n => n % q = c) : Set ℕ) := by
    intro n₁ h₁ n₂ h₂ heq
    rw [Finset.mem_coe, mem_filter] at h₁ h₂
    have e₁ := Nat.div_add_mod n₁ q
    have e₂ := Nat.div_add_mod n₂ q
    simp only at heq
    rw [← e₁, ← e₂, heq, h₁.2, h₂.2]
  calc _ ≤ (Finset.range (t / q + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = t / q + 1 := Finset.card_range _

lemma abs_prog_le {q : ℕ} (hq : 1 ≤ q) (a t : ℕ) :
    |∑ n ∈ (Icc 1 t).filter (fun n => n % q = a % q), (moebius n : ℝ)| ≤ (t : ℝ) / q + 1 := by
  calc _ ≤ ∑ n ∈ (Icc 1 t).filter (fun n => n % q = a % q), |(moebius n : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ (Icc 1 t).filter (fun n => n % q = a % q), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => by exact_mod_cast abs_moebius_le_one
    _ = (((Icc 1 t).filter (fun n => n % q = a % q)).card : ℝ) := by simp
    _ ≤ ((t / q + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (card_prog_le hq _ t)
    _ ≤ (t : ℝ) / q + 1 := by
        push_cast
        have : ((t / q : ℕ) : ℝ) ≤ (t : ℝ) / q := Nat.cast_div_le
        linarith

lemma abs_prog_le_t {q : ℕ} (a t : ℕ) :
    |∑ n ∈ (Icc 1 t).filter (fun n => n % q = a % q), (moebius n : ℝ)| ≤ t := by
  calc _ ≤ ∑ n ∈ (Icc 1 t).filter (fun n => n % q = a % q), |(moebius n : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ (Icc 1 t).filter (fun n => n % q = a % q), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => by exact_mod_cast abs_moebius_le_one
    _ = (((Icc 1 t).filter (fun n => n % q = a % q)).card : ℝ) := by simp
    _ ≤ ((Icc 1 t).card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    _ = t := by simp

/-! ## 2. Momentos da função divisor -/

lemma tau4_le_cube (m : ℕ) : (CotaDoVazamento.tau4 m : ℝ) ≤ (m.divisors.card : ℝ) ^ 3 := by
  have h : CotaDoVazamento.tau4 m ≤ m.divisors.card ^ 3 := by
    unfold CotaDoVazamento.tau4
    refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_product]; ring
  exact_mod_cast h

lemma card_divisors_mul_le (m n : ℕ) :
    (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc (m * n).divisors.card ≤ ((m.divisors ×ˢ n.divisors).image (fun p => p.1 * p.2)).card := by
        apply Finset.card_le_card
        intro d hd
        rw [Nat.mem_divisors] at hd
        obtain ⟨d₁, d₂, h₁, h₂, hd'⟩ := Nat.dvd_mul.mp hd.1
        exact Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨h₁, hm.ne'⟩, Nat.mem_divisors.mpr ⟨h₂, hn.ne'⟩⟩, hd'⟩
    _ ≤ (m.divisors ×ˢ n.divisors).card := Finset.card_image_le
    _ = m.divisors.card * n.divisors.card := Finset.card_product _ _

/-- A parcela produto usada na indução. -/
noncomputable def gτ (k d m : ℕ) : ℝ :=
  ((d.divisors.card : ℝ) ^ k / d) * ((m.divisors.card : ℝ) ^ k / m)

lemma gτ_nonneg (k d m : ℕ) : 0 ≤ gτ k d m := by
  unfold gτ
  exact mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
    (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))

/-- A soma harmônica até `N`. -/
noncomputable def Hs (N : ℕ) : ℝ := ∑ q ∈ Icc 1 N, (1 : ℝ) / q

/-- A soma `Σ_{q≤N} τ(q)^k/q`. -/
noncomputable def Sτ (N k : ℕ) : ℝ := ∑ q ∈ Icc 1 N, ((q.divisors.card : ℝ) ^ k) / q

lemma Sτ_nonneg (N k : ℕ) : 0 ≤ Sτ N k :=
  Finset.sum_nonneg fun q _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

lemma Sτ_zero (N : ℕ) : Sτ N 0 = Hs N := by
  unfold Sτ Hs
  exact Finset.sum_congr rfl fun q _ => by rw [pow_zero]

lemma termo_le_gτ (k : ℕ) {q : ℕ} (hq1 : 1 ≤ q) {d : ℕ} (hd : d ∈ q.divisors) :
    ((q.divisors.card : ℝ) ^ k) / q ≤ gτ k d (q / d) := by
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hm1 : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd hq1 hdq) hd1
  have hqeq : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
  have hτ : (q.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * ((q / d).divisors.card : ℝ) := by
    have h := card_divisors_mul_le d (q / d)
    rw [← hqeq] at h
    exact_mod_cast h
  have hτk : (q.divisors.card : ℝ) ^ k ≤
      (d.divisors.card : ℝ) ^ k * ((q / d).divisors.card : ℝ) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hτ k
  have hqr : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
    conv_lhs => rw [hqeq]
    push_cast; ring
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hm0 : (0 : ℝ) < ((q / d : ℕ) : ℝ) := by exact_mod_cast hm1
  unfold gτ
  rw [hqr]
  calc ((q.divisors.card : ℝ) ^ k) / ((d : ℝ) * ((q / d : ℕ) : ℝ))
      ≤ ((d.divisors.card : ℝ) ^ k * ((q / d).divisors.card : ℝ) ^ k) /
          ((d : ℝ) * ((q / d : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hτk (mul_pos hd0 hm0).le
    _ = ((d.divisors.card : ℝ) ^ k / d) * (((q / d).divisors.card : ℝ) ^ k / ((q / d : ℕ) : ℝ)) := by
        rw [mul_div_mul_comm]

lemma Sτ_succ_le (N k : ℕ) : Sτ N (k + 1) ≤ Sτ N k ^ 2 := by
  have hpt : ∀ q ∈ Icc 1 N, ((q.divisors.card : ℝ) ^ (k + 1)) / q ≤
      ∑ d ∈ q.divisors, gτ k d (q / d) := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hsplit : ((q.divisors.card : ℝ) ^ (k + 1)) / q =
        ∑ _d ∈ q.divisors, ((q.divisors.card : ℝ) ^ k) / q := by
      rw [Finset.sum_const, nsmul_eq_mul, pow_succ]; ring
    rw [hsplit]
    exact Finset.sum_le_sum fun d hd => termo_le_gτ k hq1 hd
  calc Sτ N (k + 1) ≤ ∑ q ∈ Icc 1 N, ∑ d ∈ q.divisors, gτ k d (q / d) := Finset.sum_le_sum hpt
    _ = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), gτ k d m := sum_divisors_reindex N (gτ k)
    _ ≤ ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 N, gτ k d m :=
        Finset.sum_le_sum fun d _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.div_le_self N d)) fun m _ _ => gτ_nonneg k d m
    _ = Sτ N k * Sτ N k := by
        unfold Sτ gτ; rw [Finset.sum_mul_sum]
    _ = Sτ N k ^ 2 := by ring

/-- `Σ_{q≤N} τ(q)^k/q ≤ (Σ_{q≤N} 1/q)^{2^k}`. -/
lemma sum_tau_pow_le (N : ℕ) : ∀ k : ℕ, Sτ N k ≤ Hs N ^ (2 ^ k)
  | 0 => by rw [Sτ_zero, pow_zero, pow_one]
  | k + 1 => by
    calc Sτ N (k + 1) ≤ Sτ N k ^ 2 := Sτ_succ_le N k
      _ ≤ (Hs N ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ (Sτ_nonneg N k) (sum_tau_pow_le N k) 2
      _ = Hs N ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

/-! ## 3. BVMoebius -/

/-- O erro na progressão `q`. -/
noncomputable def Eprog (a t : ℕ → ℕ) (q : ℕ) : ℝ :=
  |∑ n ∈ (Finset.Icc 1 (t q)).filter (fun n => n % q = a q % q), (moebius n : ℝ)|

lemma Hs_nonneg (N : ℕ) : 0 ≤ Hs N :=
  Finset.sum_nonneg fun q _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

lemma Hs_le {N : ℕ} {Y : ℝ} (hNY : (N : ℝ) ≤ Y) (hL : 1 ≤ Real.log Y) :
    Hs N ≤ 2 * Real.log Y := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0]; unfold Hs; simp; linarith
  · have h := Nat.sum_Icc_inv_le_log_add_one hpos
    have hlog := Real.log_le_log (by exact_mod_cast hpos) hNY
    calc Hs N = ∑ q ∈ Finset.Icc 1 N, ((q : ℝ))⁻¹ := by
          unfold Hs; exact Finset.sum_congr rfl fun q _ => one_div _
      _ ≤ Real.log N + 1 := h
      _ ≤ 2 * Real.log Y := by linarith

/-- A parte com `τ₄²`: `Σ_{q≤N} τ₄(q)²·E(q) ≤ 2Y·(2 log Y)^{64}` quando `E(q) ≤ 2Y/q`. -/
lemma tau4sq_le {N : ℕ} {Y : ℝ} (hY0 : 0 < Y) (hNY : (N : ℝ) ≤ Y) (hL : 1 ≤ Real.log Y)
    (E : ℕ → ℝ) (hE : ∀ q ∈ Finset.Icc 1 N, E q ≤ 2 * Y / q) :
    ∑ q ∈ Finset.Icc 1 N, (CotaDoVazamento.tau4 q : ℝ) ^ 2 * E q ≤
      2 * Y * (2 * Real.log Y) ^ 64 := by
  calc ∑ q ∈ Finset.Icc 1 N, (CotaDoVazamento.tau4 q : ℝ) ^ 2 * E q
      ≤ ∑ q ∈ Finset.Icc 1 N, (CotaDoVazamento.tau4 q : ℝ) ^ 2 * (2 * Y / q) :=
        Finset.sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_left (hE q hq) (pow_nonneg (Nat.cast_nonneg _) 2)
    _ ≤ ∑ q ∈ Finset.Icc 1 N, ((q.divisors.card : ℝ) ^ 6) * (2 * Y / q) :=
        Finset.sum_le_sum fun q _ => by
          refine mul_le_mul_of_nonneg_right ?_
            (div_nonneg (by linarith) (Nat.cast_nonneg _))
          calc (CotaDoVazamento.tau4 q : ℝ) ^ 2 ≤ ((q.divisors.card : ℝ) ^ 3) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (tau4_le_cube q) 2
            _ = (q.divisors.card : ℝ) ^ 6 := by ring
    _ = 2 * Y * Sτ N 6 := by
        unfold Sτ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    _ ≤ 2 * Y * Hs N ^ (2 ^ 6) :=
        mul_le_mul_of_nonneg_left (sum_tau_pow_le N 6) (by linarith)
    _ ≤ 2 * Y * (2 * Real.log Y) ^ 64 := by
        have h : Hs N ^ (2 ^ 6) ≤ (2 * Real.log Y) ^ 64 := by
          rw [show (2 : ℕ) ^ 6 = 64 by norm_num]
          exact pow_le_pow_left₀ (Hs_nonneg N) (Hs_le hNY hL) 64
        exact mul_le_mul_of_nonneg_left h (by linarith)

set_option maxRecDepth 8000 in
/-- A conta final do caso principal. -/
lemma arith_final {Y L K A S₁ S₂ T : ℝ} (hY0 : 0 < Y) (hL1 : 1 ≤ L) (hK : 0 ≤ K)
    (hT0 : 0 ≤ T) (hS₁ : S₁ ≤ 2 * Y * (2 * L) ^ 64) (hS₂ : S₂ ≤ K * Y / L ^ (2 * A + 64))
    (hS₂0 : 0 ≤ S₂) (hCS : T ^ 2 ≤ S₁ * S₂) :
    T ≤ Real.sqrt (2 ^ 65 * K) * Y / L ^ A := by
  have hL0 : 0 < L := by linarith
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have hL64 : 0 < L ^ 64 := by positivity
  have hLL : L ^ (2 * A + 64) = (L ^ A) ^ 2 * L ^ 64 := by
    rw [← Real.rpow_natCast (L ^ A) 2, ← Real.rpow_mul hL0.le,
      ← Real.rpow_natCast L 64, ← Real.rpow_add hL0]
    have he : A * ((2 : ℕ) : ℝ) + ((64 : ℕ) : ℝ) = 2 * A + 64 := by push_cast; ring
    rw [he]
  have hS₁0 : 0 ≤ 2 * Y * (2 * L) ^ 64 := by positivity
  have hsq : T ^ 2 ≤ (Real.sqrt (2 ^ 65 * K) * Y / L ^ A) ^ 2 := by
    calc T ^ 2 ≤ S₁ * S₂ := hCS
      _ ≤ (2 * Y * (2 * L) ^ 64) * (K * Y / L ^ (2 * A + 64)) :=
          mul_le_mul hS₁ hS₂ hS₂0 hS₁0
      _ = (Real.sqrt (2 ^ 65 * K) * Y / L ^ A) ^ 2 := by
          rw [hLL, div_pow, mul_pow (Real.sqrt (2 ^ 65 * K)) Y 2,
            Real.sq_sqrt (by positivity)]
          field_simp
  exact (pow_le_pow_iff_left₀ hT0 (by positivity) (by norm_num : 2 ≠ 0)).mp hsq

/-- **BVMoebius provado**: Bombieri–Vinogradov para μ com peso τ₄ (Lichtman, Lema 5.4;
Murty–Vatwani, Prop. 3). -/
theorem bvMoebius_provado : CotaDoVazamento.BVMoebius := by
  intro A hA
  obtain ⟨B, K, hB, hK, hbv⟩ := bv_sem_peso (2 * A + 64) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ₁0 : 0 ≤ Real.sqrt (Real.exp 1) / (Real.log 2) ^ B := by positivity
  refine ⟨B, Real.sqrt (2 ^ 65 * K) + (Real.sqrt (Real.exp 1) / (Real.log 2) ^ B) ^ 4, hB,
    by positivity, fun Y hY Q hQ a t htY => ?_⟩
  change ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (CotaDoVazamento.tau4 q : ℝ) * Eprog a t q ≤ _
  have hY0 : 0 < Y := by linarith
  have hLY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hE0 : ∀ q, 0 ≤ Eprog a t q := fun q => abs_nonneg _
  have hLA : 0 < (Real.log Y) ^ A := Real.rpow_pos_of_pos hLY _
  have hnn : 0 ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (CotaDoVazamento.tau4 q : ℝ) * Eprog a t q :=
    Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (hE0 q)
  by_cases hbig : Real.exp 1 ≤ Y
  · have hL1 : 1 ≤ Real.log Y := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hbig
    have hLB : 1 ≤ (Real.log Y) ^ B := Real.one_le_rpow hL1 hB.le
    have hQsq : Q ≤ Real.sqrt Y := hQ.trans (div_le_self (Real.sqrt_nonneg _) hLB)
    have hsqY : Real.sqrt Y ≤ Y := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hQ'Y : ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Y := by
      rcases le_or_gt Q 0 with hQ0 | hQ0
      · rw [Nat.floor_of_nonpos hQ0]; simp; linarith
      · exact (Nat.floor_le hQ0.le).trans (hQsq.trans hsqY)
    have hE2 : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, Eprog a t q ≤ 2 * Y / q := by
      intro q hq
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      have hqY : (q : ℝ) ≤ Y := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hQ'Y
      have h1 := abs_prog_le hq1 (a q) (t q)
      have h2 : (t q : ℝ) / q ≤ Y / q := div_le_div_of_nonneg_right (htY q) hq0.le
      have h3 : (1 : ℝ) ≤ Y / q := by rw [le_div_iff₀ hq0]; linarith
      calc Eprog a t q ≤ (t q : ℝ) / q + 1 := h1
        _ ≤ Y / q + Y / q := by linarith
        _ = 2 * Y / q := by ring
    have hS₁ := tau4sq_le hY0 hQ'Y hL1 (Eprog a t) hE2
    have hS₂ : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Eprog a t q ≤
        K * Y / (Real.log Y) ^ (2 * A + 64) := hbv Y hY Q hQ a t htY
    have hCS : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (CotaDoVazamento.tau4 q : ℝ) * Eprog a t q) ^ 2 ≤
        (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (CotaDoVazamento.tau4 q : ℝ) ^ 2 * Eprog a t q) *
          ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Eprog a t q := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 ⌊Q⌋₊)
        (fun q => (CotaDoVazamento.tau4 q : ℝ) * Real.sqrt (Eprog a t q))
        (fun q => Real.sqrt (Eprog a t q))
      have e1 : ∀ q, (CotaDoVazamento.tau4 q : ℝ) * Real.sqrt (Eprog a t q) *
          Real.sqrt (Eprog a t q) = (CotaDoVazamento.tau4 q : ℝ) * Eprog a t q := fun q => by
        rw [mul_assoc, Real.mul_self_sqrt (hE0 q)]
      have e2 : ∀ q, ((CotaDoVazamento.tau4 q : ℝ) * Real.sqrt (Eprog a t q)) ^ 2 =
          (CotaDoVazamento.tau4 q : ℝ) ^ 2 * Eprog a t q := fun q => by
        rw [mul_pow, Real.sq_sqrt (hE0 q)]
      have e3 : ∀ q, Real.sqrt (Eprog a t q) ^ 2 = Eprog a t q := fun q =>
        Real.sq_sqrt (hE0 q)
      rw [Finset.sum_congr rfl fun q _ => e1 q, Finset.sum_congr rfl fun q _ => e2 q,
        Finset.sum_congr rfl fun q _ => e3 q] at h
      exact h
    have hfin := arith_final hY0 hL1 hK hnn hS₁ hS₂
      (Finset.sum_nonneg fun q _ => hE0 q) hCS
    calc _ ≤ Real.sqrt (2 ^ 65 * K) * Y / (Real.log Y) ^ A := hfin
      _ ≤ (Real.sqrt (2 ^ 65 * K) + (Real.sqrt (Real.exp 1) / (Real.log 2) ^ B) ^ 4) * Y /
            (Real.log Y) ^ A := by
          have h1 : Real.sqrt (2 ^ 65 * K) ≤
              Real.sqrt (2 ^ 65 * K) + (Real.sqrt (Real.exp 1) / (Real.log 2) ^ B) ^ 4 :=
            le_add_of_nonneg_right (by positivity)
          have h2 : 0 ≤ Y / (Real.log Y) ^ A := by positivity
          calc Real.sqrt (2 ^ 65 * K) * Y / (Real.log Y) ^ A
              = Real.sqrt (2 ^ 65 * K) * (Y / (Real.log Y) ^ A) := by ring
            _ ≤ (Real.sqrt (2 ^ 65 * K) + (Real.sqrt (Real.exp 1) / (Real.log 2) ^ B) ^ 4) *
                  (Y / (Real.log Y) ^ A) := mul_le_mul_of_nonneg_right h1 h2
            _ = _ := by ring
  · have hsmall : Y < Real.exp 1 := not_le.mp hbig
    set Q₁ : ℝ := Real.sqrt (Real.exp 1) / (Real.log 2) ^ B with hQ₁
    have hlogY1 : Real.log Y < 1 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log hY0 hsmall
    have hLA1 : (Real.log Y) ^ A ≤ 1 := Real.rpow_le_one hLY.le hlogY1.le hA.le
    have hQ1 : ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Q₁ := by
      rcases le_or_gt Q 0 with hQ0 | hQ0
      · rw [Nat.floor_of_nonpos hQ0]; simp; positivity
      · have hl2 : (Real.log 2) ^ B ≤ (Real.log Y) ^ B :=
          Real.rpow_le_rpow hlog2.le (Real.log_le_log (by norm_num) hY) hB.le
        calc ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Q := Nat.floor_le hQ0.le
          _ ≤ Real.sqrt Y / (Real.log Y) ^ B := hQ
          _ ≤ Real.sqrt (Real.exp 1) / (Real.log Y) ^ B :=
              div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hsmall.le) (by positivity)
          _ ≤ Q₁ := div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
              (Real.rpow_pos_of_pos hlog2 _) hl2
    have hpt : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        (CotaDoVazamento.tau4 q : ℝ) * Eprog a t q ≤ Q₁ ^ 3 * Y := by
      intro q hq
      have hqQ : (q : ℝ) ≤ Q₁ := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hQ1
      have hτ : (CotaDoVazamento.tau4 q : ℝ) ≤ Q₁ ^ 3 := by
        calc (CotaDoVazamento.tau4 q : ℝ) ≤ (q.divisors.card : ℝ) ^ 3 := tau4_le_cube q
          _ ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast Nat.card_divisors_le_self q) 3
          _ ≤ Q₁ ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqQ 3
      have hEq : Eprog a t q ≤ Y := (abs_prog_le_t (a q) (t q)).trans (htY q)
      exact mul_le_mul hτ hEq (hE0 q) (by positivity)
    calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (CotaDoVazamento.tau4 q : ℝ) * Eprog a t q
        ≤ ∑ _q ∈ Finset.Icc 1 ⌊Q⌋₊, Q₁ ^ 3 * Y := Finset.sum_le_sum hpt
      _ = (⌊Q⌋₊ : ℝ) * (Q₁ ^ 3 * Y) := by simp
      _ ≤ Q₁ * (Q₁ ^ 3 * Y) := mul_le_mul_of_nonneg_right hQ1 (by positivity)
      _ = Q₁ ^ 4 * Y := by ring
      _ ≤ (Real.sqrt (2 ^ 65 * K) + Q₁ ^ 4) * Y := by
          have : Q₁ ^ 4 ≤ Real.sqrt (2 ^ 65 * K) + Q₁ ^ 4 :=
            le_add_of_nonneg_left (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right this hY0.le
      _ ≤ (Real.sqrt (2 ^ 65 * K) + Q₁ ^ 4) * Y / (Real.log Y) ^ A := by
          rw [le_div_iff₀ hLA]
          exact mul_le_of_le_one_right (by positivity) hLA1

end BVMu

#print axioms BVMu.sum_tau_pow_le
#print axioms BVMu.bvMoebius_provado
