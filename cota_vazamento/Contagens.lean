/-
# Contagens elementares para a cota do vazamento   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".
  Contagens usadas no Cauchy–Schwarz (6.10) de Lichtman e nos restos.

O QUE ESTÁ PROVADO (sem hipótese)
  * `card_dvd_mul_add_le` : #{n ∈ (a, b] : D | m·n + c} ≤ (b − a)·mdc(D, m)/D + 2.
  * `card_dvd_mul_add_two_le` : #{n ∈ (a, b] : D | m·n + 2} ≤ 2(b − a)/D + 2.
  * `harm_le` : Σ_{k ≤ K} 1/k ≤ 1 + ln K.
  * `soma_inv_mmc` : Σ_{k₁, k₂ ≤ K} 1/mmc(k₁, k₂) ≤ (1 + ln K)³.
  * `soma_tau_quad` : Σ_{q ≤ Q} #{k | q : k ≤ K}² ≤ Q·(1 + ln K)³.
  * `soma_inv_quad_le` : Σ_{n ∈ S} 1/n² ≤ 1/P se todo n ∈ S é > P ≥ 1.
-/
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

namespace CotaDoVazamento

/-! ## 1. Progressões -/

/-- Os `n` de `(a, b]` com `D | m·n + c` estão numa só classe módulo `D / mdc(D, m)`. -/
theorem card_dvd_mul_add_le (a b D m c : ℕ) (hD : 0 < D) :
    (((Finset.Ioc a b).filter (fun n => D ∣ m * n + c)).card : ℝ)
      ≤ ((b - a : ℕ) : ℝ) * (Nat.gcd D m : ℝ) / D + 2 := by
  set S := (Finset.Ioc a b).filter (fun n => D ∣ m * n + c) with hS
  set g := Nat.gcd D m with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left m hD
  set D' := D / g with hD'
  have hDg : D' * g = D := Nat.div_mul_cancel (Nat.gcd_dvd_left D m)
  have hD'0 : 0 < D' := Nat.div_pos (Nat.le_of_dvd hD (Nat.gcd_dvd_left D m)) hg0
  rcases S.eq_empty_or_nonempty with hE | ⟨n₀, hn₀⟩
  · rw [hE, Finset.card_empty, Nat.cast_zero]; positivity
  -- todos os elementos são congruentes a n₀ módulo D'
  have hcong : ∀ n ∈ S, n % D' = n₀ % D' := by
    intro n hn
    have h1 := (Finset.mem_filter.mp hn).2
    have h0 := (Finset.mem_filter.mp hn₀).2
    have hcop : Nat.Coprime D' (m / g) := Nat.coprime_div_gcd_div_gcd hg0
    have key : ∀ u v : ℕ, D ∣ m * u + c → D ∣ m * v + c → u ≤ v → D' ∣ v - u := by
      intro u v hu hv huv
      have hdiff : D ∣ m * (v - u) := by
        have : m * (v - u) = (m * v + c) - (m * u + c) := by
          rw [Nat.mul_sub]; omega
        rw [this]; exact Nat.dvd_sub hv hu
      have hm : m = (m / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right D m)).symm
      rw [← hDg] at hdiff
      rw [hm, mul_comm (m / g) g, mul_assoc] at hdiff
      have : D' ∣ (m / g) * (v - u) :=
        Nat.dvd_of_mul_dvd_mul_left hg0 (by rw [mul_comm D' g] at hdiff; exact hdiff)
      exact hcop.dvd_of_dvd_mul_left this
    rcases le_total n₀ n with h | h
    · exact ((Nat.modEq_iff_dvd' h).mpr (key n₀ n h0 h1 h)).symm
    · exact (Nat.modEq_iff_dvd' h).mpr (key n n₀ h1 h0 h)
  -- a divisão por D' é injetiva em S
  have hinj : Set.InjOn (fun n => n / D') S := by
    intro u hu v hv huv
    have := hcong u hu
    have := hcong v hv
    simp only at huv
    rw [← Nat.div_add_mod u D', ← Nat.div_add_mod v D', huv]
    omega
  have himg : S.image (fun n => n / D') ⊆ Finset.Icc (a / D') (b / D') := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right this.1.le, Nat.div_le_div_right this.2⟩
  have hcard : S.card ≤ b / D' + 1 - a / D' := by
    rw [← Finset.card_image_of_injOn hinj]
    calc (S.image (fun n => n / D')).card ≤ (Finset.Icc (a / D') (b / D')).card :=
          Finset.card_le_card himg
      _ = b / D' + 1 - a / D' := Nat.card_Icc _ _
  have hab : a ≤ b := by
    have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₀).1; omega
  -- passagem aos reais
  have hD'r : (0 : ℝ) < D' := by exact_mod_cast hD'0
  have h1 : ((b / D' : ℕ) : ℝ) ≤ (b : ℝ) / D' := Nat.cast_div_le
  have h2 : (a : ℝ) / D' - 1 ≤ ((a / D' : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add hD'0 (a := a)
    rw [div_sub_one hD'r.ne', div_le_iff₀ hD'r]
    have : (a : ℝ) < (a / D' : ℕ) * D' + D' := by exact_mod_cast this
    linarith
  have hle : a / D' ≤ b / D' + 1 := by
    have := Nat.div_le_div_right (c := D') hab; omega
  have h3 : ((S.card : ℕ) : ℝ) ≤ (b : ℝ) / D' + 1 - ((a : ℝ) / D' - 1) := by
    have : ((S.card : ℕ) : ℝ) ≤ ((b / D' + 1 - a / D' : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub hle] at this
    push_cast at this
    linarith
  have hsub : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := by rw [Nat.cast_sub hab]
  have hgr : (D : ℝ) = (D' : ℝ) * g := by rw [← hDg]; push_cast; ring
  have hgr0 : (0 : ℝ) < g := by exact_mod_cast hg0
  rw [hsub, hgr]
  have e : ((b : ℝ) - a) * g / (D' * g) = ((b : ℝ) - a) / D' := by
    field_simp
  rw [e]
  have e2 : (b : ℝ) / D' + 1 - ((a : ℝ) / D' - 1) = ((b : ℝ) - a) / D' + 2 := by ring
  linarith

/-- Com `c = 2`: o mdc divide 2. -/
theorem card_dvd_mul_add_two_le (a b D m : ℕ) (hD : 0 < D) :
    (((Finset.Ioc a b).filter (fun n => D ∣ m * n + 2)).card : ℝ)
      ≤ 2 * ((b - a : ℕ) : ℝ) / D + 2 := by
  rcases ((Finset.Ioc a b).filter (fun n => D ∣ m * n + 2)).eq_empty_or_nonempty with hE | ⟨n₀, hn₀⟩
  · rw [hE, Finset.card_empty, Nat.cast_zero]; positivity
  have hg2 : Nat.gcd D m ∣ 2 := by
    have h0 := (Finset.mem_filter.mp hn₀).2
    have h1 : Nat.gcd D m ∣ m * n₀ + 2 := (Nat.gcd_dvd_left D m).trans h0
    have h2 : Nat.gcd D m ∣ m * n₀ := (Nat.gcd_dvd_right D m).trans (dvd_mul_right m n₀)
    exact (Nat.dvd_add_right h2).mp h1
  have hg : (Nat.gcd D m : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd (by norm_num) hg2
  have h := card_dvd_mul_add_le a b D m 2 hD
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have : ((b - a : ℕ) : ℝ) * (Nat.gcd D m : ℝ) / D ≤ 2 * ((b - a : ℕ) : ℝ) / D := by
    apply div_le_div_of_nonneg_right _ hD0.le
    have : (0 : ℝ) ≤ ((b - a : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

/-! ## 2. Somas harmônicas -/

theorem harm_le (K : ℕ) : ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) ≤ 1 + Real.log K := by
  have h := harmonic_le_one_add_log K
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

theorem log_nonneg_nat (K : ℕ) : 0 ≤ Real.log (K : ℝ) := by
  rcases Nat.eq_zero_or_pos K with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
  · exact Real.log_nonneg (by exact_mod_cast h)

/-- `Σ_{k ≤ K, e | k} 1/k ≤ (1/e)(1 + ln K)`. -/
theorem soma_inv_multiplos (K e : ℕ) (he : 1 ≤ e) :
    ∑ k ∈ (Finset.Icc 1 K).filter (fun k => e ∣ k), (1 / (k : ℝ))
      ≤ (1 / (e : ℝ)) * (1 + Real.log K) := by
  have hset : (Finset.Icc 1 K).filter (fun k => e ∣ k) = (Finset.Icc 1 (K / e)).image (e * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with hj | hj
        · rw [hj, mul_zero] at h1; omega
        · exact hj
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h2)
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩, dvd_mul_right e j⟩
      have := (Nat.le_div_iff_mul_le (by omega)).mp h2
      rw [mul_comm]; exact this
  rw [hset, Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  calc ∑ j ∈ Finset.Icc 1 (K / e), (1 / ((e * j : ℕ) : ℝ))
      = (1 / (e : ℝ)) * ∑ j ∈ Finset.Icc 1 (K / e), (1 / (j : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; field_simp
    _ ≤ (1 / (e : ℝ)) * ∑ j ∈ Finset.Icc 1 K, (1 / (j : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Icc_subset_Icc le_rfl (Nat.div_le_self K e)
        · intro j _ _; positivity
    _ ≤ (1 / (e : ℝ)) * (1 + Real.log K) :=
        mul_le_mul_of_nonneg_left (harm_le K) (by positivity)

/-- `Σ_{k₁, k₂ ≤ K} 1/mmc(k₁, k₂) ≤ (1 + ln K)³`. -/
theorem soma_inv_mmc (K : ℕ) :
    ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K, (1 / (Nat.lcm k₁ k₂ : ℝ))
      ≤ (1 + Real.log K) ^ 3 := by
  have hL := log_nonneg_nat K
  -- 1/mmc ≤ Σ_{e | k₁, e | k₂} e/(k₁ k₂)
  have step1 : ∀ k₁ ∈ Finset.Icc 1 K, ∀ k₂ ∈ Finset.Icc 1 K,
      (1 / (Nat.lcm k₁ k₂ : ℝ))
        ≤ ∑ e ∈ Finset.Icc 1 K, (if e ∣ k₁ ∧ e ∣ k₂ then (e : ℝ) / ((k₁ : ℝ) * k₂) else 0) := by
    intro k₁ hk₁ k₂ hk₂
    have h1 := (Finset.mem_Icc.mp hk₁)
    have h2 := (Finset.mem_Icc.mp hk₂)
    set g := Nat.gcd k₁ k₂
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left k₂ (by omega)
    have hgK : g ≤ K := (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k₁ k₂)).trans h1.2
    have hgl : (g : ℝ) * Nat.lcm k₁ k₂ = (k₁ : ℝ) * k₂ := by
      exact_mod_cast Nat.gcd_mul_lcm k₁ k₂
    have hl0 : (0 : ℝ) < Nat.lcm k₁ k₂ := by
      exact_mod_cast Nat.lcm_pos (by omega) (by omega)
    have hk0 : (0 : ℝ) < (k₁ : ℝ) * k₂ := by
      have : (0 : ℝ) < k₁ := by exact_mod_cast (show 0 < k₁ by omega)
      have : (0 : ℝ) < k₂ := by exact_mod_cast (show 0 < k₂ by omega)
      positivity
    have hterm : (1 / (Nat.lcm k₁ k₂ : ℝ)) = (g : ℝ) / ((k₁ : ℝ) * k₂) := by
      rw [← hgl]; field_simp
    rw [hterm]
    have hmem : g ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hg1, hgK⟩
    have : (if g ∣ k₁ ∧ g ∣ k₂ then (g : ℝ) / ((k₁ : ℝ) * k₂) else 0)
        = (g : ℝ) / ((k₁ : ℝ) * k₂) := by
      rw [ite_eq_left ⟨Nat.gcd_dvd_left k₁ k₂, Nat.gcd_dvd_right k₁ k₂⟩]
    rw [← this]
    exact Finset.single_le_sum (f := fun e => if e ∣ k₁ ∧ e ∣ k₂ then (e : ℝ) / ((k₁ : ℝ) * k₂)
      else 0) (fun e _ => by split_ifs <;> positivity) hmem
  calc ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K, (1 / (Nat.lcm k₁ k₂ : ℝ))
      ≤ ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K, ∑ e ∈ Finset.Icc 1 K,
          (if e ∣ k₁ ∧ e ∣ k₂ then (e : ℝ) / ((k₁ : ℝ) * k₂) else 0) :=
        Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => step1 k₁ hk₁ k₂ hk₂
    _ = ∑ e ∈ Finset.Icc 1 K, ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
          (if e ∣ k₁ ∧ e ∣ k₂ then (e : ℝ) / ((k₁ : ℝ) * k₂) else 0) := by
        calc ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K, ∑ e ∈ Finset.Icc 1 K,
              (if e ∣ k₁ ∧ e ∣ k₂ then (e : ℝ) / ((k₁ : ℝ) * k₂) else 0)
            = ∑ k₁ ∈ Finset.Icc 1 K, ∑ e ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
              (if e ∣ k₁ ∧ e ∣ k₂ then (e : ℝ) / ((k₁ : ℝ) * k₂) else 0) :=
              Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = ∑ e ∈ Finset.Icc 1 K, (e : ℝ) *
          ((∑ k ∈ (Finset.Icc 1 K).filter (fun k => e ∣ k), (1 / (k : ℝ))) *
            (∑ k ∈ (Finset.Icc 1 K).filter (fun k => e ∣ k), (1 / (k : ℝ)))) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases ha : e ∣ a <;> by_cases hb : e ∣ b <;> simp [ha, hb]
        field_simp
    _ ≤ ∑ e ∈ Finset.Icc 1 K, (e : ℝ) *
          (((1 / (e : ℝ)) * (1 + Real.log K)) * ((1 / (e : ℝ)) * (1 + Real.log K))) := by
        refine Finset.sum_le_sum fun e he => ?_
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
        have hs := soma_inv_multiplos K e he1
        have hs0 : 0 ≤ ∑ k ∈ (Finset.Icc 1 K).filter (fun k => e ∣ k), (1 / (k : ℝ)) :=
          Finset.sum_nonneg fun k _ => by positivity
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg e)
        exact mul_le_mul hs hs hs0 (le_trans hs0 hs)
    _ = (1 + Real.log K) ^ 2 * ∑ e ∈ Finset.Icc 1 K, (1 / (e : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have he0 : (0 : ℝ) < e := by exact_mod_cast (Finset.mem_Icc.mp he).1
        field_simp
    _ ≤ (1 + Real.log K) ^ 2 * (1 + Real.log K) :=
        mul_le_mul_of_nonneg_left (harm_le K) (by positivity)
    _ = (1 + Real.log K) ^ 3 := by ring

/-- `Σ_{q ≤ Q} #{k | q : k ≤ K}² ≤ Q·(1 + ln K)³`. -/
theorem soma_tau_quad (Q K : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((((q.divisors.filter (· ≤ K)).card : ℕ) : ℝ)) ^ 2
      ≤ (Q : ℝ) * (1 + Real.log K) ^ 3 := by
  have hcard : ∀ q ∈ Finset.Icc 1 Q, ((((q.divisors.filter (· ≤ K)).card : ℕ) : ℝ)) ^ 2
      = ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
          (if Nat.lcm k₁ k₂ ∣ q then (1 : ℝ) else 0) := by
    intro q hq
    have hq1 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
    have e : q.divisors.filter (· ≤ K) = (Finset.Icc 1 K).filter (· ∣ q) := by
      ext k
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd, _⟩, hk⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq1), hk⟩, hd⟩
      · rintro ⟨⟨_, hk⟩, hd⟩; exact ⟨⟨hd, hq1⟩, hk⟩
    have e1 : (((q.divisors.filter (· ≤ K)).card : ℕ) : ℝ)
        = ∑ k ∈ Finset.Icc 1 K, (if k ∣ q then (1 : ℝ) else 0) := by
      rw [e, Finset.card_filter]; push_cast; rfl
    rw [e1, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    by_cases h1 : k₁ ∣ q <;> by_cases h2 : k₂ ∣ q <;>
      simp [h1, h2, Nat.lcm_dvd_iff]
  have hswap : ∑ q ∈ Finset.Icc 1 Q, ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
        (if Nat.lcm k₁ k₂ ∣ q then (1 : ℝ) else 0)
      = ∑ k₁ ∈ Finset.Icc 1 K, ∑ q ∈ Finset.Icc 1 Q, ∑ k₂ ∈ Finset.Icc 1 K,
        (if Nat.lcm k₁ k₂ ∣ q then (1 : ℝ) else 0) := Finset.sum_comm
  rw [Finset.sum_congr rfl hcard, hswap]
  calc ∑ k₁ ∈ Finset.Icc 1 K, ∑ q ∈ Finset.Icc 1 Q, ∑ k₂ ∈ Finset.Icc 1 K,
        (if Nat.lcm k₁ k₂ ∣ q then (1 : ℝ) else 0)
      = ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
          (((Finset.Ioc 0 Q).filter (fun q => Nat.lcm k₁ k₂ ∣ q)).card : ℝ) := by
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hI : Finset.Icc 1 Q = Finset.Ioc 0 Q := by
          ext q; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [hI]
    _ ≤ ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K, ((Q : ℝ) * (1 / (Nat.lcm k₁ k₂ : ℝ))) := by
        refine Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => ?_
        rw [Nat.Ioc_filter_dvd_card_eq_div]
        have hl : 0 < Nat.lcm k₁ k₂ :=
          Nat.lcm_pos (by have := (Finset.mem_Icc.mp hk₁).1; omega)
            (by have := (Finset.mem_Icc.mp hk₂).1; omega)
        rw [mul_one_div]
        exact Nat.cast_div_le
    _ = (Q : ℝ) * ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K, (1 / (Nat.lcm k₁ k₂ : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
    _ ≤ (Q : ℝ) * (1 + Real.log K) ^ 3 :=
        mul_le_mul_of_nonneg_left (soma_inv_mmc K) (Nat.cast_nonneg Q)

/-- `Σ_{n ∈ S} 1/n² ≤ 1/P` se todo `n ∈ S` é `> P ≥ 1`. -/
theorem soma_inv_quad_le (S : Finset ℕ) {P : ℕ} (hP : 1 ≤ P) (hS : ∀ n ∈ S, P < n) :
    ∑ n ∈ S, (1 / (n : ℝ) ^ 2) ≤ 1 / (P : ℝ) := by
  -- telescópio: 1/n² ≤ 1/(n−1) − 1/n
  set Q := S.sup id
  have hsub : S ⊆ Finset.Ioc P Q := by
    intro n hn
    exact Finset.mem_Ioc.mpr ⟨hS n hn, Finset.le_sup (f := id) hn⟩
  have htel : ∀ T : ℕ, ∑ n ∈ Finset.Ioc P (P + T), (1 / (n : ℝ) ^ 2)
      ≤ 1 / (P : ℝ) - 1 / ((P + T : ℕ) : ℝ) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [show P + (T + 1) = (P + T) + 1 by ring, Finset.sum_Ioc_succ_top (by omega)]
      have hPT : (1 : ℝ) ≤ ((P + T : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ P + T by omega)
      have key : 1 / (((P + T + 1 : ℕ) : ℝ)) ^ 2
          ≤ 1 / ((P + T : ℕ) : ℝ) - 1 / ((P + T + 1 : ℕ) : ℝ) := by
        push_cast
        have h0 : (0 : ℝ) < (P : ℝ) + T := by push_cast at hPT; linarith
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
      linarith
  calc ∑ n ∈ S, (1 / (n : ℝ) ^ 2) ≤ ∑ n ∈ Finset.Ioc P Q, (1 / (n : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    _ ≤ ∑ n ∈ Finset.Ioc P (P + (Q - P)), (1 / (n : ℝ) ^ 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Ioc_subset_Ioc le_rfl (by omega)
        · intro n _ _; positivity
    _ ≤ 1 / (P : ℝ) - 1 / ((P + (Q - P) : ℕ) : ℝ) := htel _
    _ ≤ 1 / (P : ℝ) := by
        have : (0 : ℝ) ≤ 1 / ((P + (Q - P) : ℕ) : ℝ) := by positivity
        linarith

end CotaDoVazamento

#print axioms CotaDoVazamento.card_dvd_mul_add_two_le
#print axioms CotaDoVazamento.soma_tau_quad
#print axioms CotaDoVazamento.soma_inv_quad_le
