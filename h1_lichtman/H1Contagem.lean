/-
# Contagem de quádruplas com determinante pequeno: (9.3) e Lema 9.2(ii) de Lichtman   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean". Este arquivo: as contagens de Lichtman (arXiv 2611.28392)
  usadas na cota (9.3) dos arcos maiores e no Lema 9.2(ii): quantas quádruplas (m, n, r, s) numa caixa
  têm |b·mn − a·rs| < 9Y.

DEFINIÇÕES
  B : caixa de pares (m, n) com 1 ≤ m·n ≤ K.
  janela a b Y k l = [|b·k − a·l| < 9Y].

O QUE ESTÁ PROVADO (sem hipótese além das escritas)
  * `card_janela_le`  : #{1 ≤ l ≤ K : |c − a·l| ≤ w} ≤ 2w/a + 1.
  * `soma_reagrupa`   : Σ_{P ∈ B} w(P)·F(P.1·P.2) = Σ_{1≤k≤K} (Σ_{P ∈ B, P.1·P.2 = k} w(P))·F(k).
  * `card_fibra_le`   : #{P ∈ B : P.1·P.2 = k} ≤ τ(k).
  * `nucleo_contagem` : AM-GM com peso λ nas somas duplas com linhas e colunas ≤ 19.
  * `soma_tau_sq_mult`: Σ_{l ≤ K, p | l} τ(l)² ≤ 4(K/p)(1 + ln K)³ (p primo).
  * `conta_quadruplas`   : se a, b ≥ Y > 0, #{(P, P') ∈ B² : |b·k − a·l| < 9Y} ≤ 19·K(1 + ln K)³.
  * `conta_quadruplas_p` : com a condição extra p | s (P' = (r, s)), ≤ (95/2)·K(1 + ln K)³/√p.
  * `conta_quadruplas_p'`: com a condição extra p | n (P = (m, n)), a mesma cota.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * são as condições da caixa (m ∈ (M, 2M], n ∈ (N, 2N], m·n ≤ 4MN) e a ≥ Y, b ≥ Y (suporte de η).
-/
import H1Familia
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Janelas -/

theorem card_janela_le (K : ℕ) {a c w : ℝ} (ha : 0 < a) (hw : 0 ≤ w) :
    (((Finset.Icc (1 : ℕ) K).filter (fun l : ℕ => |c - a * (l : ℝ)| ≤ w)).card : ℝ) ≤ 2 * w / a + 1 := by
  set S := (Finset.Icc (1 : ℕ) K).filter (fun l : ℕ => |c - a * (l : ℝ)| ≤ w) with hS
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.card_empty, Nat.cast_zero]; positivity
  set l₀ := S.min' hne with hl₀def
  have hl₀ : l₀ ∈ S := S.min'_mem hne
  set F := ⌊2 * w / a⌋₊ with hF
  have hsub : S ⊆ Finset.Icc l₀ (l₀ + F) := by
    intro l hl
    have h1 : l₀ ≤ l := S.min'_le l hl
    have hl' := abs_le.mp (Finset.mem_filter.mp hl).2
    have hl0' := abs_le.mp (Finset.mem_filter.mp hl₀).2
    have hdif : (l : ℝ) - l₀ ≤ 2 * w / a := by
      rw [le_div_iff₀ ha]
      nlinarith [hl'.1, hl'.2, hl0'.1, hl0'.2]
    have hcast : ((l - l₀ : ℕ) : ℝ) = (l : ℝ) - l₀ := by rw [Nat.cast_sub h1]
    have : l - l₀ ≤ F := Nat.le_floor (by rw [hcast]; exact hdif)
    exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  have hc : (S.card : ℝ) ≤ (F : ℝ) + 1 := by
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, show l₀ + F + 1 - l₀ = F + 1 by omega] at this
    exact_mod_cast this
  have hF' : (F : ℝ) ≤ 2 * w / a := Nat.floor_le (by positivity)
  linarith

/-! ## 2. Reagrupar por k = m·n -/

theorem soma_reagrupa (B : Finset (ℕ × ℕ)) (K : ℕ) (hB : ∀ P ∈ B, P.1 * P.2 ∈ Finset.Icc 1 K)
    (w : ℕ × ℕ → ℝ) (F : ℕ → ℝ) :
    ∑ P ∈ B, w P * F (P.1 * P.2)
      = ∑ k ∈ Finset.Icc 1 K, (∑ P ∈ B.filter (fun P => P.1 * P.2 = k), w P) * F k := by
  have h := Finset.sum_fiberwise_of_maps_to (g := fun P : ℕ × ℕ => P.1 * P.2) hB
    (fun P => w P * F (P.1 * P.2))
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.mp hP).2]

theorem card_fibra_le (B : Finset (ℕ × ℕ)) {k : ℕ} (hk : k ≠ 0) :
    (B.filter (fun P => P.1 * P.2 = k)).card ≤ k.divisors.card := by
  have hinj : Set.InjOn (fun P : ℕ × ℕ => P.1) (B.filter (fun P => P.1 * P.2 = k) : Set (ℕ × ℕ)) := by
    intro P hP P' hP' h
    have h1 := (Finset.mem_filter.mp hP).2
    have h2 := (Finset.mem_filter.mp hP').2
    simp only at h
    have hP1 : P.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact hk h1.symm
    have h22 : P.2 = P'.2 := by
      have e : P.1 * P.2 = P.1 * P'.2 := by rw [h1, h, h2]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hP1) e
    exact Prod.ext h h22
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro m hm
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hm
  have h1 := (Finset.mem_filter.mp hP).2
  exact Nat.mem_divisors.mpr ⟨Dvd.intro P.2 h1, hk⟩

/-! ## 3. O núcleo: AM-GM com peso -/

theorem amgm_peso {ρ x y : ℝ} (hρ : 0 < ρ) : x * y ≤ (ρ * x ^ 2 + ρ⁻¹ * y ^ 2) / 2 := by
  have h : 0 ≤ (ρ * x - y) ^ 2 := sq_nonneg _
  have e : (ρ * x ^ 2 + ρ⁻¹ * y ^ 2) / 2 - x * y = (ρ * x - y) ^ 2 / (2 * ρ) := by
    field_simp; ring
  have : 0 ≤ (ρ * x - y) ^ 2 / (2 * ρ) := by positivity
  linarith

theorem nucleo_contagem (K : ℕ) (N1 N2 v : ℕ → ℝ) (ind : ℕ → ℕ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hN1 : ∀ k ∈ Finset.Icc 1 K, 0 ≤ N1 k ∧ N1 k ≤ (k.divisors.card : ℝ))
    (hN2 : ∀ l ∈ Finset.Icc 1 K, 0 ≤ N2 l ∧ N2 l ≤ (l.divisors.card : ℝ) * v l)
    (hv : ∀ l, 0 ≤ v l ∧ v l ≤ 1)
    (hind : ∀ k l, 0 ≤ ind k l)
    (hrow : ∀ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K, ind k l ≤ 19)
    (hcol : ∀ l ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc 1 K, ind k l ≤ 19) :
    ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K, N1 k * N2 l * ind k l
      ≤ (19 / 2) * (ρ * ∑ k ∈ Finset.Icc 1 K, (k.divisors.card : ℝ) ^ 2
          + ρ⁻¹ * ∑ l ∈ Finset.Icc 1 K, (l.divisors.card : ℝ) ^ 2 * v l) := by
  set T1 := ∑ k ∈ Finset.Icc 1 K, (k.divisors.card : ℝ) ^ 2
  set T2 := ∑ l ∈ Finset.Icc 1 K, (l.divisors.card : ℝ) ^ 2 * v l
  have hpt : ∀ k ∈ Finset.Icc 1 K, ∀ l ∈ Finset.Icc 1 K,
      N1 k * N2 l * ind k l ≤ (ρ * (k.divisors.card : ℝ) ^ 2 * ind k l
        + ρ⁻¹ * ((l.divisors.card : ℝ) ^ 2 * v l) * ind k l) / 2 := by
    intro k hk l hl
    obtain ⟨h10, h11⟩ := hN1 k hk
    obtain ⟨h20, h21⟩ := hN2 l hl
    obtain ⟨hv0, hv1⟩ := hv l
    have hτ0 : (0 : ℝ) ≤ (l.divisors.card : ℝ) := Nat.cast_nonneg _
    have hprod : N1 k * N2 l ≤ (k.divisors.card : ℝ) * ((l.divisors.card : ℝ) * v l) :=
      mul_le_mul h11 h21 h20 (Nat.cast_nonneg _)
    have ham := amgm_peso (ρ := ρ) (x := (k.divisors.card : ℝ))
      (y := (l.divisors.card : ℝ) * v l) hρ
    have hv2 : ((l.divisors.card : ℝ) * v l) ^ 2 ≤ (l.divisors.card : ℝ) ^ 2 * v l := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    have hρi : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
    have h3 : N1 k * N2 l ≤ (ρ * (k.divisors.card : ℝ) ^ 2
        + ρ⁻¹ * ((l.divisors.card : ℝ) ^ 2 * v l)) / 2 := by
      have := mul_le_mul_of_nonneg_left hv2 hρi
      linarith
    have hi := hind k l
    calc N1 k * N2 l * ind k l
        ≤ ((ρ * (k.divisors.card : ℝ) ^ 2 + ρ⁻¹ * ((l.divisors.card : ℝ) ^ 2 * v l)) / 2)
            * ind k l := mul_le_mul_of_nonneg_right h3 hi
      _ = _ := by ring
  calc ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K, N1 k * N2 l * ind k l
      ≤ ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
          (ρ * (k.divisors.card : ℝ) ^ 2 * ind k l
            + ρ⁻¹ * ((l.divisors.card : ℝ) ^ 2 * v l) * ind k l) / 2 :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => hpt k hk l hl
    _ = (ρ / 2) * ∑ k ∈ Finset.Icc 1 K, (k.divisors.card : ℝ) ^ 2 *
            ∑ l ∈ Finset.Icc 1 K, ind k l
        + (ρ⁻¹ / 2) * ∑ l ∈ Finset.Icc 1 K, (l.divisors.card : ℝ) ^ 2 * v l *
            ∑ k ∈ Finset.Icc 1 K, ind k l := by
        simp only [add_div, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ ≤ (ρ / 2) * ∑ k ∈ Finset.Icc 1 K, (k.divisors.card : ℝ) ^ 2 * 19
        + (ρ⁻¹ / 2) * ∑ l ∈ Finset.Icc 1 K, (l.divisors.card : ℝ) ^ 2 * v l * 19 := by
        have hρ2 : 0 ≤ ρ / 2 := by positivity
        have hρi2 : 0 ≤ ρ⁻¹ / 2 := by have := inv_nonneg.mpr hρ.le; positivity
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hρ2) (mul_le_mul_of_nonneg_left ?_ hρi2)
        · exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hrow k hk) (sq_nonneg _)
        · refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hcol l hl) ?_
          exact mul_nonneg (sq_nonneg _) (hv l).1
    _ = (19 / 2) * (ρ * T1 + ρ⁻¹ * T2) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

/-! ## 4. Σ τ² sobre múltiplos de p -/

theorem soma_tau_sq_mult (K : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ l ∈ Finset.Icc 1 K, (l.divisors.card : ℝ) ^ 2 * (if p ∣ l then 1 else 0)
      ≤ 4 * ((K / p : ℕ) : ℝ) * (1 + Real.log K) ^ 3 := by
  have hp0 := hp.pos
  have hset : (Finset.Icc 1 K).filter (fun l => p ∣ l) = (Finset.Icc 1 (K / p)).image (p * ·) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with hj | hj
        · rw [hj, mul_zero] at h1; omega
        · exact hj
      · rw [Nat.le_div_iff_mul_le hp0, mul_comm]; exact h2
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p j⟩
      · exact Nat.mul_pos hp0 h1
      · calc p * j ≤ p * (K / p) := Nat.mul_le_mul_left p h2
          _ ≤ K := Nat.mul_div_le K p
  have e1 : ∑ l ∈ Finset.Icc 1 K, (l.divisors.card : ℝ) ^ 2 * (if p ∣ l then 1 else 0)
      = ∑ l ∈ (Finset.Icc 1 K).filter (fun l => p ∣ l), (l.divisors.card : ℝ) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  have hinj : Set.InjOn (p * ·) ((Finset.Icc 1 (K / p)) : Set ℕ) := by
    intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp0 h
  rw [e1, hset, Finset.sum_image hinj]
  have hτ : ∀ u ∈ Finset.Icc 1 (K / p), ((p * u).divisors.card : ℝ) ^ 2
      ≤ 4 * (u.divisors.card : ℝ) ^ 2 := by
    intro u _
    have h := tau_mul_primo_le hp u
    have h' : ((p * u).divisors.card : ℝ) ≤ 2 * (u.divisors.card : ℝ) := by exact_mod_cast h
    have h0 : (0 : ℝ) ≤ ((p * u).divisors.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlog : (1 + Real.log ((K / p : ℕ) : ℝ)) ≤ 1 + Real.log K := by
    rcases Nat.eq_zero_or_pos (K / p) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; have := log_nonneg_nat K; linarith
    · have : ((K / p : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.div_le_self K p
      have := Real.log_le_log (by exact_mod_cast h0) this
      linarith
  have hlog0 : 0 ≤ 1 + Real.log ((K / p : ℕ) : ℝ) := by
    have := log_nonneg_nat (K / p); linarith
  calc ∑ u ∈ Finset.Icc 1 (K / p), ((p * u).divisors.card : ℝ) ^ 2
      ≤ ∑ u ∈ Finset.Icc 1 (K / p), 4 * (u.divisors.card : ℝ) ^ 2 := Finset.sum_le_sum hτ
    _ = 4 * ∑ u ∈ Finset.Icc 1 (K / p), (u.divisors.card : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4 * (((K / p : ℕ) : ℝ) * (1 + Real.log ((K / p : ℕ) : ℝ)) ^ 3) := by
        have := soma_tau_sq_le (K / p)
        linarith
    _ ≤ 4 * ((K / p : ℕ) : ℝ) * (1 + Real.log K) ^ 3 := by
        have h3 := pow_le_pow_left₀ hlog0 hlog 3
        have hKp : (0 : ℝ) ≤ ((K / p : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h3 hKp]

/-! ## 5. As contagens de quádruplas -/

/-- O indicador da janela `|b·k − a·l| < 9Y`. -/
noncomputable def janela (a b Y : ℝ) (k l : ℕ) : ℝ := if |b * k - a * l| < 9 * Y then 1 else 0

theorem janela_nonneg (a b Y : ℝ) (k l : ℕ) : 0 ≤ janela a b Y k l := by
  unfold janela; split_ifs <;> norm_num

theorem linha_janela (K : ℕ) {a b Y : ℝ} (hY : 0 < Y) (ha : Y ≤ a) (k : ℕ) :
    ∑ l ∈ Finset.Icc 1 K, janela a b Y k l ≤ 19 := by
  have ha0 : 0 < a := lt_of_lt_of_le hY ha
  have e : ∑ l ∈ Finset.Icc 1 K, janela a b Y k l
      ≤ (((Finset.Icc (1 : ℕ) K).filter (fun l : ℕ => |b * k - a * (l : ℝ)| ≤ 9 * Y)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun l _ => ?_
    unfold janela; split_ifs with h1 h2 <;> first | exact absurd h1.le h2 | norm_num
  have hw := card_janela_le K (c := b * k) ha0 (by linarith : (0 : ℝ) ≤ 9 * Y)
  have h18 : 2 * (9 * Y) / a ≤ 18 := by rw [div_le_iff₀ ha0]; linarith
  linarith

theorem coluna_janela (K : ℕ) {a b Y : ℝ} (hY : 0 < Y) (hb : Y ≤ b) (l : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, janela a b Y k l ≤ 19 := by
  have hb0 : 0 < b := lt_of_lt_of_le hY hb
  have e : ∑ k ∈ Finset.Icc 1 K, janela a b Y k l
      ≤ (((Finset.Icc (1 : ℕ) K).filter (fun k : ℕ => |a * l - b * (k : ℝ)| ≤ 9 * Y)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun k _ => ?_
    unfold janela
    rw [abs_sub_comm]
    split_ifs with h1 h2 <;> first | exact absurd h1.le h2 | norm_num
  have hw := card_janela_le K (c := a * l) hb0 (by linarith : (0 : ℝ) ≤ 9 * Y)
  have h18 : 2 * (9 * Y) / b ≤ 18 := by rw [div_le_iff₀ hb0]; linarith
  linarith

/-- Reagrupamento das duas variáveis de uma soma dupla sobre a caixa. -/
theorem soma_dupla_reagrupa (B : Finset (ℕ × ℕ)) (K : ℕ) (hB : ∀ P ∈ B, P.1 * P.2 ∈ Finset.Icc 1 K)
    (w1 w2 : ℕ × ℕ → ℝ) (G : ℕ → ℕ → ℝ) :
    ∑ P ∈ B, ∑ P' ∈ B, w1 P * w2 P' * G (P.1 * P.2) (P'.1 * P'.2)
      = ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
          (∑ P ∈ B.filter (fun P => P.1 * P.2 = k), w1 P)
          * (∑ P' ∈ B.filter (fun P' => P'.1 * P'.2 = l), w2 P') * G k l := by
  have h1 : ∀ P ∈ B, ∑ P' ∈ B, w1 P * w2 P' * G (P.1 * P.2) (P'.1 * P'.2)
      = w1 P * ∑ l ∈ Finset.Icc 1 K,
          (∑ P' ∈ B.filter (fun P' => P'.1 * P'.2 = l), w2 P') * G (P.1 * P.2) l := by
    intro P _
    rw [← soma_reagrupa B K hB w2 (fun l => G (P.1 * P.2) l), Finset.mul_sum]
    refine Finset.sum_congr rfl fun P' _ => ?_
    ring
  rw [Finset.sum_congr rfl h1]
  rw [soma_reagrupa B K hB w1 (fun k => ∑ l ∈ Finset.Icc 1 K,
    (∑ P' ∈ B.filter (fun P' => P'.1 * P'.2 = l), w2 P') * G k l)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem fibra_le_tau (B : Finset (ℕ × ℕ)) (K : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 K)
    (w : ℕ × ℕ → ℝ) (hw : ∀ P, 0 ≤ w P ∧ w P ≤ 1) :
    0 ≤ ∑ P ∈ B.filter (fun P => P.1 * P.2 = k), w P
      ∧ ∑ P ∈ B.filter (fun P => P.1 * P.2 = k), w P ≤ (k.divisors.card : ℝ) := by
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  refine ⟨Finset.sum_nonneg fun P _ => (hw P).1, ?_⟩
  calc ∑ P ∈ B.filter (fun P => P.1 * P.2 = k), w P
      ≤ ∑ P ∈ B.filter (fun P => P.1 * P.2 = k), (1 : ℝ) := Finset.sum_le_sum fun P _ => (hw P).2
    _ = ((B.filter (fun P => P.1 * P.2 = k)).card : ℝ) := by simp
    _ ≤ (k.divisors.card : ℝ) := by exact_mod_cast card_fibra_le B hk0

/-- **(9.3)**: quádruplas na janela, a, b ≥ Y. -/
theorem conta_quadruplas (B : Finset (ℕ × ℕ)) (K : ℕ) (hB : ∀ P ∈ B, P.1 * P.2 ∈ Finset.Icc 1 K)
    {a b Y : ℝ} (hY : 0 < Y) (ha : Y ≤ a) (hb : Y ≤ b) :
    ∑ P ∈ B, ∑ P' ∈ B, janela a b Y (P.1 * P.2) (P'.1 * P'.2)
      ≤ 19 * ((K : ℝ) * (1 + Real.log K) ^ 3) := by
  have e := soma_dupla_reagrupa B K hB (fun _ => 1) (fun _ => 1) (janela a b Y)
  simp only [one_mul] at e
  rw [e]
  have hcore := nucleo_contagem K
    (fun k => ∑ P ∈ B.filter (fun P => P.1 * P.2 = k), (1 : ℝ))
    (fun l => ∑ P' ∈ B.filter (fun P' => P'.1 * P'.2 = l), (1 : ℝ))
    (fun _ => 1) (janela a b Y) (ρ := 1) one_pos
    (fun k hk => fibra_le_tau B K hk (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩))
    (fun l hl => by
      have := fibra_le_tau B K hl (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
      simpa using this)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (janela_nonneg a b Y)
    (fun k _ => linha_janela K hY ha k) (fun l _ => coluna_janela K hY hb l)
  have hT := soma_tau_sq_le K
  simp only [mul_one, inv_one, one_mul] at hcore
  linarith

/-- **Lema 9.2(ii), contagem**: quádruplas na janela com `p | s`. -/
theorem conta_quadruplas_p (B : Finset (ℕ × ℕ)) (K : ℕ) (hB : ∀ P ∈ B, P.1 * P.2 ∈ Finset.Icc 1 K)
    {a b Y : ℝ} (hY : 0 < Y) (ha : Y ≤ a) (hb : Y ≤ b) {p : ℕ} (hp : p.Prime) :
    ∑ P ∈ B, ∑ P' ∈ B, (if p ∣ P'.2 then (1 : ℝ) else 0) * janela a b Y (P.1 * P.2) (P'.1 * P'.2)
      ≤ (95 / 2) * ((K : ℝ) * (1 + Real.log K) ^ 3) / Real.sqrt p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have e := soma_dupla_reagrupa B K hB (fun _ => 1) (fun P' => if p ∣ P'.2 then (1 : ℝ) else 0)
    (janela a b Y)
  simp only [one_mul] at e
  rw [e]
  set v : ℕ → ℝ := fun l => if p ∣ l then 1 else 0 with hv
  have hN2 : ∀ l ∈ Finset.Icc 1 K,
      0 ≤ ∑ P' ∈ B.filter (fun P' => P'.1 * P'.2 = l), (if p ∣ P'.2 then (1 : ℝ) else 0)
      ∧ ∑ P' ∈ B.filter (fun P' => P'.1 * P'.2 = l), (if p ∣ P'.2 then (1 : ℝ) else 0)
          ≤ (l.divisors.card : ℝ) * v l := by
    intro l hl
    have h := fibra_le_tau B K hl (fun P' => if p ∣ P'.2 then (1 : ℝ) else 0)
      (fun P' => by split_ifs <;> norm_num)
    refine ⟨h.1, ?_⟩
    by_cases hpl : p ∣ l
    · simp only [hv, hpl, if_true, mul_one]; exact h.2
    · have hz : ∑ P' ∈ B.filter (fun P' => P'.1 * P'.2 = l),
          (if p ∣ P'.2 then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun P' hP' => ?_
        have hl' := (Finset.mem_filter.mp hP').2
        have : ¬ p ∣ P'.2 := fun hd => hpl (hl' ▸ Dvd.dvd.mul_left hd P'.1)
        simp [this]
      rw [hz]; simp only [hv, hpl, if_false, mul_zero, le_refl]
  have hcore := nucleo_contagem K
    (fun k => ∑ P ∈ B.filter (fun P => P.1 * P.2 = k), (1 : ℝ))
    (fun l => ∑ P' ∈ B.filter (fun P' => P'.1 * P'.2 = l), (if p ∣ P'.2 then (1 : ℝ) else 0))
    v (janela a b Y) (ρ := (Real.sqrt p)⁻¹) (inv_pos.mpr hsp)
    (fun k hk => fibra_le_tau B K hk (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩))
    hN2 (fun l => by simp only [hv]; split_ifs <;> norm_num) (janela_nonneg a b Y)
    (fun k _ => linha_janela K hY ha k) (fun l _ => coluna_janela K hY hb l)
  have hT1 := soma_tau_sq_le K
  have hT2 := soma_tau_sq_mult K hp
  have hKp : ((K / p : ℕ) : ℝ) ≤ (K : ℝ) / p := Nat.cast_div_le
  set T := (K : ℝ) * (1 + Real.log K) ^ 3 with hT
  have hL0 : 0 ≤ (1 + Real.log K) ^ 3 := by have := log_nonneg_nat K; positivity
  -- Σ_l τ² v ≤ 4 T / p
  have hT2' : ∑ l ∈ Finset.Icc 1 K, (l.divisors.card : ℝ) ^ 2 * v l ≤ 4 * T / p := by
    have : 4 * ((K / p : ℕ) : ℝ) * (1 + Real.log K) ^ 3 ≤ 4 * ((K : ℝ) / p) * (1 + Real.log K) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hKp hL0; nlinarith
    rw [hT]
    calc _ ≤ 4 * ((K / p : ℕ) : ℝ) * (1 + Real.log K) ^ 3 := hT2
      _ ≤ 4 * ((K : ℝ) / p) * (1 + Real.log K) ^ 3 := this
      _ = 4 * ((K : ℝ) * (1 + Real.log K) ^ 3) / p := by ring
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by linarith)
  have hinv : ((Real.sqrt p)⁻¹)⁻¹ = Real.sqrt p := inv_inv _
  rw [hinv] at hcore
  have hT0 : 0 ≤ T := by rw [hT]; have := (Nat.cast_nonneg K : (0 : ℝ) ≤ K); positivity
  calc _ ≤ (19 / 2) * ((Real.sqrt p)⁻¹ * ∑ k ∈ Finset.Icc 1 K, (k.divisors.card : ℝ) ^ 2
          + Real.sqrt p * ∑ l ∈ Finset.Icc 1 K, (l.divisors.card : ℝ) ^ 2 * v l) := hcore
    _ ≤ (19 / 2) * ((Real.sqrt p)⁻¹ * T + Real.sqrt p * (4 * T / p)) := by
        have h1 := mul_le_mul_of_nonneg_left hT1 (inv_nonneg.mpr hsp.le)
        have h2 := mul_le_mul_of_nonneg_left hT2' hsp.le
        nlinarith
    _ = (95 / 2) * T / Real.sqrt p := by
        set s := Real.sqrt p with hs
        have hs0 : s ≠ 0 := hsp.ne'
        have hsq' : (p : ℝ) = s * s := hsq.symm
        rw [hsq']
        field_simp
        ring

/-- **Lema 9.2(ii), contagem simétrica**: quádruplas na janela com `p | n`. -/
theorem conta_quadruplas_p' (B : Finset (ℕ × ℕ)) (K : ℕ) (hB : ∀ P ∈ B, P.1 * P.2 ∈ Finset.Icc 1 K)
    {a b Y : ℝ} (hY : 0 < Y) (ha : Y ≤ a) (hb : Y ≤ b) {p : ℕ} (hp : p.Prime) :
    ∑ P ∈ B, ∑ P' ∈ B, (if p ∣ P.2 then (1 : ℝ) else 0) * janela a b Y (P.1 * P.2) (P'.1 * P'.2)
      ≤ (95 / 2) * ((K : ℝ) * (1 + Real.log K) ^ 3) / Real.sqrt p := by
  have h := conta_quadruplas_p B K hB hY hb ha hp (a := b) (b := a)
  have e : ∑ P ∈ B, ∑ P' ∈ B, (if p ∣ P.2 then (1 : ℝ) else 0) * janela a b Y (P.1 * P.2) (P'.1 * P'.2)
      = ∑ P ∈ B, ∑ P' ∈ B, (if p ∣ P'.2 then (1 : ℝ) else 0) * janela b a Y (P.1 * P.2) (P'.1 * P'.2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun P' _ => ?_
    unfold janela
    rw [abs_sub_comm]
  rw [e]; exact h

end H1Lichtman

#print axioms H1Lichtman.card_janela_le
#print axioms H1Lichtman.nucleo_contagem
#print axioms H1Lichtman.soma_tau_sq_mult
#print axioms H1Lichtman.conta_quadruplas
#print axioms H1Lichtman.conta_quadruplas_p
#print axioms H1Lichtman.conta_quadruplas_p'
