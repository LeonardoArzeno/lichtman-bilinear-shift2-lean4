/-
# BV para μ, parte 7: Bombieri–Vinogradov para μ sem peso, resíduo qualquer   (15/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 15/12/2026: "BVMoebius é teorema de Murty–Vatwani (Prop. 3), mas não está formalizado
  aqui. faça". Sétimo passo: a soma em q sem o peso τ₄.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cond_ej` : no caso principal (log Y ≥ 1, X₅² ≤ Y, C_τ³² ≤ Y, Q ≤ √Y/(log Y)^{A+10},
      e·j ≤ ⌊Q⌋): x = Y/e ≥ X₅, ⌊Q⌋/e/j ≤ √x/(log x)^{A+10}, τ(e·j) ≤ x^{1/8} e
      log x ≥ (1/2)·log Y.
  * `bv_grande` : nesse caso, Σ_{q≤Q} |Σ_{n≤t(q), n≡a(q) (q)} μ(n)| ≤ (48·2^{A+2}·C₅ + 1)·Y/(log Y)^A.
  * `bv_sem_peso` : para todo A > 0 existem B > 0 e K ≥ 0 tais que, para todo Y ≥ 2, todo
      Q ≤ √Y/(log Y)^B e quaisquer a(q), t(q) com t(q) ≤ Y,
        Σ_{q ≤ Q} |Σ_{n ≤ t(q), n ≡ a(q) (q)} μ(n)| ≤ K·Y/(log Y)^A.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * A cota de divisores τ(n) ≤ C(ε)·n^ε é `Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow`
    e Σ_{k≤K} 1/φ(k) ≤ 12(log K + 1) é `Nat.sum_Icc_inv_totient_le`, ambos da PaperLib
    (google-deepmind/formal-papers, commit 73c76b4, compilada aqui).
-/
import HBVSoma
import Mathlib.Tactic

open Finset DirichletCharacter ArithmeticFunction

namespace BVMu

/-- As condições sobre `(e, j)` no caso principal. -/
lemma cond_ej {A Y X₅ Cτ Q : ℝ} (hY : 2 ≤ Y) (hlogY : 1 ≤ Real.log Y)
    (hYX : X₅ ^ 2 ≤ Y) (hCτ : 0 < Cτ) (hYC : Cτ ^ 32 ≤ Y)
    (hτbd : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (1 / 16 : ℝ))
    (hQ : Q ≤ Real.sqrt Y / (Real.log Y) ^ (A + 10)) (hA : 0 < A) {e j : ℕ} (he : 1 ≤ e)
    (hj : 1 ≤ j) (hej : e * j ≤ ⌊Q⌋₊) :
    X₅ ≤ Y / e ∧
      ((⌊Q⌋₊ / e / j : ℕ) : ℝ) ≤ Real.sqrt (Y / e) / (Real.log (Y / e)) ^ (A + 10) ∧
      ((e * j).divisors.card : ℝ) ≤ (Y / e) ^ (1 / 8 : ℝ) ∧
      (1 / 2) * Real.log Y ≤ Real.log (Y / e) := by
  have hY0 : 0 < Y := by linarith
  have hQ0 : 0 ≤ Q := by
    by_contra h
    have h0 : ⌊Q⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt (not_le.mp h))
    have h1 : 1 ≤ e * j := Nat.mul_pos he hj
    omega
  have hlogpow : 1 ≤ (Real.log Y) ^ (A + 10) := Real.one_le_rpow hlogY (by positivity)
  have hQsq : Q ≤ Real.sqrt Y := hQ.trans (div_le_self (Real.sqrt_nonneg _) hlogpow)
  have he_r : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hj_r : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hejQ : ((e * j : ℕ) : ℝ) ≤ Q := (Nat.cast_le.mpr hej).trans (Nat.floor_le hQ0)
  have hee : (e : ℝ) ≤ ((e * j : ℕ) : ℝ) := by
    push_cast; exact le_mul_of_one_le_right (by linarith) hj_r
  have heQ : (e : ℝ) ≤ Real.sqrt Y := (hee.trans hejQ).trans hQsq
  have hsqY : Real.sqrt Y ≤ Y / e := by
    rw [le_div_iff₀ (by linarith)]
    calc Real.sqrt Y * e ≤ Real.sqrt Y * Real.sqrt Y :=
          mul_le_mul_of_nonneg_left heQ (Real.sqrt_nonneg _)
      _ = Y := Real.mul_self_sqrt hY0.le
  have hYe_pos : 0 < Y / e := by positivity
  have h1 : X₅ ≤ Y / e := (Real.le_sqrt_of_sq_le hYX).trans hsqY
  have h4 : (1 / 2) * Real.log Y ≤ Real.log (Y / e) := by
    have hl := Real.log_le_log (Real.sqrt_pos.mpr hY0) hsqY
    rw [Real.log_sqrt hY0.le] at hl
    linarith
  have hlogYe : 0 < Real.log (Y / e) := by linarith
  have hlogYe_le : Real.log (Y / e) ≤ Real.log Y :=
    Real.log_le_log hYe_pos (div_le_self hY0.le he_r)
  have hpow_le : (Real.log (Y / e)) ^ (A + 10) ≤ (Real.log Y) ^ (A + 10) :=
    Real.rpow_le_rpow hlogYe.le hlogYe_le (by positivity)
  have hpow_pos : 0 < (Real.log (Y / e)) ^ (A + 10) := Real.rpow_pos_of_pos hlogYe _
  have h2 : ((⌊Q⌋₊ / e / j : ℕ) : ℝ) ≤
      Real.sqrt (Y / e) / (Real.log (Y / e)) ^ (A + 10) := by
    have hR1 : ((⌊Q⌋₊ / e / j : ℕ) : ℝ) ≤ Q / (e * j) := by
      have h : ((⌊Q⌋₊ / e / j : ℕ) : ℝ) ≤ ((⌊Q⌋₊ : ℕ) : ℝ) / ((e * j : ℕ) : ℝ) := by
        rw [Nat.div_div_eq_div_mul]; exact Nat.cast_div_le
      calc _ ≤ ((⌊Q⌋₊ : ℕ) : ℝ) / ((e * j : ℕ) : ℝ) := h
        _ ≤ Q / ((e * j : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (Nat.floor_le hQ0) (by positivity)
        _ = Q / (e * j) := by push_cast; ring
    have hsq : Real.sqrt Y / (e * j) ≤ Real.sqrt (Y / e) := by
      have hA1 : Real.sqrt Y / (e * j) ≤ Real.sqrt Y / e :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by linarith)
          (le_mul_of_one_le_right (by linarith) hj_r)
      have hA2 : Real.sqrt Y / e ≤ Real.sqrt (Y / e) := by
        apply Real.le_sqrt_of_sq_le
        rw [div_pow, Real.sq_sqrt hY0.le]
        exact div_le_div_of_nonneg_left hY0.le (by linarith) (by nlinarith)
      exact hA1.trans hA2
    calc ((⌊Q⌋₊ / e / j : ℕ) : ℝ) ≤ Q / (e * j) := hR1
      _ ≤ (Real.sqrt Y / (Real.log Y) ^ (A + 10)) / (e * j) :=
          div_le_div_of_nonneg_right hQ (by positivity)
      _ = (Real.sqrt Y / (e * j)) / (Real.log Y) ^ (A + 10) := by ring
      _ ≤ Real.sqrt (Y / e) / (Real.log Y) ^ (A + 10) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ Real.sqrt (Y / e) / (Real.log (Y / e)) ^ (A + 10) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hpow_pos hpow_le
  have h3 : ((e * j).divisors.card : ℝ) ≤ (Y / e) ^ (1 / 8 : ℝ) := by
    have hejY : ((e * j : ℕ) : ℝ) ≤ Y / e := hejQ.trans (hQsq.trans hsqY)
    have hC16 : Cτ ^ 16 ≤ Y / e := by
      have hs : Real.sqrt (Cτ ^ 32) = Cτ ^ 16 := by
        rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul]
        exact Real.sqrt_sq (by positivity)
      calc Cτ ^ 16 = Real.sqrt (Cτ ^ 32) := hs.symm
        _ ≤ Real.sqrt Y := Real.sqrt_le_sqrt hYC
        _ ≤ Y / e := hsqY
    have hCle : Cτ ≤ (Y / e) ^ (1 / 16 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hC16 (by norm_num : (0 : ℝ) ≤ 1 / 16)
      have hc : (Cτ ^ 16) ^ (1 / 16 : ℝ) = Cτ := by
        rw [show (1 / 16 : ℝ) = ((16 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast hCτ.le (by norm_num)
      rwa [hc] at h
    calc ((e * j).divisors.card : ℝ) ≤ Cτ * ((e * j : ℕ) : ℝ) ^ (1 / 16 : ℝ) := hτbd _
      _ ≤ (Y / e) ^ (1 / 16 : ℝ) * (Y / e) ^ (1 / 16 : ℝ) :=
          mul_le_mul hCle (Real.rpow_le_rpow (Nat.cast_nonneg _) hejY (by norm_num))
            (by positivity) (by positivity)
      _ = (Y / e) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hYe_pos]; norm_num
  exact ⟨h1, h2, h3, h4⟩

/-- **BV para μ sem peso, caso principal.** -/
theorem bv_grande {A : ℝ} (hA : 0 < A) {X₅ C₅ : ℝ} (hC₅ : 0 < C₅)
    (hS : ∀ x : ℝ, X₅ ≤ x → ∀ R : ℕ, (R : ℝ) ≤ Real.sqrt x / (Real.log x) ^ (A + 10) →
      ∀ s : ℕ, s ≠ 0 → (s.divisors.card : ℝ) ≤ x ^ (1 / 8 : ℝ) →
      Scond s x R ≤ C₅ * x / (Real.log x) ^ (A + 2))
    {Cτ : ℝ} (hCτ : 0 < Cτ)
    (hτbd : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (1 / 16 : ℝ))
    {Y : ℝ} (hY : 2 ≤ Y) (hlogY : 1 ≤ Real.log Y) (hYX : X₅ ^ 2 ≤ Y) (hYC : Cτ ^ 32 ≤ Y)
    {Q : ℝ} (hQ : Q ≤ Real.sqrt Y / (Real.log Y) ^ (A + 10)) (a t : ℕ → ℕ)
    (htY : ∀ q, (t q : ℝ) ≤ Y) :
    ∑ q ∈ Icc 1 ⌊Q⌋₊, |∑ n ∈ (Icc 1 (t q)).filter (fun n => n % q = a q % q), (moebius n : ℝ)| ≤
      (48 * 2 ^ (A + 2) * C₅ + 1) * Y / (Real.log Y) ^ A := by
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < Real.log Y := by linarith
  set L := Real.log Y with hL
  set Q' := ⌊Q⌋₊ with hQ'
  set T := C₅ * 2 ^ (A + 2) * Y / L ^ (A + 2) with hT
  have hT0 : 0 ≤ T := by positivity
  have hlogpow : 1 ≤ L ^ (A + 10) := Real.one_le_rpow hlogY (by positivity)
  have hQsq : Q ≤ Real.sqrt Y := hQ.trans (div_le_self (Real.sqrt_nonneg _) hlogpow)
  have hQ'Y : (Q' : ℝ) ≤ Y := by
    rcases le_or_gt Q 0 with hQ0 | hQ0
    · rw [hQ', Nat.floor_of_nonpos hQ0]; simp; linarith
    · calc (Q' : ℝ) ≤ Q := Nat.floor_le hQ0.le
        _ ≤ Real.sqrt Y := hQsq
        _ ≤ Y := by
            rw [Real.sqrt_le_left (by linarith)]; nlinarith
  -- cota de cada parcela
  have hterm : ∀ e ∈ Icc 1 Q', ∀ j ∈ Icc 1 (Q' / e),
      (j.totient : ℝ)⁻¹ * Scond (e * j) (Y / e) (Q' / e / j) ≤
        (j.totient : ℝ)⁻¹ * (T * (e : ℝ)⁻¹) := by
    intro e he j hj
    have he1 : 1 ≤ e := (mem_Icc.mp he).1
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hej : e * j ≤ Q' := by
      have := (Nat.le_div_iff_mul_le he1).mp (mem_Icc.mp hj).2
      linarith [mul_comm e j]
    obtain ⟨c1, c2, c3, c4⟩ :=
      cond_ej hY hlogY hYX hCτ hYC hτbd hQ hA he1 hj1 hej
    have hs : e * j ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hb := hS (Y / e) c1 (Q' / e / j) c2 (e * j) hs c3
    refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
    have he_r : (0 : ℝ) < e := by exact_mod_cast he1
    have hlogYe : 0 < Real.log (Y / e) := by linarith
    have hpow : (1 / 2 : ℝ) ^ (A + 2) * L ^ (A + 2) ≤ (Real.log (Y / e)) ^ (A + 2) := by
      rw [← Real.mul_rpow (by norm_num) hL0.le]
      exact Real.rpow_le_rpow (by positivity) c4 (by positivity)
    have hhalf : (1 / 2 : ℝ) ^ (A + 2) * 2 ^ (A + 2) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    rw [hT, div_le_iff₀ (Real.rpow_pos_of_pos hlogYe _)]
    calc C₅ * (Y / e) ≤ C₅ * (Y / e) * ((1 / 2 : ℝ) ^ (A + 2) * 2 ^ (A + 2)) := by
          rw [hhalf, mul_one]
      _ = C₅ * 2 ^ (A + 2) * Y / L ^ (A + 2) * (e : ℝ)⁻¹ *
            ((1 / 2 : ℝ) ^ (A + 2) * L ^ (A + 2)) := by
          field_simp
      _ ≤ C₅ * 2 ^ (A + 2) * Y / L ^ (A + 2) * (e : ℝ)⁻¹ * (Real.log (Y / e)) ^ (A + 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  -- somas harmônicas
  have hphi : ∀ e ∈ Icc 1 Q', ∑ j ∈ Icc 1 (Q' / e), (j.totient : ℝ)⁻¹ ≤ 12 * (L + 1) := by
    intro e he
    refine (Nat.sum_Icc_inv_totient_le (Q' / e)).trans ?_
    have hle : Real.log ((Q' / e : ℕ) : ℝ) ≤ L := by
      rcases Nat.eq_zero_or_pos (Q' / e) with h0 | hpos
      · rw [h0]; simp; linarith
      · apply Real.log_le_log (by exact_mod_cast hpos)
        exact (Nat.cast_le.mpr (Nat.div_le_self Q' e)).trans hQ'Y
    linarith
  have hharm : ∑ e ∈ Icc 1 Q', (e : ℝ)⁻¹ ≤ L + 1 := by
    rcases Nat.eq_zero_or_pos Q' with h0 | hpos
    · rw [h0]; simp; linarith
    · refine (Nat.sum_Icc_inv_le_log_add_one hpos).trans ?_
      have := Real.log_le_log (by exact_mod_cast hpos) hQ'Y
      linarith
  have hsum : ∑ e ∈ Icc 1 Q', ∑ j ∈ Icc 1 (Q' / e),
      (j.totient : ℝ)⁻¹ * Scond (e * j) (Y / e) (Q' / e / j) ≤ T * (12 * (L + 1) * (L + 1)) := by
    calc _ ≤ ∑ e ∈ Icc 1 Q', ∑ j ∈ Icc 1 (Q' / e), (j.totient : ℝ)⁻¹ * (T * (e : ℝ)⁻¹) :=
          Finset.sum_le_sum fun e he => Finset.sum_le_sum fun j hj => hterm e he j hj
      _ = ∑ e ∈ Icc 1 Q', (T * (e : ℝ)⁻¹) * ∑ j ∈ Icc 1 (Q' / e), (j.totient : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ e ∈ Icc 1 Q', (T * (e : ℝ)⁻¹) * (12 * (L + 1)) :=
          Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hphi e he) (by positivity)
      _ = T * (12 * (L + 1)) * ∑ e ∈ Icc 1 Q', (e : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ T * (12 * (L + 1)) * (L + 1) := mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = T * (12 * (L + 1) * (L + 1)) := by ring
  have hfin : T * (12 * (L + 1) * (L + 1)) ≤ 48 * 2 ^ (A + 2) * C₅ * Y / L ^ A := by
    have hLL : (L + 1) * (L + 1) ≤ 4 * L ^ 2 := by nlinarith
    have hpowA : L ^ (A + 2) = L ^ A * L ^ 2 := by
      rw [Real.rpow_add hL0, Real.rpow_two]
    rw [hT, hpowA]
    have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hLA]
    calc C₅ * 2 ^ (A + 2) * Y * (12 * (L + 1) * (L + 1)) * L ^ A
        ≤ C₅ * 2 ^ (A + 2) * Y * (12 * (4 * L ^ 2)) * L ^ A := by
          have : 12 * (L + 1) * (L + 1) ≤ 12 * (4 * L ^ 2) := by nlinarith
          gcongr
      _ = 48 * 2 ^ (A + 2) * C₅ * Y * (L ^ A * L ^ 2) := by ring
  have hQ'b : (Q' : ℝ) ≤ Y / L ^ A := by
    rcases le_or_gt Q 0 with hQ0 | hQ0
    · rw [hQ', Nat.floor_of_nonpos hQ0]; simp; positivity
    · have hLA1 : 1 ≤ L ^ A := Real.one_le_rpow hlogY hA.le
      have hLA10 : L ^ A ≤ L ^ (A + 10) :=
        Real.rpow_le_rpow_of_exponent_le hlogY (by linarith)
      calc (Q' : ℝ) ≤ Q := Nat.floor_le hQ0.le
        _ ≤ Real.sqrt Y / L ^ (A + 10) := hQ
        _ ≤ Y / L ^ (A + 10) := div_le_div_of_nonneg_right
            (by rw [Real.sqrt_le_left (by linarith)]; nlinarith) (by positivity)
        _ ≤ Y / L ^ A := div_le_div_of_nonneg_left hY0.le (by positivity) hLA10
  calc _ ≤ (Q' : ℝ) + ∑ e ∈ Icc 1 Q', ∑ j ∈ Icc 1 (Q' / e),
        (j.totient : ℝ)⁻¹ * Scond (e * j) (Y / e) (Q' / e / j) := sum_prog_le Q' a t htY
    _ ≤ Y / L ^ A + 48 * 2 ^ (A + 2) * C₅ * Y / L ^ A := add_le_add hQ'b (hsum.trans hfin)
    _ = (48 * 2 ^ (A + 2) * C₅ + 1) * Y / L ^ A := by ring

/-- **Bombieri–Vinogradov para μ, resíduo qualquer, sem peso.** -/
theorem bv_sem_peso (A : ℝ) (hA : 0 < A) :
    ∃ B K : ℝ, 0 < B ∧ 0 ≤ K ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q : ℝ, Q ≤ Real.sqrt Y / (Real.log Y) ^ B →
      ∀ (a t : ℕ → ℕ), (∀ q, (t q : ℝ) ≤ Y) →
        ∑ q ∈ Icc 1 ⌊Q⌋₊,
            |∑ n ∈ (Icc 1 (t q)).filter (fun n => n % q = a q % q), (moebius n : ℝ)| ≤
          K * Y / (Real.log Y) ^ A := by
  obtain ⟨X₅, C₅, hX₅, hC₅, hS⟩ := exists_Scond_le A hA
  set Cτ : ℝ := Nat.divisorRpowBoundConst (1 / 16) with hCτdef
  have hCτ : 0 < Cτ := Nat.divisorRpowBoundConst_pos (by norm_num)
  have hτbd : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (1 / 16 : ℝ) :=
    fun n => Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by norm_num) n
  set Y₀ : ℝ := max (X₅ ^ 2) (max (Cτ ^ 32) (Real.exp 1)) with hY₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY₀e : Real.exp 1 ≤ Y₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hY₀pos : 0 < Y₀ := (Real.exp_pos 1).trans_le hY₀e
  have hlogY₀ : 1 ≤ Real.log Y₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hY₀e
  set K₀ : ℝ := Real.sqrt Y₀ / (Real.log 2) ^ (A + 10) * (Real.log Y₀) ^ A with hK₀def
  have hK₀ : 0 ≤ K₀ := by positivity
  refine ⟨A + 10, 48 * 2 ^ (A + 2) * C₅ + 1 + K₀, by positivity, by positivity,
    fun Y hY Q hQ a t htY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hLY : 0 < Real.log Y := Real.log_pos (by linarith)
  by_cases hbig : Y₀ ≤ Y
  · have hlogY : 1 ≤ Real.log Y := hlogY₀.trans (Real.log_le_log hY₀pos hbig)
    have hYX : X₅ ^ 2 ≤ Y := (le_max_left _ _).trans hbig
    have hYC : Cτ ^ 32 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
    refine (bv_grande hA hC₅ hS hCτ hτbd hY hlogY hYX hYC hQ a t htY).trans ?_
    have h1 : 48 * 2 ^ (A + 2) * C₅ + 1 ≤ 48 * 2 ^ (A + 2) * C₅ + 1 + K₀ := by linarith
    have h2 : 0 ≤ Y / (Real.log Y) ^ A := by positivity
    calc (48 * 2 ^ (A + 2) * C₅ + 1) * Y / (Real.log Y) ^ A
        = (48 * 2 ^ (A + 2) * C₅ + 1) * (Y / (Real.log Y) ^ A) := by ring
      _ ≤ (48 * 2 ^ (A + 2) * C₅ + 1 + K₀) * (Y / (Real.log Y) ^ A) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
  · have hsmall : Y < Y₀ := not_le.mp hbig
    have hE : ∀ q ∈ Icc 1 ⌊Q⌋₊,
        |∑ n ∈ (Icc 1 (t q)).filter (fun n => n % q = a q % q), (moebius n : ℝ)| ≤ Y := by
      intro q _
      calc _ ≤ ∑ n ∈ (Icc 1 (t q)).filter (fun n => n % q = a q % q), |(moebius n : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ (Icc 1 (t q)).filter (fun n => n % q = a q % q), (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => by exact_mod_cast abs_moebius_le_one
        _ = (((Icc 1 (t q)).filter (fun n => n % q = a q % q)).card : ℝ) := by simp
        _ ≤ ((Icc 1 (t q)).card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
        _ = t q := by simp
        _ ≤ Y := htY q
    have hQ1 : ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Real.sqrt Y₀ / (Real.log 2) ^ (A + 10) := by
      rcases le_or_gt Q 0 with hQ0 | hQ0
      · rw [Nat.floor_of_nonpos hQ0]; simp; positivity
      · have hl2 : (Real.log 2) ^ (A + 10) ≤ (Real.log Y) ^ (A + 10) :=
          Real.rpow_le_rpow hlog2.le (Real.log_le_log (by norm_num) hY) (by positivity)
        calc ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Q := Nat.floor_le hQ0.le
          _ ≤ Real.sqrt Y / (Real.log Y) ^ (A + 10) := hQ
          _ ≤ Real.sqrt Y₀ / (Real.log Y) ^ (A + 10) :=
              div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hsmall.le) (by positivity)
          _ ≤ Real.sqrt Y₀ / (Real.log 2) ^ (A + 10) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hlog2 _) hl2
    have hlogA : (Real.log Y) ^ A ≤ (Real.log Y₀) ^ A :=
      Real.rpow_le_rpow hLY.le (Real.log_le_log hY0 hsmall.le) hA.le
    have hLA : 0 < (Real.log Y) ^ A := Real.rpow_pos_of_pos hLY _
    calc ∑ q ∈ Icc 1 ⌊Q⌋₊,
          |∑ n ∈ (Icc 1 (t q)).filter (fun n => n % q = a q % q), (moebius n : ℝ)|
        ≤ ∑ _q ∈ Icc 1 ⌊Q⌋₊, Y := Finset.sum_le_sum hE
      _ = (⌊Q⌋₊ : ℝ) * Y := by simp
      _ ≤ (Real.sqrt Y₀ / (Real.log 2) ^ (A + 10)) * Y :=
          mul_le_mul_of_nonneg_right hQ1 hY0.le
      _ = K₀ * Y / (Real.log Y₀) ^ A := by
          rw [hK₀def]; field_simp
      _ ≤ K₀ * Y / (Real.log Y) ^ A :=
          div_le_div_of_nonneg_left (by positivity) hLA hlogA
      _ ≤ (48 * 2 ^ (A + 2) * C₅ + 1 + K₀) * Y / (Real.log Y) ^ A := by
          have h1 : K₀ ≤ 48 * 2 ^ (A + 2) * C₅ + 1 + K₀ := by
            have : 0 ≤ 48 * 2 ^ (A + 2) * C₅ + 1 := by positivity
            linarith
          have h2 : 0 ≤ Y / (Real.log Y) ^ A := by positivity
          calc K₀ * Y / (Real.log Y) ^ A = K₀ * (Y / (Real.log Y) ^ A) := by ring
            _ ≤ (48 * 2 ^ (A + 2) * C₅ + 1 + K₀) * (Y / (Real.log Y) ^ A) :=
                mul_le_mul_of_nonneg_right h1 h2
            _ = _ := by ring

end BVMu

#print axioms BVMu.cond_ej
#print axioms BVMu.bv_grande
#print axioms BVMu.bv_sem_peso
