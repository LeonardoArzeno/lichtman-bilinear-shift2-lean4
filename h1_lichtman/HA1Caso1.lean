/-
# Lema A.1 de Lü–Wang–Wu, parte 4: o caso A ≤ B₀   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "podemos tentar formalizar o lema A.1?" — "o Lema A.1 de Lü–Wang–Wu";
  "continue até terminar". Quarto passo: a estimativa (A.1) quando A ≤ B₀.

DEFINIÇÕES
  Kdiv   = (Nat.divisorRpowBoundConst (1/20))²·1849   (constante da cota de divisores da PaperLib).
  Ccaso1 = 32768·Kdiv + 165.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `fator_le` : τ(m)²·√m·(2 log m + 3)² ≤ Kdiv·m^{7/10} (m ≥ 1).
  * `pot_A` : A^e ≤ A·A^{−1/100} para A ≥ 1, e ≤ 99/100.
  * `etorc_unif` : se 1 ≤ A ≤ B₀, A ≤ m ≤ 16AS, s ≤ S, 0 ≤ L ≤ 15B₀, então
      Etorc m s L ≤ 2048·Kdiv·S²·A^{7/10}·B₀/A.
  * `fibra_zero` : se u ≢ u₀ (mod S), a fibra sobre u é vazia.
  * `fibra_rho` : para u na soma, |fibraA1 … u − ρ_S(u)·(b₃ − a₃)(b₂ − a₂)B₀/S²| ≤
      2048·Kdiv·S²·A^{7/10}·B₀/A.
  * `card_SL_kappa_gen` : (6/π²)/|SL₂(ℤ/Sℤ)| = κ_S/S³ (S livre de quadrados).
  * `log16_le` : log(16A) ≤ 8·√A.
  * `caso1` : para 2 ≤ A ≤ B₀, S ≥ 1 livre de quadrados, g₀ ∈ SL₂(ℤ/Sℤ), [a₁, b₁], [a₂, b₂] ⊆ [1, 16]
    e [a₃, b₃] ⊆ [0, 1]:
      |contaA1 − A·B₀·(b₁−a₁)(b₂−a₂)(b₃−a₃)·(6/π²)/|SL₂(ℤ/Sℤ)||
        ≤ Ccaso1·A·B₀·S²·min(A, B₀)^{−1/100}.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * A cota de divisores τ(n) ≤ C(ε)·n^ε é `Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow`
    (PaperLib, commit 73c76b4, SmoothNumbers/DivisorTotient). As demais peças vêm de HA1Hiperbole,
    HA1Mudanca e HA1Principal.
-/
import HA1Principal
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. Cotas de potências -/

/-- Constante da cota de divisores e logaritmo. -/
noncomputable def Kdiv : ℝ := (Nat.divisorRpowBoundConst (1 / 20)) ^ 2 * 1849

theorem Kdiv_pos : 0 < Kdiv := by
  unfold Kdiv
  have := Nat.divisorRpowBoundConst_pos (by norm_num : (0 : ℝ) < 1 / 20)
  positivity

/-- `τ(m)²·√m·(2 log m + 3)² ≤ Kdiv·m^{7/10}`. -/
theorem fator_le {m : ℕ} (hm : 1 ≤ m) :
    (m.divisors.card : ℝ) ^ 2 * Real.sqrt m * (2 * Real.log m + 3) ^ 2 ≤
      Kdiv * (m : ℝ) ^ (7 / 10 : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set t : ℝ := (m : ℝ) ^ (1 / 20 : ℝ) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 1 ≤ t := Real.one_le_rpow hm1 (by norm_num)
  have hτ := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by norm_num : (0 : ℝ) < 1 / 20) m
  rw [← ht] at hτ
  have hD : 0 ≤ Nat.divisorRpowBoundConst (1 / 20) :=
    (Nat.divisorRpowBoundConst_pos (by norm_num)).le
  have hlog : 2 * Real.log m + 3 ≤ 43 * t := by
    have h1 := Real.log_le_rpow_div hm0.le (by norm_num : (0 : ℝ) < 1 / 20)
    rw [← ht] at h1
    have : t / (1 / 20) = 20 * t := by ring
    linarith
  have hlog0 : 0 ≤ 2 * Real.log m + 3 := by have := Real.log_nonneg hm1; linarith
  have hpow : ∀ k : ℕ, t ^ k = (m : ℝ) ^ ((k : ℝ) / 20) := by
    intro k
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    congr 1; ring
  have hsq : Real.sqrt m = t ^ 10 := by
    rw [Real.sqrt_eq_rpow, hpow]; norm_num
  have h7 : (m : ℝ) ^ (7 / 10 : ℝ) = t ^ 14 := by
    rw [hpow]; norm_num
  have hτ0 : (0 : ℝ) ≤ m.divisors.card := by positivity
  rw [hsq, h7]
  calc (m.divisors.card : ℝ) ^ 2 * t ^ 10 * (2 * Real.log m + 3) ^ 2
      ≤ (Nat.divisorRpowBoundConst (1 / 20) * t) ^ 2 * t ^ 10 * (43 * t) ^ 2 := by
        gcongr
    _ = Kdiv * t ^ 14 := by unfold Kdiv; ring

/-- `A^e ≤ A·A^{-1/100}` para `A ≥ 1` e `e ≤ 99/100`. -/
theorem pot_A {A e : ℝ} (hA : 1 ≤ A) (he : e ≤ 99 / 100) :
    A ^ e ≤ A * A ^ (-(1 / 100 : ℝ)) := by
  have hA0 : 0 < A := by linarith
  have : A * A ^ (-(1 / 100 : ℝ)) = A ^ (99 / 100 : ℝ) := by
    rw [show (99 / 100 : ℝ) = 1 + (-(1 / 100 : ℝ)) by norm_num, Real.rpow_add hA0, Real.rpow_one]
  rw [this]
  exact Real.rpow_le_rpow_of_exponent_le hA he

/-- Cota uniforme de `Etorc` nas condições do caso `A ≤ B₀`. -/
theorem etorc_unif {A B₀ L : ℝ} {m s S : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B₀) (hS : 1 ≤ S)
    (hm : 1 ≤ m) (hAm : A ≤ m) (hmS : (m : ℝ) ≤ 16 * A * S) (hs : s ≤ S) (hL0 : 0 ≤ L)
    (hL : L ≤ 15 * B₀) :
    Etorc m s L ≤ 2048 * Kdiv * (S : ℝ) ^ 2 * A ^ (7 / 10 : ℝ) * B₀ / A := by
  have hA0 : 0 < A := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hSR : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hsR : (s : ℝ) ≤ S := by exact_mod_cast hs
  unfold Etorc
  have hf := fator_le hm
  have h1 : 1 + L / m ≤ 16 * B₀ / A := by
    have : L / m ≤ 15 * B₀ / A := by
      calc L / m ≤ 15 * B₀ / m := div_le_div_of_nonneg_right hL hm0.le
        _ ≤ 15 * B₀ / A := div_le_div_of_nonneg_left (by linarith) hA0 hAm
    have h2 : 1 ≤ B₀ / A := by rw [le_div_iff₀ hA0]; linarith
    have : 16 * B₀ / A = B₀ / A + 15 * B₀ / A := by ring
    linarith
  have h2 : (m : ℝ) ^ (7 / 10 : ℝ) ≤ 16 * A ^ (7 / 10 : ℝ) * S := by
    calc (m : ℝ) ^ (7 / 10 : ℝ) ≤ (16 * A * S) ^ (7 / 10 : ℝ) :=
          Real.rpow_le_rpow hm0.le hmS (by norm_num)
      _ = (16 : ℝ) ^ (7 / 10 : ℝ) * A ^ (7 / 10 : ℝ) * (S : ℝ) ^ (7 / 10 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ 16 * A ^ (7 / 10 : ℝ) * S := by
          have e1 : (16 : ℝ) ^ (7 / 10 : ℝ) ≤ 16 := by
            calc (16 : ℝ) ^ (7 / 10 : ℝ) ≤ (16 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 16 := Real.rpow_one 16
          have e2 : (S : ℝ) ^ (7 / 10 : ℝ) ≤ S := by
            calc (S : ℝ) ^ (7 / 10 : ℝ) ≤ (S : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hSR (by norm_num)
              _ = S := Real.rpow_one _
          have hA7 : 0 ≤ A ^ (7 / 10 : ℝ) := by positivity
          have hS7 : 0 ≤ (S : ℝ) ^ (7 / 10 : ℝ) := by positivity
          calc (16 : ℝ) ^ (7 / 10 : ℝ) * A ^ (7 / 10 : ℝ) * (S : ℝ) ^ (7 / 10 : ℝ)
              ≤ 16 * A ^ (7 / 10 : ℝ) * (S : ℝ) ^ (7 / 10 : ℝ) := by gcongr
            _ ≤ 16 * A ^ (7 / 10 : ℝ) * S := by gcongr
  have hK := Kdiv_pos
  have hτ0 : 0 ≤ (m.divisors.card : ℝ) ^ 2 * Real.sqrt m * (2 * Real.log m + 3) ^ 2 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm)
    positivity
  have hL1 : 0 ≤ 1 + L / m := by positivity
  calc 8 * (s : ℝ) * (m.divisors.card : ℝ) ^ 2 * Real.sqrt m * (2 * Real.log m + 3) ^ 2 *
        (1 + L / m)
      = 8 * (s : ℝ) * ((m.divisors.card : ℝ) ^ 2 * Real.sqrt m * (2 * Real.log m + 3) ^ 2) *
          (1 + L / m) := by ring
    _ ≤ 8 * (S : ℝ) * (Kdiv * (16 * A ^ (7 / 10 : ℝ) * S)) * (16 * B₀ / A) := by
        have hX : (m.divisors.card : ℝ) ^ 2 * Real.sqrt m * (2 * Real.log m + 3) ^ 2 ≤
            Kdiv * (16 * A ^ (7 / 10 : ℝ) * S) :=
          hf.trans (mul_le_mul_of_nonneg_left h2 hK.le)
        have h8 : 8 * (s : ℝ) ≤ 8 * S := by linarith
        exact mul_le_mul (mul_le_mul h8 hX hτ0 (by positivity)) h1 hL1 (by positivity)
    _ = 2048 * Kdiv * (S : ℝ) ^ 2 * A ^ (7 / 10 : ℝ) * B₀ / A := by ring

/-! ## 2. A fibra fora da classe de `u₀` é vazia; a fibra na classe, em termos de ρ -/

open Classical in
theorem fibra_zero {S : ℕ} (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) {u : ℕ}
    (hu : (u : ZMod S) ≠ g₀ 0 0) (B₀ a₂ b₂ a₃ b₃ : ℝ) :
    fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u = 0 := by
  unfold fibraA1
  rw [card_eq_zero, filter_eq_empty_iff]
  intro v _ h
  exact hu h.2.2.2.2.2.1

theorem fibra_rho {A B₀ : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B₀) {S : ℕ} [NeZero S] (hS : Squarefree S)
    (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 1 ≤ a₁) (hb₁ : b₁ ≤ 16) (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 16)
    (ha₃ : 0 ≤ a₃) (hab₃ : a₃ ≤ b₃) (hb₃ : b₃ ≤ 1) {u : ℕ}
    (hu : u ∈ (Icc 1 ⌊16 * A⌋₊).filter (fun u : ℕ => (a₁ ≤ (u : ℝ) / A ∧ (u : ℝ) / A ≤ b₁) ∧
        (u : ZMod S) = g₀ 0 0)) :
    |(fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u : ℝ) -
        rhoS S u * ((b₃ - a₃) * (b₂ - a₂) * B₀ / (S : ℝ) ^ 2)| ≤
      2048 * Kdiv * (S : ℝ) ^ 2 * A ^ (7 / 10 : ℝ) * B₀ / A := by
  have hA0 : 0 < A := by linarith
  rw [mem_filter, mem_Icc] at hu
  obtain ⟨⟨hu1, huL⟩, ⟨h1, h2⟩, hu₀⟩ := hu
  have huR1 : a₁ * A ≤ u := by rw [le_div_iff₀ hA0] at h1; linarith
  have huR2 : (u : ℝ) ≤ 16 * A := by
    have : (u : ℝ) ≤ ⌊16 * A⌋₊ := by exact_mod_cast huL
    exact this.trans (Nat.floor_le (by linarith))
  have hu2 : 2 ≤ u := by
    have : (2 : ℝ) ≤ u := by nlinarith
    exact_mod_cast this
  obtain ⟨hSS, hcop12, hS1u, hcopu2⟩ := fatos_S12 hS u
  have hSpos : 1 ≤ S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hS1pos : 1 ≤ Nat.gcd u S := Nat.gcd_pos_of_pos_left _ (by omega)
  have hS2pos : 1 ≤ S / Nat.gcd u S := by
    rcases Nat.eq_zero_or_pos (S / Nat.gcd u S) with h | h
    · rw [h, mul_zero] at hSS; omega
    · exact h
  obtain ⟨y, hy, hb⟩ := fibra_cota (B₀ := B₀) g₀ hS hu2 hu₀ (by linarith) ha₂ hab₂ hb₂ ha₃ hab₃ hb₃
  rw [nUnid_eq (by omega) hSpos hy] at hb
  have hS1R : (0 : ℝ) < Nat.gcd u S := by exact_mod_cast hS1pos
  have hS2R : (0 : ℝ) < ((S / Nat.gcd u S : ℕ) : ℝ) := by exact_mod_cast hS2pos
  have huR : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hSR : (S : ℝ) = Nat.gcd u S * ((S / Nat.gcd u S : ℕ) : ℝ) := by exact_mod_cast hSS
  have heq : (u : ℝ) * rhoS S u / ((u * Nat.gcd u S : ℕ) : ℝ) ^ 2 *
        ((b₃ - a₃) * u / ((S / Nat.gcd u S : ℕ) : ℝ)) *
        ((b₂ - a₂) * B₀ / ((S / Nat.gcd u S : ℕ) : ℝ)) =
      rhoS S u * ((b₃ - a₃) * (b₂ - a₂) * B₀ / (S : ℝ) ^ 2) := by
    rw [hSR]; push_cast; field_simp; try ring
  rw [heq] at hb
  refine hb.trans ?_
  apply etorc_unif (by linarith) hAB hSpos (by nlinarith) _ _ (Nat.gcd_le_right _ (by omega))
  · apply div_nonneg _ hS2R.le; nlinarith
  · rw [div_le_iff₀ hS2R]
    have : (1 : ℝ) ≤ ((S / Nat.gcd u S : ℕ) : ℝ) := by exact_mod_cast hS2pos
    nlinarith
  · push_cast
    have : (1 : ℝ) ≤ Nat.gcd u S := by exact_mod_cast hS1pos
    nlinarith
  · push_cast
    have h3 : ((Nat.gcd u S : ℕ) : ℝ) ≤ S := by exact_mod_cast Nat.gcd_le_right _ (by omega)
    have h4 : (0 : ℝ) ≤ Nat.gcd u S := by positivity
    calc (u : ℝ) * (Nat.gcd u S : ℕ) ≤ (16 * A) * S := mul_le_mul huR2 h3 h4 (by linarith)
      _ = 16 * A * S := by ring

/-- `|SL₂(ℤ/Sℤ)|` em termos de κ_S, para `S` livre de quadrados. -/
theorem card_SL_kappa_gen {S : ℕ} [NeZero S] (hS : Squarefree S) :
    (6 / Real.pi ^ 2) / (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) =
      kappaS S / (S : ℝ) ^ 3 := by
  obtain ⟨ps, hps, rfl⟩ : ∃ ps : Finset ℕ, (∀ p ∈ ps, p.Prime) ∧ Sps ps = S :=
    ⟨S.primeFactors, fun p hp => Nat.prime_of_mem_primeFactors hp, by
      unfold Sps; rw [prod_coe_sort S.primeFactors (fun i => i)]
      exact Nat.prod_primeFactors_of_squarefree hS⟩
  haveI : ∀ i : ps, NeZero (i : ℕ) := fun i => ⟨(hps i i.2).ne_zero⟩
  exact card_SL_kappa hps


/-! ## 3. O caso `A ≤ B₀` -/

/-- `log(16A) ≤ 8·√A`. -/
theorem log16_le {A : ℝ} (hA : 0 < A) : Real.log (16 * A) ≤ 8 * A ^ (1 / 2 : ℝ) := by
  have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 16 * A) (by norm_num : (0 : ℝ) < 1 / 2)
  have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Real.mul_rpow (by norm_num) hA.le, h16] at h
  linarith

/-- Constante final do caso `A ≤ B₀`. -/
noncomputable def Ccaso1 : ℝ := 32768 * Kdiv + 165

theorem Ccaso1_pos : 0 < Ccaso1 := by unfold Ccaso1; have := Kdiv_pos; positivity

/-- **Lema A.1 de Lü–Wang–Wu no caso `A ≤ B₀`**. -/
theorem caso1 {A B₀ : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B₀) {S : ℕ} [NeZero S] (hS : Squarefree S)
    (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 16) (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂)
    (hb₂ : b₂ ≤ 16) (ha₃ : 0 ≤ a₃) (hab₃ : a₃ ≤ b₃) (hb₃ : b₃ ≤ 1) :
    |(contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) -
        A * B₀ * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * (6 / Real.pi ^ 2) /
          (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ)|
      ≤ Ccaso1 * A * B₀ * (S : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)) := by
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hB0 : 0 < B₀ := by linarith
  have hSpos : 1 ≤ S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hSR : (1 : ℝ) ≤ S := by exact_mod_cast hSpos
  rw [min_eq_left hAB]
  set U₁ := (Icc 1 ⌊16 * A⌋₊).filter (fun u : ℕ => a₁ ≤ (u : ℝ) / A ∧ (u : ℝ) / A ≤ b₁)
    with hU₁
  set U := (Icc 1 ⌊16 * A⌋₊).filter (fun u : ℕ => (a₁ ≤ (u : ℝ) / A ∧ (u : ℝ) / A ≤ b₁) ∧
    (u : ZMod S) = g₀ 0 0) with hU
  have hsoma : (contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) =
      ∑ u ∈ U, (fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u : ℝ) := by
    rw [contaA1_soma, Nat.cast_sum]
    rw [← sum_filter_add_sum_filter_not U₁ (fun u : ℕ => (u : ZMod S) = g₀ 0 0)]
    have h0 : ∑ u ∈ U₁.filter (fun u : ℕ => ¬ (u : ZMod S) = g₀ 0 0),
        (fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u : ℝ) = 0 := by
      refine sum_eq_zero fun u hu => ?_
      rw [mem_filter] at hu
      rw [fibra_zero g₀ hu.2]; simp
    rw [h0, add_zero, hU₁, filter_filter]
  set Q : ℝ := (b₃ - a₃) * (b₂ - a₂) * B₀ / (S : ℝ) ^ 2 with hQ
  set E : ℝ := 2048 * Kdiv * (S : ℝ) ^ 2 * A ^ (7 / 10 : ℝ) * B₀ / A with hE
  have hQ0 : 0 ≤ Q := by
    rw [hQ]; apply div_nonneg _ (by positivity)
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) hB0.le
  have hQ15 : Q ≤ 15 * B₀ := by
    rw [hQ, div_le_iff₀ (by positivity)]
    have h1 : (b₃ - a₃) * (b₂ - a₂) ≤ 1 * 15 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have h2 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
    have h3 : (b₃ - a₃) * (b₂ - a₂) * B₀ ≤ 15 * B₀ := by nlinarith
    nlinarith
  -- parte 1: as fibras
  have hfib : |∑ u ∈ U, (fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u : ℝ) - Q * ∑ u ∈ U, rhoS S u| ≤
      U.card * E := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [show (U.card : ℝ) * E = ∑ _u ∈ U, E by rw [sum_const, nsmul_eq_mul]]
    refine sum_le_sum fun u hu => ?_
    have := fibra_rho hA hAB hS g₀ ha₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃ hu
    rw [mul_comm Q]
    exact this
  have hcardU : (U.card : ℝ) ≤ 16 * A := by
    have h1 : U.card ≤ ⌊16 * A⌋₊ := (card_filter_le _ _).trans (by simp)
    have h2 : ((⌊16 * A⌋₊ : ℕ) : ℝ) ≤ 16 * A := Nat.floor_le (by linarith)
    exact (Nat.cast_le.mpr h1).trans h2
  -- parte 2: a soma de ρ
  have hrho := soma_rho (g₀ 0 0) hA1 ha₁ hab₁ hb₁
  -- o termo principal
  have hmain : A * B₀ * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * (6 / Real.pi ^ 2) /
      (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) =
      Q * ((b₁ - a₁) * A * kappaS S / S) := by
    rw [mul_div_assoc, card_SL_kappa_gen hS, hQ]
    field_simp
  rw [hsoma, hmain]
  have hsplit : ∑ u ∈ U, (fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u : ℝ) - Q * ((b₁ - a₁) * A * kappaS S / S) =
      (∑ u ∈ U, (fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u : ℝ) - Q * ∑ u ∈ U, rhoS S u) +
        Q * (∑ u ∈ U, rhoS S u - (b₁ - a₁) * A * kappaS S / S) := by ring
  rw [hsplit]
  have hE0 : 0 ≤ E := by rw [hE]; have := Kdiv_pos; positivity
  have hT1 : |∑ u ∈ U, (fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u : ℝ) - Q * ∑ u ∈ U, rhoS S u| ≤
      32768 * Kdiv * (S : ℝ) ^ 2 * A ^ (7 / 10 : ℝ) * B₀ := by
    refine hfib.trans ?_
    calc (U.card : ℝ) * E ≤ 16 * A * E := mul_le_mul_of_nonneg_right hcardU hE0
      _ = 32768 * Kdiv * (S : ℝ) ^ 2 * A ^ (7 / 10 : ℝ) * B₀ := by
          rw [hE]; field_simp; ring
  have hT2 : |Q * (∑ u ∈ U, rhoS S u - (b₁ - a₁) * A * kappaS S / S)| ≤
      165 * B₀ * A ^ (1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hQ0]
    have hlog := log16_le hA0
    have hsq1 : 1 ≤ A ^ (1 / 2 : ℝ) := Real.one_le_rpow hA1 (by norm_num)
    have h3 : 3 + Real.log (16 * A) ≤ 11 * A ^ (1 / 2 : ℝ) := by linarith
    calc Q * |∑ u ∈ U, rhoS S u - (b₁ - a₁) * A * kappaS S / S| ≤ (15 * B₀) * (11 * A ^ (1 / 2 : ℝ)) :=
          mul_le_mul hQ15 (hrho.trans h3) (abs_nonneg _) (by positivity)
      _ = 165 * B₀ * A ^ (1 / 2 : ℝ) := by ring
  have hp1 := pot_A hA1 (by norm_num : (7 / 10 : ℝ) ≤ 99 / 100)
  have hp2 := pot_A hA1 (by norm_num : (1 / 2 : ℝ) ≤ 99 / 100)
  have hS2 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
  have hAA : 0 ≤ A * A ^ (-(1 / 100 : ℝ)) := by positivity
  have hK := Kdiv_pos
  have hfin1 : 32768 * Kdiv * (S : ℝ) ^ 2 * A ^ (7 / 10 : ℝ) * B₀ ≤
      32768 * Kdiv * A * B₀ * (S : ℝ) ^ 2 * A ^ (-(1 / 100 : ℝ)) := by
    have : 32768 * Kdiv * (S : ℝ) ^ 2 * B₀ * A ^ (7 / 10 : ℝ) ≤
        32768 * Kdiv * (S : ℝ) ^ 2 * B₀ * (A * A ^ (-(1 / 100 : ℝ))) :=
      mul_le_mul_of_nonneg_left hp1 (by positivity)
    nlinarith
  have hfin2 : 165 * B₀ * A ^ (1 / 2 : ℝ) ≤ 165 * A * B₀ * (S : ℝ) ^ 2 * A ^ (-(1 / 100 : ℝ)) := by
    have h1 : 165 * B₀ * A ^ (1 / 2 : ℝ) ≤ 165 * B₀ * (A * A ^ (-(1 / 100 : ℝ))) :=
      mul_le_mul_of_nonneg_left hp2 (by positivity)
    have h2 : 165 * B₀ * (A * A ^ (-(1 / 100 : ℝ))) ≤
        165 * B₀ * (A * A ^ (-(1 / 100 : ℝ))) * (S : ℝ) ^ 2 := by
      have : 0 ≤ 165 * B₀ * (A * A ^ (-(1 / 100 : ℝ))) := by positivity
      nlinarith
    calc 165 * B₀ * A ^ (1 / 2 : ℝ) ≤ 165 * B₀ * (A * A ^ (-(1 / 100 : ℝ))) * (S : ℝ) ^ 2 :=
          h1.trans h2
      _ = 165 * A * B₀ * (S : ℝ) ^ 2 * A ^ (-(1 / 100 : ℝ)) := by ring
  calc |(∑ u ∈ U, (fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u : ℝ) - Q * ∑ u ∈ U, rhoS S u) +
        Q * (∑ u ∈ U, rhoS S u - (b₁ - a₁) * A * kappaS S / S)|
      ≤ |∑ u ∈ U, (fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u : ℝ) - Q * ∑ u ∈ U, rhoS S u| +
        |Q * (∑ u ∈ U, rhoS S u - (b₁ - a₁) * A * kappaS S / S)| := abs_add_le _ _
    _ ≤ 32768 * Kdiv * A * B₀ * (S : ℝ) ^ 2 * A ^ (-(1 / 100 : ℝ)) +
        165 * A * B₀ * (S : ℝ) ^ 2 * A ^ (-(1 / 100 : ℝ)) := by linarith
    _ = Ccaso1 * A * B₀ * (S : ℝ) ^ 2 * A ^ (-(1 / 100 : ℝ)) := by unfold Ccaso1; ring

end H1Lichtman

#print axioms H1Lichtman.fator_le
#print axioms H1Lichtman.etorc_unif
#print axioms H1Lichtman.fibra_rho
#print axioms H1Lichtman.card_SL_kappa_gen
#print axioms H1Lichtman.caso1
