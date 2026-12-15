/-
# Lema A.1 de Lü–Wang–Wu, parte 5: a involução e o lema inteiro   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "podemos tentar formalizar o lema A.1?" — "o Lema A.1 de Lü–Wang–Wu";
  "continue até terminar". Último passo: o caso B₀ < A pela involução de Lü–Wang–Wu, e o lema.

DEFINIÇÕES
  gTil g₀ = (v₀, v₀ − d₀; u₀, u₀ − c₀) ∈ SL₂(ℤ/Sℤ) para g₀ = (u₀ c₀; v₀ d₀).
  Cfin    = Ccaso1 + 225.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `inv_cA`, `inv_dA` : para u ≥ 1, v ≥ 2, mdc(u, v) = 1, a completação normalizada de (v, u) é
    (v, v − d; u, u − c): cA(v, u) = v − dA(u, v) e dA(v, u) = u − cA(u, v).
  * `inv_congrA` : g ≡ g₀ (mod S) ⇔ g̃ ≡ g̃₀ (mod S).
  * `inv_razao` : cA(v, u)/v = 1 − cA(u, v)/u − 1/(uv).
  * `conta_le_inv`, `conta_ge_inv` : (A, B₀ ≥ 2, a₁, a₂ ≥ 1)
      contaA1(A, B₀, g₀, I₁, I₂, [a₃, b₃]) ≤ contaA1(B₀, A, g̃₀, I₂, I₁, [max(0, 1 − b₃ − 1/(AB₀)), 1 − a₃]),
      contaA1(B₀, A, g̃₀, I₂, I₁, [1 − b₃, 1 − a₃ − 1/(AB₀)]) ≤ contaA1(A, B₀, g₀, I₁, I₂, [a₃, b₃]).
  * `fator_ge_um` : A·B₀·S²·min(A, B₀)^{−1/100} ≥ 1 (A, B₀ ≥ 2, S ≥ 1).
  * `arit_sup`, `arit_inf`, `arit_peq` : comparações dos termos principais.
  * `caso2` : o enunciado (A.1) para B₀ < A, com erro Ccaso1·A·B₀·S²·min(A, B₀)^{−1/100} + 225.
  * `lemaA1_provado` : **`LemaA1 Cfin`** — o Lema A.1 de Lü–Wang–Wu (enunciado de H13LemaA1).

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * O caso A ≤ B₀ é `caso1` (HA1Caso1). A involução g ↦ g̃ e o argumento de sanduíche com 1/(AB₀)
    seguem o fim da prova do Lema A.1 em Lü–Wang–Wu (arXiv 2610.20242, Apêndice A).
-/
import HA1Caso1
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. A involução `g = (u c; v d) ↦ g̃ = (v, v − d; u, u − c)` -/

/-- `g̃₀ = (v₀, v₀ − d₀; u₀, u₀ − c₀)` em SL₂(ℤ/Sℤ). -/
def gTil {S : ℕ} (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod S) :=
  Matrix.SpecialLinearGroup.mk !![g₀ 1 0, g₀ 1 0 - g₀ 1 1; g₀ 0 0, g₀ 0 0 - g₀ 0 1] (by
    rw [Matrix.det_fin_two_of]
    have h := Matrix.SpecialLinearGroup.det_coe g₀
    rw [Matrix.det_fin_two] at h
    linear_combination h)

theorem gTil_ent {S : ℕ} (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) :
    gTil g₀ 0 0 = g₀ 1 0 ∧ gTil g₀ 0 1 = g₀ 1 0 - g₀ 1 1 ∧ gTil g₀ 1 0 = g₀ 0 0 ∧
      gTil g₀ 1 1 = g₀ 0 0 - g₀ 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gTil]

/-- `cA(v, u) = v − dA(u, v)`. -/
theorem inv_cA {u v : ℕ} (hu : 1 ≤ u) (hv : 2 ≤ v) (hcop : Nat.Coprime u v) :
    (cA (v, u) : ℤ) = v - dA (u, v) := by
  have hdet := det_A (v := (u, v)) hu hcop
  simp only at hdet
  have hc0 : (0 : ℤ) ≤ cA (u, v) := by positivity
  have hcu : (cA (u, v) : ℤ) < u := by exact_mod_cast cA_lt (v := (u, v)) hu
  set d := dA (u, v) with hd
  set c : ℤ := (cA (u, v) : ℤ) with hc
  have hu0 : (0 : ℤ) < u := by exact_mod_cast (by omega : 0 < u)
  have hv0 : (0 : ℤ) ≤ v := by positivity
  have hd1 : 1 ≤ d := by
    by_contra h
    push_neg at h
    have h1 : (u : ℤ) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0.le (by omega)
    have h2 : (0 : ℤ) ≤ c * v := mul_nonneg hc0 hv0
    linarith
  have hdv : d < v := by
    have h1 : c * (v : ℤ) ≤ ((u : ℤ) - 1) * v := mul_le_mul_of_nonneg_right (by linarith) hv0
    have hv2 : (2 : ℤ) ≤ v := by exact_mod_cast hv
    have h2 : (u : ℤ) * d < u * v := by nlinarith
    exact lt_of_mul_lt_mul_left h2 hu0.le
  symm
  apply cA_unico (u := v) (v := u) (by omega) (by linarith) (by linarith)
  exact ⟨u - c, by linear_combination (-1 : ℤ) * hdet⟩

/-- `dA(v, u) = u − cA(u, v)`. -/
theorem inv_dA {u v : ℕ} (hu : 1 ≤ u) (hv : 2 ≤ v) (hcop : Nat.Coprime u v) :
    dA (v, u) = u - cA (u, v) := by
  have h1 := inv_cA hu hv hcop
  have hdet := det_A (v := (u, v)) hu hcop
  simp only at hdet
  show (1 + (cA (v, u) : ℤ) * u) / v = u - cA (u, v)
  rw [h1]
  have : 1 + ((v : ℤ) - dA (u, v)) * u = v * (u - cA (u, v)) := by
    linear_combination (-1 : ℤ) * hdet
  rw [this]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (show v ≠ 0 by omega))

/-- A congruência é preservada pela involução. -/
theorem inv_congrA {S : ℕ} (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) {u v : ℕ}
    (hu : 1 ≤ u) (hv : 2 ≤ v) (hcop : Nat.Coprime u v) :
    congrA (gTil g₀) (v, u) ↔ congrA g₀ (u, v) := by
  have h1 := inv_cA hu hv hcop
  have h2 := inv_dA hu hv hcop
  have e1 : ((cA (v, u) : ℕ) : ZMod S) = (v : ZMod S) - (dA (u, v) : ZMod S) := by
    have := congrArg (fun z : ℤ => (z : ZMod S)) h1
    push_cast at this; exact this
  have e2 : ((dA (v, u) : ℤ) : ZMod S) = (u : ZMod S) - ((cA (u, v) : ℕ) : ZMod S) := by
    have := congrArg (fun z : ℤ => (z : ZMod S)) h2
    push_cast at this; exact this
  obtain ⟨g00, g01, g10, g11⟩ := gTil_ent g₀
  unfold congrA
  dsimp only
  rw [g00, g01, g10, g11, e1, e2]
  constructor
  · rintro ⟨hv', hc', hu', hd'⟩
    refine ⟨hu', ?_, hv', ?_⟩
    · linear_combination hu' - hd'
    · linear_combination hv' - hc'
  · rintro ⟨hu', hc', hv', hd'⟩
    refine ⟨hv', ?_, hu', ?_⟩
    · rw [hv', hd']
    · rw [hu', hc']

/-- `cA(v, u)/v = 1 − cA(u, v)/u − 1/(u v)`. -/
theorem inv_razao {u v : ℕ} (hu : 1 ≤ u) (hv : 2 ≤ v) (hcop : Nat.Coprime u v) :
    (cA (v, u) : ℝ) / v = 1 - (cA (u, v) : ℝ) / u - 1 / ((u : ℝ) * v) := by
  have h1 := inv_cA hu hv hcop
  have hdet := det_A (v := (u, v)) hu hcop
  simp only at hdet
  have h1R : (cA (v, u) : ℝ) = v - (dA (u, v) : ℝ) := by exact_mod_cast h1
  have hdetR : (u : ℝ) * (dA (u, v) : ℝ) - (cA (u, v) : ℝ) * v = 1 := by exact_mod_cast hdet
  have hu0 : (u : ℝ) ≠ 0 := by positivity
  have hv0 : (v : ℝ) ≠ 0 := by positivity
  have hd : (dA (u, v) : ℝ) = (1 + (cA (u, v) : ℝ) * v) / u := by
    field_simp; linarith
  rw [h1R, hd]
  field_simp
  ring

/-! ## 2. As duas inclusões -/

open Classical in
theorem conta_le_inv {A B₀ : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B₀) {S : ℕ}
    (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃ ≤
      contaA1 B₀ A S (gTil g₀) a₂ b₂ a₁ b₁ (max 0 (1 - b₃ - 1 / (A * B₀))) (1 - a₃) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B₀ := by linarith
  unfold contaA1
  refine card_le_card_of_injOn (fun p => (p.2, p.1)) ?_ ?_
  · intro p hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hu1, huL⟩, hv1, hvL⟩, hcop, h1a, h1b, h2a, h2b, h3a, h3b, hcg⟩ := hp
    have huA : A ≤ (p.1 : ℝ) := by rw [le_div_iff₀ hA0] at h1a; nlinarith
    have hvB : B₀ ≤ (p.2 : ℝ) := by rw [le_div_iff₀ hB0] at h2a; nlinarith
    have hu2 : 2 ≤ p.1 := by exact_mod_cast (show (2 : ℝ) ≤ p.1 by linarith)
    have hv2 : 2 ≤ p.2 := by exact_mod_cast (show (2 : ℝ) ≤ p.2 by linarith)
    have hraz := inv_razao (by omega) hv2 hcop
    have hpos : (0 : ℝ) < (p.1 : ℝ) * p.2 := by positivity
    have ht : 1 / ((p.1 : ℝ) * p.2) ≤ 1 / (A * B₀) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul huA hvB hB0.le (by linarith))
    have ht0 : 0 < 1 / ((p.1 : ℝ) * p.2) := by positivity
    have hy0 : (0 : ℝ) ≤ (cA (p.2, p.1) : ℝ) / p.2 := by positivity
    refine ⟨⟨⟨hv1, hvL⟩, hu1, huL⟩, Nat.Coprime.symm hcop, h2a, h2b, h1a, h1b, ?_, ?_,
      (inv_congrA g₀ (by omega) hv2 hcop).mpr hcg⟩
    · exact max_le hy0 (by rw [hraz]; linarith)
    · rw [hraz]; linarith
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1

open Classical in
theorem conta_ge_inv {A B₀ : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B₀) {S : ℕ}
    (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    contaA1 B₀ A S (gTil g₀) a₂ b₂ a₁ b₁ (1 - b₃) (1 - a₃ - 1 / (A * B₀)) ≤
      contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃ := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B₀ := by linarith
  unfold contaA1
  refine card_le_card_of_injOn (fun p => (p.2, p.1)) ?_ ?_
  · intro q hq
    simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_product, mem_Icc] at hq ⊢
    obtain ⟨⟨⟨hv1, hvL⟩, hu1, huL⟩, hcop, h2a, h2b, h1a, h1b, h3a, h3b, hcg⟩ := hq
    have huA : A ≤ (q.2 : ℝ) := by rw [le_div_iff₀ hA0] at h1a; nlinarith
    have hvB : B₀ ≤ (q.1 : ℝ) := by rw [le_div_iff₀ hB0] at h2a; nlinarith
    have hu2 : 2 ≤ q.2 := by exact_mod_cast (show (2 : ℝ) ≤ q.2 by linarith)
    have hv2 : 2 ≤ q.1 := by exact_mod_cast (show (2 : ℝ) ≤ q.1 by linarith)
    have hcop' : Nat.Coprime q.2 q.1 := Nat.Coprime.symm hcop
    have hraz := inv_razao (by omega) hv2 hcop'
    have ht : 1 / ((q.2 : ℝ) * q.1) ≤ 1 / (A * B₀) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul huA hvB hB0.le (by linarith))
    have ht0 : 0 < 1 / ((q.2 : ℝ) * q.1) := by positivity
    refine ⟨⟨⟨hu1, huL⟩, hv1, hvL⟩, hcop', h1a, h1b, h2a, h2b, ?_, ?_,
      (inv_congrA g₀ (by omega) hv2 hcop').mp hcg⟩
    · rw [hraz] at h3b; linarith
    · rw [hraz] at h3a; linarith
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1

/-! ## 3. O Lema A.1 -/

/-- A constante final. -/
noncomputable def Cfin : ℝ := Ccaso1 + 225

theorem Cfin_pos : 0 < Cfin := by unfold Cfin; have := Ccaso1_pos; linarith

/-- `A·B₀·S²·min(A, B₀)^{−1/100} ≥ 1`. -/
theorem fator_ge_um {A B₀ : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B₀) {S : ℕ} (hS : 1 ≤ S) :
    1 ≤ A * B₀ * (S : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)) := by
  set m := min A B₀ with hm
  have hm2 : 2 ≤ m := le_min hA hB
  have hm0 : 0 < m := by linarith
  have hAm : m ≤ A := min_le_left A B₀
  have hBm : m ≤ B₀ := min_le_right A B₀
  have h1 : m ^ (-(1 : ℝ)) ≤ m ^ (-(1 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : m ^ (-(1 : ℝ)) = 1 / m := by rw [Real.rpow_neg hm0.le, Real.rpow_one, one_div]
  have hSR : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ S := by exact_mod_cast hS
    nlinarith
  have h3 : m * m ≤ A * B₀ := mul_le_mul hAm hBm hm0.le (by linarith)
  have h4 : 1 ≤ A * B₀ * m ^ (-(1 / 100 : ℝ)) := by
    calc (1 : ℝ) ≤ m := by linarith
      _ = m * m * (1 / m) := by field_simp
      _ ≤ A * B₀ * m ^ (-(1 / 100 : ℝ)) := by
          rw [← h2]
          exact mul_le_mul h3 h1 (by positivity) (by positivity)
  have h5 : 0 ≤ A * B₀ * m ^ (-(1 / 100 : ℝ)) := by positivity
  calc (1 : ℝ) ≤ A * B₀ * m ^ (-(1 / 100 : ℝ)) := h4
    _ ≤ A * B₀ * m ^ (-(1 / 100 : ℝ)) * (S : ℝ) ^ 2 := le_mul_of_one_le_right h5 hSR
    _ = A * B₀ * (S : ℝ) ^ 2 * m ^ (-(1 / 100 : ℝ)) := by ring


/-- Aritmética: termo principal da cota superior. -/
theorem arit_sup {A B₀ I₁ I₂ d t K : ℝ} (hAB : 0 < A * B₀) (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂)
    (hI : I₁ * I₂ ≤ 225) (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (ht : t ≤ d + 1 / (A * B₀)) :
    B₀ * A * I₂ * I₁ * t * K ≤ A * B₀ * I₁ * I₂ * d * K + 225 := by
  have h0 : 0 ≤ B₀ * A * I₂ * I₁ * K := by
    have : 0 ≤ A * B₀ * (I₁ * I₂) * K := by positivity
    linarith [show B₀ * A * I₂ * I₁ * K = A * B₀ * (I₁ * I₂) * K by ring]
  have h1 : B₀ * A * I₂ * I₁ * t * K ≤ B₀ * A * I₂ * I₁ * (d + 1 / (A * B₀)) * K := by
    have := mul_le_mul_of_nonneg_left ht h0
    linarith [show B₀ * A * I₂ * I₁ * K * t = B₀ * A * I₂ * I₁ * t * K by ring,
      show B₀ * A * I₂ * I₁ * K * (d + 1 / (A * B₀)) =
        B₀ * A * I₂ * I₁ * (d + 1 / (A * B₀)) * K by ring]
  have h2 : B₀ * A * I₂ * I₁ * (d + 1 / (A * B₀)) * K = A * B₀ * I₁ * I₂ * d * K + I₁ * I₂ * K := by
    have hA' : A ≠ 0 := left_ne_zero_of_mul hAB.ne'
    have hB' : B₀ ≠ 0 := right_ne_zero_of_mul hAB.ne'
    field_simp; try ring
  have h3 : I₁ * I₂ * K ≤ 225 := by
    have := mul_le_mul hI hK1 hK0 (by norm_num)
    linarith
  linarith

/-- Aritmética: termo principal da cota inferior. -/
theorem arit_inf {A B₀ I₁ I₂ a₃ b₃ K : ℝ} (hAB : 0 < A * B₀) (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂)
    (hI : I₁ * I₂ ≤ 225) (hK0 : 0 ≤ K) (hK1 : K ≤ 1) :
    A * B₀ * I₁ * I₂ * (b₃ - a₃) * K - 225 ≤
      B₀ * A * I₂ * I₁ * (1 - a₃ - 1 / (A * B₀) - (1 - b₃)) * K := by
  have h2 : B₀ * A * I₂ * I₁ * (1 - a₃ - 1 / (A * B₀) - (1 - b₃)) * K =
      A * B₀ * I₁ * I₂ * (b₃ - a₃) * K - I₁ * I₂ * K := by
    have hA' : A ≠ 0 := left_ne_zero_of_mul hAB.ne'
    have hB' : B₀ ≠ 0 := right_ne_zero_of_mul hAB.ne'
    field_simp; try ring
  have h3 : I₁ * I₂ * K ≤ 225 := by
    have := mul_le_mul hI hK1 hK0 (by norm_num)
    linarith
  linarith

/-- Aritmética: intervalo `I₃` mais curto que `1/(A B₀)`. -/
theorem arit_peq {A B₀ I₁ I₂ a₃ b₃ K : ℝ} (hAB : 0 < A * B₀) (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂)
    (hI : I₁ * I₂ ≤ 225) (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hab : a₃ ≤ b₃)
    (hδ : b₃ - a₃ < 1 / (A * B₀)) :
    A * B₀ * I₁ * I₂ * (b₃ - a₃) * K ≤ 225 := by
  have h1 : A * B₀ * (b₃ - a₃) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hδ.le hAB.le
    rw [mul_one_div_cancel hAB.ne'] at this
    linarith
  have h2 : 0 ≤ A * B₀ * (b₃ - a₃) := mul_nonneg hAB.le (by linarith)
  have h3 : I₁ * I₂ * (A * B₀ * (b₃ - a₃)) ≤ 225 * 1 := mul_le_mul hI h1 h2 (by norm_num)
  have h4 : 0 ≤ I₁ * I₂ * (A * B₀ * (b₃ - a₃)) := by positivity
  have h5 : I₁ * I₂ * (A * B₀ * (b₃ - a₃)) * K ≤ 225 * 1 :=
    mul_le_mul (by linarith) hK1 hK0 (by norm_num)
  linarith [show A * B₀ * I₁ * I₂ * (b₃ - a₃) * K = I₁ * I₂ * (A * B₀ * (b₃ - a₃)) * K by ring]

/-- **O caso `B₀ < A`**, pela involução e pelo caso `A ≤ B₀` aplicado a `(B₀, A)`. -/
theorem caso2 {A B₀ : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B₀) (hBA : B₀ < A) {S : ℕ} [NeZero S]
    (hS : Squarefree S) (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S))
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 16) (ha₂ : 1 ≤ a₂)
    (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 16) (ha₃ : 0 ≤ a₃) (hab₃ : a₃ ≤ b₃) (hb₃ : b₃ ≤ 1) :
    |(contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) -
        A * B₀ * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * (6 / Real.pi ^ 2) /
          (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ)|
      ≤ Ccaso1 * A * B₀ * (S : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)) + 225 := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B₀ := by linarith
  have hAB : 0 < A * B₀ := by positivity
  have hδ0 : 0 ≤ 1 / (A * B₀) := by positivity
  have hI₁ : 0 ≤ b₁ - a₁ := by linarith
  have hI₂ : 0 ≤ b₂ - a₂ := by linarith
  have hI : (b₁ - a₁) * (b₂ - a₂) ≤ 225 := by
    have h1 : b₁ - a₁ ≤ 15 := by linarith
    have h2 : b₂ - a₂ ≤ 15 := by linarith
    nlinarith
  have hcard1 : (1 : ℝ) ≤ (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hpi : (6 : ℝ) / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hK0 : 0 ≤ (6 / Real.pi ^ 2) /
      (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) := by positivity
  have hK1 : (6 / Real.pi ^ 2) /
      (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have eE : Ccaso1 * B₀ * A * (S : ℝ) ^ 2 * (min B₀ A) ^ (-(1 / 100 : ℝ)) =
      Ccaso1 * A * B₀ * (S : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)) := by
    rw [min_comm B₀ A]; ring
  -- cota superior
  have hup := conta_le_inv hA hB g₀ (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃)
    (b₃ := b₃) ha₁ ha₂
  have hc1 := caso1 (A := B₀) (B₀ := A) (a₁ := a₂) (b₁ := b₂) (a₂ := a₁) (b₂ := b₁)
    (a₃ := max 0 (1 - b₃ - 1 / (A * B₀))) (b₃ := 1 - a₃) hB hBA.le hS (gTil g₀)
    ha₂ hab₂ hb₂ ha₁ hab₁ hb₁ (le_max_left _ _) (max_le (by linarith) (by linarith))
    (by linarith)
  rw [eE] at hc1
  have hM1 := arit_sup (A := A) (B₀ := B₀) (I₁ := b₁ - a₁) (I₂ := b₂ - a₂) (d := b₃ - a₃)
    (t := 1 - a₃ - max 0 (1 - b₃ - 1 / (A * B₀))) hAB hI₁ hI₂ hI hK0 hK1
    (by have := le_max_right 0 (1 - b₃ - 1 / (A * B₀)); linarith)
  rw [mul_div_assoc] at hc1
  -- cota inferior
  have hlow : A * B₀ * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
        ((6 / Real.pi ^ 2) / (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ)) -
      225 - Ccaso1 * A * B₀ * (S : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)) ≤
      (contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) := by
    rcases le_or_gt (1 / (A * B₀)) (b₃ - a₃) with hδb | hδb
    · have hlo := conta_ge_inv hA hB g₀ (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃)
        (b₃ := b₃) ha₁ ha₂
      have hc2 := caso1 (A := B₀) (B₀ := A) (a₁ := a₂) (b₁ := b₂) (a₂ := a₁) (b₂ := b₁)
        (a₃ := 1 - b₃) (b₃ := 1 - a₃ - 1 / (A * B₀)) hB hBA.le hS (gTil g₀)
        ha₂ hab₂ hb₂ ha₁ hab₁ hb₁ (by linarith) (by linarith) (by linarith)
      rw [eE, mul_div_assoc] at hc2
      have hM2 := arit_inf (A := A) (B₀ := B₀) (I₁ := b₁ - a₁) (I₂ := b₂ - a₂) (a₃ := a₃)
        (b₃ := b₃) hAB hI₁ hI₂ hI hK0 hK1
      have hlo' : (contaA1 B₀ A S (gTil g₀) a₂ b₂ a₁ b₁ (1 - b₃) (1 - a₃ - 1 / (A * B₀)) : ℝ) ≤
          contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃ := by exact_mod_cast hlo
      rw [abs_le] at hc2
      linarith [hc2.1]
    · have hM3 := arit_peq (A := A) (B₀ := B₀) (I₁ := b₁ - a₁) (I₂ := b₂ - a₂) (a₃ := a₃)
        (b₃ := b₃) hAB hI₁ hI₂ hI hK0 hK1 hab₃ hδb
      have h0 : (0 : ℝ) ≤ contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃ := by positivity
      have hE0 : 0 ≤ Ccaso1 * A * B₀ * (S : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)) := by
        have := Ccaso1_pos; positivity
      linarith
  have hup' : (contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) ≤
      contaA1 B₀ A S (gTil g₀) a₂ b₂ a₁ b₁ (max 0 (1 - b₃ - 1 / (A * B₀))) (1 - a₃) := by
    exact_mod_cast hup
  rw [abs_le] at hc1 ⊢
  rw [mul_div_assoc]
  constructor
  · linarith
  · linarith [hc1.2]

/-- **O Lema A.1 de Lü–Wang–Wu, provado**: `LemaA1 Cfin`. -/
theorem lemaA1_provado : LemaA1 Cfin := by
  intro A B₀ hA hB S _ hS g₀ a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃
  have hSpos : 1 ≤ S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hX := fator_ge_um hA hB hSpos
  have hCc := Ccaso1_pos
  have e1 : Ccaso1 * A * B₀ * (S : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)) =
      Ccaso1 * (A * B₀ * (S : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ))) := by ring
  have e2 : Cfin * A * B₀ * (S : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)) =
      (Ccaso1 + 225) * (A * B₀ * (S : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ))) := by
    unfold Cfin; ring
  rw [e2]
  rcases le_or_gt A B₀ with hAB | hBA
  · have h := caso1 hA hAB hS g₀ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃
    rw [e1] at h
    refine h.trans ?_
    nlinarith
  · have h := caso2 hA hB hBA hS g₀ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃
    rw [e1] at h
    refine h.trans ?_
    nlinarith

end H1Lichtman

#print axioms H1Lichtman.inv_congrA
#print axioms H1Lichtman.conta_le_inv
#print axioms H1Lichtman.conta_ge_inv
#print axioms H1Lichtman.caso2
#print axioms H1Lichtman.lemaA1_provado
