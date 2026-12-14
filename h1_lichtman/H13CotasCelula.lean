/-
# As cotas da discrepância em cada célula de r   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue ate terminar". Quinta peça do item (d) da etapa 1.3 (média nas bases,
  Lichtman Prop. 10.2): a discrepância #(Q ∧ div) − π·#Q numa célula de r, com Q = as condições de
  caixa do passeio relativo e os testes de bom estado. Célula boa: Cor. 10.1 na caixa externa e nas
  quatro faixas; célula ruim: cota pela caixa toda da célula; célula vazia: zero.

DEFINIÇÕES
  (nenhuma nova; usa fbox, loC, hiC, larg de H13CelulaRegular e cnt, discr, celula de H13ContaCelulas)
  π = ∏_{p ∈ ps} 1/(p+1),  E = errC C θ A B₀ ps = C·A·B₀·(∏p)^5·min(A,B₀)^{−θ}.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado; w_0 = (1, 0), k < K)
  * `faixa_le`, `faixa_le'` : numa faixa fechada da célula, #(S ∧ div) + π·#S ≤ 2π·A·B₀·M·(6/π²)/K + 2E.
  * `externa_abs` : na caixa externa semiaberta, |discr| ≤ 4E.
  * `fbox_zero` : as condições de caixa em j = 0 põem a base na caixa [A, 16A] × [B₀, 2B₀].
  * `celula_ruim` : em qualquer célula, |discr| ≤ 30π·A·B₀·(6/π²)/K + 2E.
  * `celula_Z` : se algum hi_j < 1/16 na célula, discr = 0.
  * `celula_boa` : se todos os lo_j ≥ 1/32, |w_{j,2}| ≤ W e o predicado dos testes é constante na
    célula, |discr| ≤ 12E + 120π·A·B₀·larg(W)·(6/π²)/K.

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` com C ≥ 0 (Lichtman Cor. 10.1; em H13Cor101 ela vem do Lema A.1 de Lü–Wang–Wu).
  * A, B₀ ≥ 2; ps primos com p ∤ (u_p,1, u_p,2).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman Cor. 10.1 e (10.7).
-/
import H13CelulaRegular
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 0. Regras na base -/

theorem cnt_congr_base {A B₀ : ℝ} {Q Q' : ℕ × ℕ → Prop} (h : ∀ v ∈ basePts A B₀, Q v ↔ Q' v) :
    cnt A B₀ Q = cnt A B₀ Q' := by
  classical
  unfold cnt
  congr 1
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, hq⟩; exact ⟨hv, (h v hv).mp hq⟩
  · rintro ⟨hv, hq⟩; exact ⟨hv, (h v hv).mpr hq⟩

theorem discr_congr_base {A B₀ : ℝ} {ps : Finset ℕ} {u : ℕ → ℤ × ℤ} {π : ℝ} {Q Q' : ℕ × ℕ → Prop}
    (h : ∀ v ∈ basePts A B₀, Q v ↔ Q' v) : discr A B₀ ps u π Q = discr A B₀ ps u π Q' := by
  unfold discr
  rw [cnt_congr_base h, cnt_congr_base (Q := fun v => Q v ∧ divP ps u v)
    (Q' := fun v => Q' v ∧ divP ps u v) (fun v hv => by rw [h v hv])]

theorem cnt_mono_base {A B₀ : ℝ} {Q Q' : ℕ × ℕ → Prop} (h : ∀ v ∈ basePts A B₀, Q v → Q' v) :
    cnt A B₀ Q ≤ cnt A B₀ Q' := by
  classical
  unfold cnt
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, h v hv.1 hv.2⟩

theorem divP_vazio (u : ℕ → ℤ × ℤ) (v : ℕ × ℕ) : divP ∅ u v := by
  intro p hp; exact absurd hp (Finset.notMem_empty p)

theorem cnt_divP_vazio (A B₀ : ℝ) (u : ℕ → ℤ × ℤ) (Q : ℕ × ℕ → Prop) :
    cnt A B₀ (fun v => Q v ∧ divP ∅ u v) = cnt A B₀ Q :=
  cnt_congr (fun v => ⟨fun h => h.1, fun h => ⟨h, divP_vazio u v⟩⟩)

theorem mainC_vazio (A B₀ : ℝ) (ps : Finset ℕ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    mainC A B₀ ps a₁ b₁ a₂ b₂ a₃ b₃ =
      (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * mainC A B₀ ∅ a₁ b₁ a₂ b₂ a₃ b₃ := by
  unfold mainC; rw [Finset.prod_empty]; ring

theorem errC_vazio_le {C θ A B₀ : ℝ} (hC : 0 ≤ C) (hA : 0 < A) (hB : 0 < B₀) {ps : Finset ℕ}
    (hps : ∀ p ∈ ps, p.Prime) : errC C θ A B₀ ∅ ≤ errC C θ A B₀ ps := by
  unfold errC
  rw [Finset.prod_empty, one_pow]
  have h1 : (1 : ℝ) ≤ (∏ p ∈ ps, (p : ℝ)) ^ 5 := by
    apply one_le_pow₀
    apply Finset.one_le_prod₀
    intro p hp
    exact_mod_cast (hps p hp).one_lt.le
  have hm : 0 < (min A B₀) ^ (-θ) := Real.rpow_pos_of_pos (lt_min hA hB) _
  have : 0 ≤ C * A * B₀ := by positivity
  have := mul_le_mul_of_nonneg_left h1 this
  have := mul_le_mul_of_nonneg_right this hm.le
  linarith

theorem errC_nonneg {C θ A B₀ : ℝ} (hC : 0 ≤ C) (hA : 0 < A) (hB : 0 < B₀) (ps : Finset ℕ) :
    0 ≤ errC C θ A B₀ ps := by
  unfold errC
  have hm : 0 < (min A B₀) ^ (-θ) := Real.rpow_pos_of_pos (lt_min hA hB) _
  have : (0 : ℝ) ≤ ∏ p ∈ ps, (p : ℝ) := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  positivity

theorem piP_nonneg (ps : Finset ℕ) : 0 ≤ ∏ p ∈ ps, (1 / ((p : ℝ) + 1)) :=
  Finset.prod_nonneg (fun p _ => by positivity)

theorem piP_le_one (ps : Finset ℕ) : ∏ p ∈ ps, (1 / ((p : ℝ) + 1)) ≤ 1 := by
  apply Finset.prod_le_one₀ (fun p _ => by positivity)
  intro p _
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  linarith

/-! ## 1. As cotas por célula -/

section Celulas

variable {C θ : ℝ} (hC : Cor101 C θ) (hC0 : 0 ≤ C) {A B₀ : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B₀)
  {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) {u : ℕ → ℤ × ℤ}
  (hu : ∀ p ∈ ps, ¬ ((p : ℤ) ∣ (u p).1 ∧ (p : ℤ) ∣ (u p).2))

include hC hC0 hA hB hps hu in
/-- Uma faixa (ou caixa) fechada numa célula: `#(S ∧ div) + π·#S ≤ 2π·A·B₀·M·(6/π²)/K + 2E`. -/
theorem faixa_le {K : ℕ} (hK : 0 < K) {k : ℕ} (hk : k < K) {a₁ b₁ a₂ b₂ M : ℝ} (h1 : 1 ≤ a₁)
    (h3 : b₁ ≤ 16) (h4 : 1 ≤ a₂) (h6 : b₂ ≤ 16) (hM : max (b₁ - a₁) 0 * max (b₂ - a₂) 0 ≤ M) :
    (cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ ((k : ℝ) / K) (((k : ℝ) + 1) / K) v ∧
        divP ps u v) : ℝ) +
      (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) *
        (cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ ((k : ℝ) / K) (((k : ℝ) + 1) / K) v) : ℝ) ≤
      2 * (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * A * B₀ * M * (6 / Real.pi ^ 2) / K +
        2 * errC C θ A B₀ ps := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B₀ := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hkK : ((k : ℝ) + 1) / K ≤ 1 := by
    rw [div_le_one hK0]; have : k + 1 ≤ K := hk; exact_mod_cast this
  have h7 : (0 : ℝ) ≤ (k : ℝ) / K := by positivity
  have hE := errC_nonneg (θ := θ) hC0 hA0 hB0 ps
  have hE0 := errC_vazio_le (θ := θ) hC0 hA0 hB0 hps
  have hE0' := errC_nonneg (θ := θ) hC0 hA0 hB0 (∅ : Finset ℕ)
  have hb := cnt_F_le hC hA hB hps hu (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    (a₃ := (k : ℝ) / K) (b₃ := ((k : ℝ) + 1) / K) h1 h3 h4 h6 h7 hkK hE
  have hb0 := cnt_F_le hC hA hB (ps := ∅) (u := u) (fun p hp => absurd hp (Finset.notMem_empty p))
    (fun p hp => absurd hp (Finset.notMem_empty p)) (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    (a₃ := (k : ℝ) / K) (b₃ := ((k : ℝ) + 1) / K) h1 h3 h4 h6 h7 hkK hE0'
  rw [cnt_divP_vazio, Finset.prod_empty] at hb0
  have e3 : max (((k : ℝ) + 1) / K - (k : ℝ) / K) 0 = 1 / K := by
    rw [show ((k : ℝ) + 1) / K - (k : ℝ) / K = 1 / K by field_simp; ring]
    exact max_eq_left (by positivity)
  rw [e3] at hb hb0
  set π := ∏ p ∈ ps, (1 / ((p : ℝ) + 1)) with hπ
  have hπ0 : 0 ≤ π := piP_nonneg ps
  have hπ1 : π ≤ 1 := piP_le_one ps
  set X := max (b₁ - a₁) 0 * max (b₂ - a₂) 0 with hX
  have hc : (0 : ℝ) ≤ 6 / Real.pi ^ 2 := by positivity
  have e1 : A * B₀ * max (b₁ - a₁) 0 * max (b₂ - a₂) 0 * (1 / K) * (6 / Real.pi ^ 2) * π =
      π * A * B₀ * X * (6 / Real.pi ^ 2) / K := by rw [hX]; field_simp
  have e2 : A * B₀ * max (b₁ - a₁) 0 * max (b₂ - a₂) 0 * (1 / K) * (6 / Real.pi ^ 2) * 1 =
      A * B₀ * X * (6 / Real.pi ^ 2) / K := by rw [hX]; field_simp
  rw [e1] at hb
  rw [e2] at hb0
  have hXM : π * A * B₀ * X * (6 / Real.pi ^ 2) / K ≤ π * A * B₀ * M * (6 / Real.pi ^ 2) / K := by
    apply div_le_div_of_nonneg_right _ hK0.le
    have : 0 ≤ π * A * B₀ := by positivity
    have := mul_le_mul_of_nonneg_left hM this
    nlinarith
  have hπb : π * (cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ ((k : ℝ) / K)
      (((k : ℝ) + 1) / K) v) : ℝ) ≤ π * (A * B₀ * X * (6 / Real.pi ^ 2) / K) + π * errC C θ A B₀ ∅ :=
    by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hb0 hπ0
  have e4 : π * (A * B₀ * X * (6 / Real.pi ^ 2) / K) = π * A * B₀ * X * (6 / Real.pi ^ 2) / K := by
    ring
  have hπE : π * errC C θ A B₀ ∅ ≤ errC C θ A B₀ ps := by nlinarith
  have e5 : 2 * π * A * B₀ * M * (6 / Real.pi ^ 2) / K =
      π * A * B₀ * M * (6 / Real.pi ^ 2) / K + π * A * B₀ * M * (6 / Real.pi ^ 2) / K := by ring
  linarith

include hC hC0 hA hB hps hu in
/-- `faixa_le` para um predicado contido numa faixa. -/
theorem faixa_le' {K : ℕ} (hK : 0 < K) {k : ℕ} (hk : k < K) (S : ℕ × ℕ → Prop) {a₁ b₁ a₂ b₂ M : ℝ}
    (hS : ∀ v ∈ basePts A B₀, S v → caixaF A B₀ a₁ b₁ a₂ b₂ ((k : ℝ) / K) (((k : ℝ) + 1) / K) v)
    (h1 : 1 ≤ a₁) (h3 : b₁ ≤ 16) (h4 : 1 ≤ a₂) (h6 : b₂ ≤ 16)
    (hM : max (b₁ - a₁) 0 * max (b₂ - a₂) 0 ≤ M) :
    (cnt A B₀ (fun v => S v ∧ divP ps u v) : ℝ) + (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * (cnt A B₀ S : ℝ) ≤
      2 * (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * A * B₀ * M * (6 / Real.pi ^ 2) / K +
        2 * errC C θ A B₀ ps := by
  have hf := faixa_le hC hC0 hA hB hps hu hK hk h1 h3 h4 h6 hM
  have c1 : cnt A B₀ (fun v => S v ∧ divP ps u v) ≤ cnt A B₀ (fun v =>
      caixaF A B₀ a₁ b₁ a₂ b₂ ((k : ℝ) / K) (((k : ℝ) + 1) / K) v ∧ divP ps u v) :=
    cnt_mono_base (fun v hv h => ⟨hS v hv h.1, h.2⟩)
  have c2 : cnt A B₀ S ≤ cnt A B₀ (fun v =>
      caixaF A B₀ a₁ b₁ a₂ b₂ ((k : ℝ) / K) (((k : ℝ) + 1) / K) v) :=
    cnt_mono_base (fun v hv h => hS v hv h)
  have hπ0 := piP_nonneg ps
  have c1' : (cnt A B₀ (fun v => S v ∧ divP ps u v) : ℝ) ≤ cnt A B₀ (fun v =>
      caixaF A B₀ a₁ b₁ a₂ b₂ ((k : ℝ) / K) (((k : ℝ) + 1) / K) v ∧ divP ps u v) := by
    exact_mod_cast c1
  have c2' : (cnt A B₀ S : ℝ) ≤ cnt A B₀ (fun v =>
      caixaF A B₀ a₁ b₁ a₂ b₂ ((k : ℝ) / K) (((k : ℝ) + 1) / K) v) := by exact_mod_cast c2
  have := mul_le_mul_of_nonneg_left c2' hπ0
  linarith

include hC hC0 hA hB hps hu in
/-- A caixa externa semiaberta: `|discr| ≤ 4E`. -/
theorem externa_abs {K : ℕ} (hK : 0 < K) {k : ℕ} (hk : k < K) {a₁ b₁ a₂ b₂ : ℝ} (h1 : 1 ≤ a₁)
    (h2 : a₁ ≤ b₁) (h3 : b₁ ≤ 16) (h4 : 1 ≤ a₂) (h5 : a₂ ≤ b₂) (h6 : b₂ ≤ 16) :
    |discr A B₀ ps u (∏ p ∈ ps, (1 / ((p : ℝ) + 1)))
        (caixaH A B₀ a₁ b₁ a₂ b₂ ((k : ℝ) / K) (((k : ℝ) + 1) / K))| ≤ 4 * errC C θ A B₀ ps := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B₀ := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hkK : ((k : ℝ) + 1) / K ≤ 1 := by
    rw [div_le_one hK0]; have : k + 1 ≤ K := hk; exact_mod_cast this
  have h7 : (0 : ℝ) ≤ (k : ℝ) / K := by positivity
  have h8 : (k : ℝ) / K ≤ ((k : ℝ) + 1) / K := div_le_div_of_nonneg_right (by linarith) hK0.le
  have ha := cnt_H_abs hC hA hB hps hu h1 h2 h3 h4 h5 h6 h7 h8 hkK
  have ha0 := cnt_H_abs hC hA hB (ps := ∅) (u := u) (fun p hp => absurd hp (Finset.notMem_empty p))
    (fun p hp => absurd hp (Finset.notMem_empty p)) h1 h2 h3 h4 h5 h6 h7 h8 hkK
  rw [cnt_divP_vazio] at ha0
  have hE0 := errC_vazio_le (θ := θ) hC0 hA0 hB0 hps
  have hπ0 := piP_nonneg ps
  have hπ1 := piP_le_one ps
  rw [mainC_vazio] at ha
  unfold discr
  set π := ∏ p ∈ ps, (1 / ((p : ℝ) + 1))
  set m0 := mainC A B₀ ∅ a₁ b₁ a₂ b₂ ((k : ℝ) / K) (((k : ℝ) + 1) / K)
  set c1 := (cnt A B₀ (fun v => caixaH A B₀ a₁ b₁ a₂ b₂ ((k : ℝ) / K) (((k : ℝ) + 1) / K) v ∧
    divP ps u v) : ℝ)
  set c0 := (cnt A B₀ (caixaH A B₀ a₁ b₁ a₂ b₂ ((k : ℝ) / K) (((k : ℝ) + 1) / K)) : ℝ)
  have e : c1 - π * c0 = (c1 - π * m0) - π * (c0 - m0) := by ring
  rw [e]
  have h0' : |π * (c0 - m0)| ≤ 2 * errC C θ A B₀ ps := by
    rw [abs_mul, abs_of_nonneg hπ0]
    have : |c0 - m0| ≤ 2 * errC C θ A B₀ ∅ := ha0
    have hE00 := errC_nonneg (θ := θ) hC0 hA0 hB0 (∅ : Finset ℕ)
    nlinarith [abs_nonneg (c0 - m0)]
  calc |(c1 - π * m0) - π * (c0 - m0)| ≤ |c1 - π * m0| + |π * (c0 - m0)| := abs_sub _ _
    _ ≤ 2 * errC C θ A B₀ ps + 2 * errC C θ A B₀ ps := add_le_add ha h0'
    _ = 4 * errC C θ A B₀ ps := by ring

/-- As condições de caixa em `j = 0`: a própria base na caixa. -/
theorem fbox_zero {n : ℕ} {w : Fin (n + 1) → ℤ × ℤ} (hw0 : w 0 = (1, 0)) {A' B' : ℝ} {v : ℕ × ℕ}
    (hF : fbox w A' B' v) : A' ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ 16 * A' ∧ B' ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) ≤ 2 * B' := by
  obtain ⟨h1, h2, h3, h4⟩ := hF 0
  rw [tau_zero hw0, mul_one] at h1 h2 h3 h4
  have e : (((w 0).2 : ℤ) : ℝ) / (v.1 : ℝ) = 0 := by rw [hw0]; simp
  rw [e, sub_zero] at h3 h4
  exact ⟨h1, h2, h3, h4⟩

include hC hC0 hA hB hps hu in
/-- **Célula ruim**: cota grossa pela caixa toda da célula. -/
theorem celula_ruim {n : ℕ} {w : Fin (n + 1) → ℤ × ℤ} (hw0 : w 0 = (1, 0)) {K : ℕ} (hK : 0 < K)
    {k : ℕ} (hk : k < K) (Fb : ℕ × ℕ → Prop) :
    |discr A B₀ ps u (∏ p ∈ ps, (1 / ((p : ℝ) + 1)))
        (fun v => (fbox w A B₀ v ∧ Fb v) ∧ celula K v = k)| ≤
      30 * (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * A * B₀ * (6 / Real.pi ^ 2) / K + 2 * errC C θ A B₀ ps := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B₀ := by linarith
  have hπ0 := piP_nonneg ps
  refine le_trans (abs_discr_le A B₀ ps u hπ0 _) ?_
  set F := caixaF A B₀ 1 16 1 2 ((k : ℝ) / K) (((k : ℝ) + 1) / K)
  have himp : ∀ v ∈ basePts A B₀, ((fbox w A B₀ v ∧ Fb v) ∧ celula K v = k) → F v := by
    rintro v _ ⟨⟨hf, _⟩, hc⟩
    obtain ⟨g1, g2, g3, g4⟩ := fbox_zero hw0 hf
    obtain ⟨c1, c2⟩ := (celula_iff hK v k).mp hc
    refine ⟨?_, ?_, ?_, ?_, c1, c2.le⟩
    · rw [le_div_iff₀ hA0]; linarith
    · rw [div_le_iff₀ hA0]; linarith
    · rw [le_div_iff₀ hB0]; linarith
    · rw [div_le_iff₀ hB0]; linarith
  have hc1 := cnt_mono_base (A := A) (B₀ := B₀)
    (Q := fun v => ((fbox w A B₀ v ∧ Fb v) ∧ celula K v = k) ∧ divP ps u v)
    (Q' := fun v => F v ∧ divP ps u v) (fun v hv h => ⟨himp v hv h.1, h.2⟩)
  have hc2 := cnt_mono_base (A := A) (B₀ := B₀)
    (Q := fun v => (fbox w A B₀ v ∧ Fb v) ∧ celula K v = k) (Q' := F) himp
  have hf := faixa_le hC hC0 hA hB hps hu hK hk (a₁ := 1) (b₁ := 16) (a₂ := 1) (b₂ := 2) (M := 15)
    le_rfl le_rfl le_rfl (by norm_num) (by norm_num)
  have hc1' : (cnt A B₀ (fun v => ((fbox w A B₀ v ∧ Fb v) ∧ celula K v = k) ∧ divP ps u v) : ℝ) ≤
      cnt A B₀ (fun v => F v ∧ divP ps u v) := by exact_mod_cast hc1
  have hc2' : (cnt A B₀ (fun v => (fbox w A B₀ v ∧ Fb v) ∧ celula K v = k) : ℝ) ≤ cnt A B₀ F := by
    exact_mod_cast hc2
  have e : 2 * (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * A * B₀ * 15 * (6 / Real.pi ^ 2) / K =
      30 * (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * A * B₀ * (6 / Real.pi ^ 2) / K := by ring
  rw [e] at hf
  have := mul_le_mul_of_nonneg_left hc2' hπ0
  linarith

/-- **Célula vazia**: se algum `τ_j < 1/16` em toda a célula, nenhuma base passa nas caixas. -/
theorem celula_Z {n : ℕ} {w : Fin (n + 1) → ℤ × ℤ} (hw0 : w 0 = (1, 0)) {A' B' : ℝ} (hA0 : 0 < A')
    {K : ℕ} (hK : 0 < K) {k : ℕ} {j : Fin (n + 1)} (hj : hiC w K k j < 1 / 16)
    (ps : Finset ℕ) (u : ℕ → ℤ × ℤ) (π : ℝ) (Fb : ℕ × ℕ → Prop) :
    discr A' B' ps u π (fun v => (fbox w A' B' v ∧ Fb v) ∧ celula K v = k) = 0 := by
  apply discr_vazio
  rintro v _ ⟨⟨hf, _⟩, hc⟩
  obtain ⟨g1, g2, _, _⟩ := fbox_zero hw0 hf
  obtain ⟨c1, c2⟩ := (celula_iff hK v k).mp hc
  obtain ⟨_, hh⟩ := tau_entre w hK c1 c2.le j
  have h1 := (hf j).1
  have hx0 : (0 : ℝ) ≤ v.1 := by linarith
  have := mul_le_mul_of_nonneg_left hh hx0
  nlinarith

include hC hC0 hA hB hps hu in
/-- **Célula boa**: (todos os τ_j ≥ 1/32 e os testes constantes na célula)
`|discr| ≤ 12E + 120·π·A·B₀·larg·(6/π²)/K`. -/
theorem celula_boa {n : ℕ} {w : Fin (n + 1) → ℤ × ℤ} (hw0 : w 0 = (1, 0)) {K : ℕ} (hK : 0 < K)
    {k : ℕ} (hk : k < K) (h32 : ∀ j, 1 / 32 ≤ loC w K k j) {W : ℝ}
    (hW : ∀ j, |((w j).2 : ℝ)| ≤ W) (Fb : ℕ × ℕ → Prop) (β : Prop)
    (hFb : ∀ v ∈ basePts A B₀, celula K v = k → (Fb v ↔ β)) :
    |discr A B₀ ps u (∏ p ∈ ps, (1 / ((p : ℝ) + 1)))
        (fun v => (fbox w A B₀ v ∧ Fb v) ∧ celula K v = k)| ≤
      12 * errC C θ A B₀ ps +
        120 * (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * A * B₀ * larg W A B₀ K * (6 / Real.pi ^ 2) / K := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B₀ := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hE := errC_nonneg (θ := θ) hC0 hA0 hB0 ps
  have hπ0 := piP_nonneg ps
  have hW0 : 0 ≤ W := le_trans (abs_nonneg _) (hW 0)
  have hlarg0 : 0 ≤ larg W A B₀ K := by unfold larg; positivity
  set π := ∏ p ∈ ps, (1 / ((p : ℝ) + 1)) with hπdef
  have hRHS : 0 ≤ 12 * errC C θ A B₀ ps + 120 * π * A * B₀ * larg W A B₀ K * (6 / Real.pi ^ 2) / K := by
    have : 0 ≤ 120 * π * A * B₀ * larg W A B₀ K * (6 / Real.pi ^ 2) / K := by positivity
    linarith
  have hlo : ∀ j, 0 < loC w K k j := fun j => by linarith [h32 j]
  by_cases hβ : β
  swap
  · rw [discr_vazio]
    · simpa using hRHS
    · rintro v hv ⟨⟨_, hfb⟩, hc⟩
      exact hβ ((hFb v hv hc).mp hfb)
  rw [discr_congr_base (Q' := fun v => fbox w A B₀ v ∧ celula K v = k)
    (fun v hv => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hFb v hv h.2).mpr hβ⟩, h.2⟩⟩)]
  by_cases hO : a1o w K k ≤ b1o w K k ∧ a2o w A B₀ K k ≤ b2o w A B₀ K k
  swap
  · rw [discr_vazio]
    · simpa using hRHS
    · rintro v _ ⟨hf, hc⟩
      obtain ⟨c1, c2⟩ := (celula_iff hK v k).mp hc
      obtain ⟨o1, o2, o3, o4⟩ := fora hA0 hB0 hK hw0 hlo c1 c2.le hf
      exact hO ⟨le_trans o1 o2, le_trans o3 o4⟩
  obtain ⟨hO1, hO2⟩ := hO
  set a := (k : ℝ) / K with ha
  set b := ((k : ℝ) + 1) / K with hb
  set H := caixaH A B₀ (a1o w K k) (b1o w K k) (a2o w A B₀ K k) (b2o w A B₀ K k) a b with hH
  have hiff : ∀ v ∈ basePts A B₀, (fbox w A B₀ v ∧ celula K v = k) ↔ (H v ∧ fbox w A B₀ v) := by
    intro v _
    constructor
    · rintro ⟨hf, hc⟩
      obtain ⟨c1, c2⟩ := (celula_iff hK v k).mp hc
      obtain ⟨o1, o2, o3, o4⟩ := fora hA0 hB0 hK hw0 hlo c1 c2.le hf
      exact ⟨⟨o1, o2, o3, o4, c1, c2⟩, hf⟩
    · rintro ⟨⟨_, _, _, _, c1, c2⟩, hf⟩
      exact ⟨hf, (celula_iff hK v k).mpr ⟨c1, c2⟩⟩
  rw [discr_congr_base hiff]
  have hsplit := discr_split A B₀ ps u π H (fbox w A B₀)
  have hext : |discr A B₀ ps u π H| ≤ 4 * errC C θ A B₀ ps :=
    externa_abs hC hC0 hA hB hps hu hK hk (um_le_a1o K hw0 k) hO1 (b1o_le K hw0 k)
      (um_le_a2o A B₀ K hw0 k) hO2 (le_trans (b2o_le A B₀ K hw0 k) (by norm_num))
  obtain ⟨l1, l2, l3, l4⟩ := larguras hA0 hB0 hK h32 hW
  have ua1 := um_le_a1o K hw0 k
  have ub1 := b1o_le K hw0 k
  have ua2 := um_le_a2o A B₀ K hw0 k
  have ub2 := b2o_le A B₀ K hw0 k
  -- as quatro faixas
  set S1 := caixaF A B₀ (a1o w K k) (min (a1i w K k) (b1o w K k)) (a2o w A B₀ K k) (b2o w A B₀ K k) a b
  set S2 := caixaF A B₀ (max (b1i w K k) (a1o w K k)) (b1o w K k) (a2o w A B₀ K k) (b2o w A B₀ K k) a b
  set S3 := caixaF A B₀ (a1o w K k) (b1o w K k) (a2o w A B₀ K k) (min (a2i w A B₀ K k) (b2o w A B₀ K k)) a b
  set S4 := caixaF A B₀ (a1o w K k) (b1o w K k) (max (b2i w A B₀ K k) (a2o w A B₀ K k)) (b2o w A B₀ K k) a b
  have hcov : ∀ v ∈ basePts A B₀, (H v ∧ ¬ fbox w A B₀ v) → S1 v ∨ S2 v ∨ S3 v ∨ S4 v := by
    rintro v _ ⟨⟨o1, o2, o3, o4, c1, c2⟩, hnf⟩
    have hn : ¬ (a1i w K k ≤ (v.1 : ℝ) / A ∧ (v.1 : ℝ) / A ≤ b1i w K k ∧
        a2i w A B₀ K k ≤ (v.2 : ℝ) / B₀ ∧ (v.2 : ℝ) / B₀ ≤ b2i w A B₀ K k) := by
      rintro ⟨i1, i2, i3, i4⟩
      exact hnf (dentro hA0 hB0 hK hw0 hlo c1 c2.le i1 i2 i3 i4)
    rcases cobre o1 o2 o3 o4 hn with h | h | h | h
    · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, c1, c2.le⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, c1, c2.le⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, c1, c2.le⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, c1, c2.le⟩))
  -- as contagens nas faixas
  have q4 : ∀ (P1 P2 P3 P4 : ℕ × ℕ → Prop), (cnt A B₀ (fun v => P1 v ∨ P2 v ∨ P3 v ∨ P4 v) : ℝ) ≤
      cnt A B₀ P1 + cnt A B₀ P2 + cnt A B₀ P3 + cnt A B₀ P4 := by
    intro P1 P2 P3 P4
    have a1 := cnt_or A B₀ P1 (fun v => P2 v ∨ P3 v ∨ P4 v)
    have a2 := cnt_or A B₀ P2 (fun v => P3 v ∨ P4 v)
    have a3 := cnt_or A B₀ P3 P4
    have : cnt A B₀ (fun v => P1 v ∨ P2 v ∨ P3 v ∨ P4 v) ≤
        cnt A B₀ P1 + cnt A B₀ P2 + cnt A B₀ P3 + cnt A B₀ P4 := by omega
    exact_mod_cast this
  have hd1 : (cnt A B₀ (fun v => (H v ∧ ¬ fbox w A B₀ v) ∧ divP ps u v) : ℝ) ≤
      cnt A B₀ (fun v => S1 v ∧ divP ps u v) + cnt A B₀ (fun v => S2 v ∧ divP ps u v) +
      cnt A B₀ (fun v => S3 v ∧ divP ps u v) + cnt A B₀ (fun v => S4 v ∧ divP ps u v) := by
    refine le_trans ?_ (q4 _ _ _ _)
    exact_mod_cast cnt_mono_base (fun v hv h => by
      rcases hcov v hv h.1 with g | g | g | g
      · exact Or.inl ⟨g, h.2⟩
      · exact Or.inr (Or.inl ⟨g, h.2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨g, h.2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨g, h.2⟩)))
  have hd2 : (cnt A B₀ (fun v => H v ∧ ¬ fbox w A B₀ v) : ℝ) ≤
      cnt A B₀ S1 + cnt A B₀ S2 + cnt A B₀ S3 + cnt A B₀ S4 := by
    refine le_trans ?_ (q4 _ _ _ _)
    exact_mod_cast cnt_mono_base (fun v hv h => hcov v hv h)
  -- as larguras
  have m15 : max (b2o w A B₀ K k - a2o w A B₀ K k) 0 ≤ 15 := max_le (by linarith) (by norm_num)
  have m15' : max (b1o w K k - a1o w K k) 0 ≤ 15 := max_le (by linarith) (by norm_num)
  have w1 : max (min (a1i w K k) (b1o w K k) - a1o w K k) 0 ≤ larg W A B₀ K :=
    max_le (by linarith [min_le_left (a1i w K k) (b1o w K k)]) hlarg0
  have w2 : max (b1o w K k - max (b1i w K k) (a1o w K k)) 0 ≤ larg W A B₀ K :=
    max_le (by linarith [le_max_left (b1i w K k) (a1o w K k)]) hlarg0
  have w3 : max (min (a2i w A B₀ K k) (b2o w A B₀ K k) - a2o w A B₀ K k) 0 ≤ larg W A B₀ K :=
    max_le (by linarith [min_le_left (a2i w A B₀ K k) (b2o w A B₀ K k)]) hlarg0
  have w4 : max (b2o w A B₀ K k - max (b2i w A B₀ K k) (a2o w A B₀ K k)) 0 ≤ larg W A B₀ K :=
    max_le (by linarith [le_max_left (b2i w A B₀ K k) (a2o w A B₀ K k)]) hlarg0
  have hM1 : max (min (a1i w K k) (b1o w K k) - a1o w K k) 0 *
      max (b2o w A B₀ K k - a2o w A B₀ K k) 0 ≤ 15 * larg W A B₀ K := by
    calc _ ≤ larg W A B₀ K * 15 := mul_le_mul w1 m15 (le_max_right _ _) hlarg0
      _ = _ := by ring
  have hM2 : max (b1o w K k - max (b1i w K k) (a1o w K k)) 0 *
      max (b2o w A B₀ K k - a2o w A B₀ K k) 0 ≤ 15 * larg W A B₀ K := by
    calc _ ≤ larg W A B₀ K * 15 := mul_le_mul w2 m15 (le_max_right _ _) hlarg0
      _ = _ := by ring
  have hM3 : max (b1o w K k - a1o w K k) 0 *
      max (min (a2i w A B₀ K k) (b2o w A B₀ K k) - a2o w A B₀ K k) 0 ≤ 15 * larg W A B₀ K :=
    mul_le_mul m15' w3 (le_max_right _ _) (by norm_num)
  have hM4 : max (b1o w K k - a1o w K k) 0 *
      max (b2o w A B₀ K k - max (b2i w A B₀ K k) (a2o w A B₀ K k)) 0 ≤ 15 * larg W A B₀ K :=
    mul_le_mul m15' w4 (le_max_right _ _) (by norm_num)
  have f1 := faixa_le' hC hC0 hA hB hps hu hK hk S1 (a₁ := a1o w K k)
    (b₁ := min (a1i w K k) (b1o w K k)) (a₂ := a2o w A B₀ K k) (b₂ := b2o w A B₀ K k)
    (fun v _ h => h) ua1 (le_trans (min_le_right _ _) ub1) ua2 (by linarith) hM1
  have f2 := faixa_le' hC hC0 hA hB hps hu hK hk S2 (a₁ := max (b1i w K k) (a1o w K k))
    (b₁ := b1o w K k) (a₂ := a2o w A B₀ K k) (b₂ := b2o w A B₀ K k)
    (fun v _ h => h) (le_trans ua1 (le_max_right _ _)) ub1 ua2 (by linarith) hM2
  have f3 := faixa_le' hC hC0 hA hB hps hu hK hk S3 (a₁ := a1o w K k) (b₁ := b1o w K k)
    (a₂ := a2o w A B₀ K k) (b₂ := min (a2i w A B₀ K k) (b2o w A B₀ K k))
    (fun v _ h => h) ua1 ub1 ua2 (le_trans (min_le_right _ _) (by linarith)) hM3
  have f4 := faixa_le' hC hC0 hA hB hps hu hK hk S4 (a₁ := a1o w K k) (b₁ := b1o w K k)
    (a₂ := max (b2i w A B₀ K k) (a2o w A B₀ K k)) (b₂ := b2o w A B₀ K k)
    (fun v _ h => h) ua1 ub1 (le_trans ua2 (le_max_right _ _)) (by linarith) hM4
  rw [← hπdef] at f1 f2 f3 f4
  have hstr : |discr A B₀ ps u π (fun v => H v ∧ ¬ fbox w A B₀ v)| ≤
      8 * π * A * B₀ * (15 * larg W A B₀ K) * (6 / Real.pi ^ 2) / K + 8 * errC C θ A B₀ ps := by
    refine le_trans (abs_discr_le A B₀ ps u hπ0 _) ?_
    have h2' := mul_le_mul_of_nonneg_left hd2 hπ0
    rw [mul_add, mul_add, mul_add] at h2'
    have e8 : 8 * π * A * B₀ * (15 * larg W A B₀ K) * (6 / Real.pi ^ 2) / K =
        4 * (2 * π * A * B₀ * (15 * larg W A B₀ K) * (6 / Real.pi ^ 2) / K) := by ring
    rw [e8]
    linarith
  have e : discr A B₀ ps u π (fun v => H v ∧ fbox w A B₀ v) =
      discr A B₀ ps u π H - discr A B₀ ps u π (fun v => H v ∧ ¬ fbox w A B₀ v) := by
    rw [hsplit]; ring
  rw [e]
  calc |discr A B₀ ps u π H - discr A B₀ ps u π (fun v => H v ∧ ¬ fbox w A B₀ v)|
      ≤ |discr A B₀ ps u π H| + |discr A B₀ ps u π (fun v => H v ∧ ¬ fbox w A B₀ v)| := abs_sub _ _
    _ ≤ 4 * errC C θ A B₀ ps +
        (8 * π * A * B₀ * (15 * larg W A B₀ K) * (6 / Real.pi ^ 2) / K + 8 * errC C θ A B₀ ps) :=
        add_le_add hext hstr
    _ = _ := by ring

end Celulas

end H1Lichtman

#print axioms H1Lichtman.faixa_le
#print axioms H1Lichtman.externa_abs
#print axioms H1Lichtman.celula_boa
#print axioms H1Lichtman.celula_ruim
#print axioms H1Lichtman.celula_Z
#print axioms H1Lichtman.faixa_le'
