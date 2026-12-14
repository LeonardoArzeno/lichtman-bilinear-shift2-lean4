/-
# Uma célula regular em r: caixa externa, caixa interna e as faixas   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue ate terminar". Quarta peça do item (d) da etapa 1.3 (média nas bases,
  Lichtman Prop. 10.2): numa célula [k/K, (k+1)/K] de r em que todos os τ_j ficam ≥ 1/32, as
  condições de caixa do passeio relativo (10.5) ficam entre duas caixas da Cor. 10.1, e a diferença
  é coberta por quatro faixas de largura ≤ 16384·W/K + 64·W/(A·B₀).

DEFINIÇÕES
  loC, hiC w K k j : o menor e o maior dos valores de τ_j = w_{j,1} + r·w_{j,2} nas pontas da célula.
  omC w A B₀ j     = |w_{j,2}|/(A·B₀).
  fbox w A B₀ v    : para todo j, A ≤ x·τ_j ≤ 16A e B₀ ≤ y·τ_j − w_{j,2}/x ≤ 2B₀ (τ_j em r = r_v).
  a1o … b2o        : a caixa externa  [max_j 1/hi_j, min_j 16/lo_j] × [max_j (1−ω_j)/hi_j, min_j (2+ω_j)/lo_j].
  a1i … b2i        : a caixa interna  [max_j 1/lo_j, min_j 16/hi_j] × [max_j (1+ω_j)/lo_j, min_j (2−ω_j)/hi_j].
  larg W A B₀ K    = 16384·W/K + 64·W/(A·B₀).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado; w_0 = (1, 0))
  * `tau_entre` : na célula, lo_j ≤ τ_j(r) ≤ hi_j;  `hi_sub_lo` : hi_j − lo_j = |w_{j,2}|/K.
  * `um_le_a1o`, `b1o_le`, `um_le_a2o`, `b2o_le` : a caixa externa está em [1, 16] × [1, 2].
  * `fora` : (todo lo_j > 0) fbox ∧ r_v na célula ⟹ caixa externa.
  * `dentro` : (todo lo_j > 0) caixa interna ∧ r_v na célula ⟹ fbox.
  * `cobre` : externa ∧ ¬interna ⟹ uma das quatro faixas.
  * `larguras` : (todo lo_j ≥ 1/32, |w_{j,2}| ≤ W) as quatro diferenças de extremos ≤ larg W A B₀ K.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (10.5)–(10.6) e a prova da Prop. 10.2 (malha de lado h).
-/
import H13ContaCelulas
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Os valores de τ numa célula -/

section Celula

variable {n : ℕ} (w : Fin (n + 1) → ℤ × ℤ) (A B₀ : ℝ) (K : ℕ)

/-- O menor dos valores de `τ_j` nas pontas da célula `k`. -/
noncomputable def loC (k : ℕ) (j : Fin (n + 1)) : ℝ :=
  min (tauR ((k : ℝ) / K) (w j)) (tauR (((k : ℝ) + 1) / K) (w j))

/-- O maior. -/
noncomputable def hiC (k : ℕ) (j : Fin (n + 1)) : ℝ :=
  max (tauR ((k : ℝ) / K) (w j)) (tauR (((k : ℝ) + 1) / K) (w j))

/-- `ω_j = |w_{j,2}|/(A·B₀)`. -/
noncomputable def omC (j : Fin (n + 1)) : ℝ := |((w j).2 : ℝ)| / (A * B₀)

/-- **As condições de caixa do passeio relativo** sobre a base `v = (x, y)`: para todo `j`,
`A ≤ x·τ_j ≤ 16A` e `B₀ ≤ y·τ_j − w_{j,2}/x ≤ 2B₀`, com `τ_j = τ_{r_v}(w_j)`. -/
def fbox (v : ℕ × ℕ) : Prop :=
  ∀ j, A ≤ (v.1 : ℝ) * tauR (rV v) (w j) ∧ (v.1 : ℝ) * tauR (rV v) (w j) ≤ 16 * A ∧
    B₀ ≤ (v.2 : ℝ) * tauR (rV v) (w j) - ((w j).2 : ℝ) / v.1 ∧
    (v.2 : ℝ) * tauR (rV v) (w j) - ((w j).2 : ℝ) / v.1 ≤ 2 * B₀

/-- Caixa externa e interna (extremos). -/
noncomputable def a1o (k : ℕ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j => 1 / hiC w K k j)
noncomputable def b1o (k : ℕ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => 16 / loC w K k j)
noncomputable def a2o (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => (1 - omC w A B₀ j) / hiC w K k j)
noncomputable def b2o (k : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => (2 + omC w A B₀ j) / loC w K k j)
noncomputable def a1i (k : ℕ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j => 1 / loC w K k j)
noncomputable def b1i (k : ℕ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => 16 / hiC w K k j)
noncomputable def a2i (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => (1 + omC w A B₀ j) / loC w K k j)
noncomputable def b2i (k : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => (2 - omC w A B₀ j) / hiC w K k j)

theorem tau_entre {K : ℕ} (hK : 0 < K) {k : ℕ} {r : ℝ} (hr : (k : ℝ) / K ≤ r)
    (hr' : r ≤ ((k : ℝ) + 1) / K) (j : Fin (n + 1)) :
    loC w K k j ≤ tauR r (w j) ∧ tauR r (w j) ≤ hiC w K k j := by
  unfold loC hiC
  have e1 : tauR r (w j) - tauR ((k : ℝ) / K) (w j) = (r - (k : ℝ) / K) * (w j).2 := by
    unfold tauR; ring
  have e2 : tauR (((k : ℝ) + 1) / K) (w j) - tauR r (w j) = (((k : ℝ) + 1) / K - r) * (w j).2 := by
    unfold tauR; ring
  rcases le_total 0 ((w j).2 : ℝ) with h | h
  · have h1 : 0 ≤ (r - (k : ℝ) / K) * (w j).2 := mul_nonneg (by linarith) h
    have h2 : 0 ≤ (((k : ℝ) + 1) / K - r) * (w j).2 := mul_nonneg (by linarith) h
    exact ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  · have h1 : (r - (k : ℝ) / K) * (w j).2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    have h2 : (((k : ℝ) + 1) / K - r) * (w j).2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_left _ _)⟩

theorem hi_sub_lo {K : ℕ} (hK : 0 < K) (k : ℕ) (j : Fin (n + 1)) :
    hiC w K k j - loC w K k j = |((w j).2 : ℝ)| / K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  unfold hiC loC
  rw [max_sub_min_eq_abs]
  have e : tauR (((k : ℝ) + 1) / K) (w j) - tauR ((k : ℝ) / K) (w j) = ((w j).2 : ℝ) / K := by
    unfold tauR; field_simp; ring
  rw [e, abs_div, abs_of_pos hK0]

theorem lo_le_hi (k : ℕ) (j : Fin (n + 1)) : loC w K k j ≤ hiC w K k j := by
  unfold loC hiC; exact min_le_max

variable {w}

theorem tau_zero (hw0 : w 0 = (1, 0)) (r : ℝ) : tauR r (w 0) = 1 := by
  rw [hw0]; unfold tauR; simp

theorem lo_zero (hw0 : w 0 = (1, 0)) (k : ℕ) : loC w K k 0 = 1 := by
  unfold loC; rw [tau_zero hw0, tau_zero hw0]; simp

theorem hi_zero (hw0 : w 0 = (1, 0)) (k : ℕ) : hiC w K k 0 = 1 := by
  unfold hiC; rw [tau_zero hw0, tau_zero hw0]; simp

theorem om_zero (hw0 : w 0 = (1, 0)) : omC w A B₀ 0 = 0 := by
  unfold omC; rw [hw0]; simp

/-! ## 2. Externa e interna -/

theorem um_le_a1o (hw0 : w 0 = (1, 0)) (k : ℕ) : 1 ≤ a1o w K k := by
  have := Finset.le_sup' (fun j => 1 / hiC w K k j) (Finset.mem_univ 0)
  simp only [hi_zero K hw0, div_one] at this
  unfold a1o; exact this

theorem b1o_le (hw0 : w 0 = (1, 0)) (k : ℕ) : b1o w K k ≤ 16 := by
  have := Finset.inf'_le (fun j => 16 / loC w K k j) (Finset.mem_univ 0)
  simp only [lo_zero K hw0, div_one] at this
  unfold b1o; exact this

theorem um_le_a2o (hw0 : w 0 = (1, 0)) (k : ℕ) : 1 ≤ a2o w A B₀ K k := by
  have := Finset.le_sup' (fun j => (1 - omC w A B₀ j) / hiC w K k j) (Finset.mem_univ 0)
  simp only [hi_zero K hw0, om_zero A B₀ hw0, sub_zero, div_one] at this
  unfold a2o; exact this

theorem b2o_le (hw0 : w 0 = (1, 0)) (k : ℕ) : b2o w A B₀ K k ≤ 2 := by
  have := Finset.inf'_le (fun j => (2 + omC w A B₀ j) / loC w K k j) (Finset.mem_univ 0)
  simp only [lo_zero K hw0, om_zero A B₀ hw0, add_zero, div_one] at this
  unfold b2o; exact this

theorem um_le_a1i (hw0 : w 0 = (1, 0)) (k : ℕ) : 1 ≤ a1i w K k := by
  have := Finset.le_sup' (fun j => 1 / loC w K k j) (Finset.mem_univ 0)
  simp only [lo_zero K hw0, div_one] at this
  unfold a1i; exact this

theorem abs_div_le {c x A : ℝ} (hA : 0 < A) (hx : A ≤ x) : |c / x| ≤ |c| / A := by
  rw [abs_div, abs_of_pos (lt_of_lt_of_le hA hx)]
  exact div_le_div_of_nonneg_left (abs_nonneg c) hA hx

/-- **A caixa externa**: as condições de caixa numa célula regular implicam a caixa externa. -/
theorem fora {A B₀ : ℝ} (hA : 0 < A) (hB : 0 < B₀) {K : ℕ} (hK : 0 < K) (hw0 : w 0 = (1, 0))
    {k : ℕ} (hlo : ∀ j, 0 < loC w K k j) {v : ℕ × ℕ} (hr : (k : ℝ) / K ≤ rV v)
    (hr' : rV v ≤ ((k : ℝ) + 1) / K) (hF : fbox w A B₀ v) :
    a1o w K k ≤ (v.1 : ℝ) / A ∧ (v.1 : ℝ) / A ≤ b1o w K k ∧
      a2o w A B₀ K k ≤ (v.2 : ℝ) / B₀ ∧ (v.2 : ℝ) / B₀ ≤ b2o w A B₀ K k := by
  have hxA : A ≤ (v.1 : ℝ) := by
    have := (hF 0).1; rw [tau_zero hw0, mul_one] at this; exact this
  have hx0 : (0 : ℝ) ≤ v.1 := by linarith
  have hy0 : (0 : ℝ) ≤ v.2 := Nat.cast_nonneg _
  have key : ∀ j, 1 / hiC w K k j ≤ (v.1 : ℝ) / A ∧ (v.1 : ℝ) / A ≤ 16 / loC w K k j ∧
      (1 - omC w A B₀ j) / hiC w K k j ≤ (v.2 : ℝ) / B₀ ∧
      (v.2 : ℝ) / B₀ ≤ (2 + omC w A B₀ j) / loC w K k j := by
    intro j
    obtain ⟨h1, h2, h3, h4⟩ := hF j
    obtain ⟨hl, hh⟩ := tau_entre w hK hr hr' j
    have hlo' := hlo j
    have hhi' : 0 < hiC w K k j := lt_of_lt_of_le hlo' (lo_le_hi w K k j)
    have hq := abs_div_le (c := ((w j).2 : ℝ)) hA hxA
    have hom : omC w A B₀ j * B₀ = |((w j).2 : ℝ)| / A := by
      unfold omC; field_simp
    have hq1 := (abs_le.mp hq).1
    have hq2 := (abs_le.mp hq).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ hhi' hA]
      nlinarith [mul_le_mul_of_nonneg_left hh hx0]
    · rw [div_le_div_iff₀ hA hlo']
      nlinarith [mul_le_mul_of_nonneg_left hl hx0]
    · rw [div_le_div_iff₀ hhi' hB]
      nlinarith [mul_le_mul_of_nonneg_left hh hy0]
    · rw [div_le_div_iff₀ hB hlo']
      nlinarith [mul_le_mul_of_nonneg_left hl hy0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.sup'_le _ _ (fun j _ => (key j).1)
  · exact Finset.le_inf' _ _ (fun j _ => (key j).2.1)
  · exact Finset.sup'_le _ _ (fun j _ => (key j).2.2.1)
  · exact Finset.le_inf' _ _ (fun j _ => (key j).2.2.2)

/-- **A caixa interna**: dentro dela as condições de caixa valem em toda a célula regular. -/
theorem dentro {A B₀ : ℝ} (hA : 0 < A) (hB : 0 < B₀) {K : ℕ} (hK : 0 < K) (hw0 : w 0 = (1, 0))
    {k : ℕ} (hlo : ∀ j, 0 < loC w K k j) {v : ℕ × ℕ} (hr : (k : ℝ) / K ≤ rV v)
    (hr' : rV v ≤ ((k : ℝ) + 1) / K) (h1 : a1i w K k ≤ (v.1 : ℝ) / A)
    (h2 : (v.1 : ℝ) / A ≤ b1i w K k) (h3 : a2i w A B₀ K k ≤ (v.2 : ℝ) / B₀)
    (h4 : (v.2 : ℝ) / B₀ ≤ b2i w A B₀ K k) : fbox w A B₀ v := by
  have hxA : A ≤ (v.1 : ℝ) := by
    have := le_trans (um_le_a1i K hw0 k) h1
    rwa [le_div_iff₀ hA, one_mul] at this
  have hx0 : (0 : ℝ) ≤ v.1 := by linarith
  have hy0 : (0 : ℝ) ≤ v.2 := Nat.cast_nonneg _
  intro j
  obtain ⟨hl, hh⟩ := tau_entre w hK hr hr' j
  have hlo' := hlo j
  have hhi' : 0 < hiC w K k j := lt_of_lt_of_le hlo' (lo_le_hi w K k j)
  have g1 : 1 / loC w K k j ≤ (v.1 : ℝ) / A :=
    le_trans (Finset.le_sup' (fun j => 1 / loC w K k j) (Finset.mem_univ j)) h1
  have g2 : (v.1 : ℝ) / A ≤ 16 / hiC w K k j :=
    le_trans h2 (Finset.inf'_le (fun j => 16 / hiC w K k j) (Finset.mem_univ j))
  have g3 : (1 + omC w A B₀ j) / loC w K k j ≤ (v.2 : ℝ) / B₀ :=
    le_trans (Finset.le_sup' (fun j => (1 + omC w A B₀ j) / loC w K k j) (Finset.mem_univ j)) h3
  have g4 : (v.2 : ℝ) / B₀ ≤ (2 - omC w A B₀ j) / hiC w K k j :=
    le_trans h4 (Finset.inf'_le (fun j => (2 - omC w A B₀ j) / hiC w K k j) (Finset.mem_univ j))
  rw [div_le_div_iff₀ hlo' hA] at g1
  rw [div_le_div_iff₀ hA hhi'] at g2
  rw [div_le_div_iff₀ hlo' hB] at g3
  rw [div_le_div_iff₀ hB hhi'] at g4
  have hq := abs_div_le (c := ((w j).2 : ℝ)) hA hxA
  have hom : omC w A B₀ j * B₀ = |((w j).2 : ℝ)| / A := by
    unfold omC; field_simp
  have hq1 := (abs_le.mp hq).1
  have hq2 := (abs_le.mp hq).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hl hx0]
  · nlinarith [mul_le_mul_of_nonneg_left hh hx0]
  · nlinarith [mul_le_mul_of_nonneg_left hl hy0]
  · nlinarith [mul_le_mul_of_nonneg_left hh hy0]

/-- **As quatro faixas cobrem externa menos interna.** -/
theorem cobre {s t a1 b1 a2 b2 c1 d1 c2 d2 : ℝ} (hs1 : a1 ≤ s) (hs2 : s ≤ b1) (ht1 : a2 ≤ t)
    (ht2 : t ≤ b2) (hn : ¬ (c1 ≤ s ∧ s ≤ d1 ∧ c2 ≤ t ∧ t ≤ d2)) :
    (a1 ≤ s ∧ s ≤ min c1 b1 ∧ a2 ≤ t ∧ t ≤ b2) ∨ (max d1 a1 ≤ s ∧ s ≤ b1 ∧ a2 ≤ t ∧ t ≤ b2) ∨
      (a1 ≤ s ∧ s ≤ b1 ∧ a2 ≤ t ∧ t ≤ min c2 b2) ∨ (a1 ≤ s ∧ s ≤ b1 ∧ max d2 a2 ≤ t ∧ t ≤ b2) := by
  by_cases g1 : c1 ≤ s
  · by_cases g2 : s ≤ d1
    · by_cases g3 : c2 ≤ t
      · have g4 : ¬ t ≤ d2 := fun h => hn ⟨g1, g2, g3, h⟩
        push_neg at g4
        exact Or.inr (Or.inr (Or.inr ⟨hs1, hs2, max_le g4.le ht1, ht2⟩))
      · push_neg at g3
        exact Or.inr (Or.inr (Or.inl ⟨hs1, hs2, ht1, le_min g3.le ht2⟩))
    · push_neg at g2
      exact Or.inr (Or.inl ⟨max_le g2.le hs1, hs2, ht1, ht2⟩)
  · push_neg at g1
    exact Or.inl ⟨hs1, le_min g1.le hs2, ht1, ht2⟩

/-! ## 3. As larguras das faixas -/

theorem sup'_sub_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ) {c : ℝ}
    (h : ∀ j ∈ s, f j - g j ≤ c) : s.sup' hs f - s.sup' hs g ≤ c := by
  obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_sup' hs f
  have := Finset.le_sup' g hj
  rw [hfj]; linarith [h j hj]

theorem inf'_sub_inf'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ) {c : ℝ}
    (h : ∀ j ∈ s, f j - g j ≤ c) : s.inf' hs f - s.inf' hs g ≤ c := by
  obtain ⟨j, hj, hgj⟩ := Finset.exists_mem_eq_inf' hs g
  have := Finset.inf'_le f hj
  rw [hgj]; linarith [h j hj]

theorem inv_sub_inv_le {lo hi : ℝ} (h1 : 1 / 32 ≤ lo) (h2 : lo ≤ hi) :
    1 / lo - 1 / hi ≤ 1024 * (hi - lo) := by
  have hlo : 0 < lo := by linarith
  have hhi : 0 < hi := by linarith
  rw [div_sub_div _ _ hlo.ne' hhi.ne', div_le_iff₀ (mul_pos hlo hhi)]
  have hp : 1 ≤ 1024 * (lo * hi) := by nlinarith
  have := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h2)
  nlinarith

theorem inv_add_inv_le {lo hi : ℝ} (h1 : 1 / 32 ≤ lo) (h2 : lo ≤ hi) : 1 / lo + 1 / hi ≤ 64 := by
  have hlo : 0 < lo := by linarith
  have e1 : 1 / lo ≤ 32 := by rw [div_le_iff₀ hlo]; linarith
  have e2 : 1 / hi ≤ 32 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- A largura comum das faixas. -/
noncomputable def larg (W : ℝ) (A B₀ : ℝ) (K : ℕ) : ℝ := 16384 * W / K + 64 * W / (A * B₀)

theorem larguras {A B₀ : ℝ} (hA : 0 < A) (hB : 0 < B₀) {K : ℕ} (hK : 0 < K) {k : ℕ}
    (h32 : ∀ j, 1 / 32 ≤ loC w K k j) {W : ℝ} (hW : ∀ j, |((w j).2 : ℝ)| ≤ W) :
    a1i w K k - a1o w K k ≤ larg W A B₀ K ∧ b1o w K k - b1i w K k ≤ larg W A B₀ K ∧
      a2i w A B₀ K k - a2o w A B₀ K k ≤ larg W A B₀ K ∧
      b2o w A B₀ K k - b2i w A B₀ K k ≤ larg W A B₀ K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hAB : 0 < A * B₀ := mul_pos hA hB
  have hW0 : 0 ≤ W := le_trans (abs_nonneg _) (hW 0)
  have bd : ∀ j, hiC w K k j - loC w K k j ≤ W / K ∧ 0 ≤ omC w A B₀ j ∧
      omC w A B₀ j ≤ W / (A * B₀) := by
    intro j
    refine ⟨?_, ?_, ?_⟩
    · rw [hi_sub_lo w hK]; exact div_le_div_of_nonneg_right (hW j) hK0.le
    · unfold omC; positivity
    · unfold omC; exact div_le_div_of_nonneg_right (hW j) hAB.le
  have hL1 : W / K ≤ 16384 * W / K := by
    rw [div_le_div_iff_of_pos_right hK0]; linarith
  have hL2 : 0 ≤ 64 * W / (A * B₀) := by positivity
  have hL3 : 64 * (W / (A * B₀)) = 64 * W / (A * B₀) := by ring
  have per : ∀ j, 1 / loC w K k j - 1 / hiC w K k j ≤ 1024 * (W / K) ∧
      1 / loC w K k j + 1 / hiC w K k j ≤ 64 := by
    intro j
    have hl := h32 j
    have hlh := lo_le_hi w K k j
    refine ⟨le_trans (inv_sub_inv_le hl hlh) ?_, inv_add_inv_le hl hlh⟩
    exact mul_le_mul_of_nonneg_left (bd j).1 (by norm_num)
  unfold larg
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold a1i a1o
    refine sup'_sub_sup'_le _ _ _ (fun j _ => ?_)
    have := (per j).1
    have : 1024 * (W / K) ≤ 16384 * W / K := by
      rw [show 1024 * (W / K) = 1024 * W / K by ring, div_le_div_iff_of_pos_right hK0]; linarith
    linarith
  · unfold b1o b1i
    refine inf'_sub_inf'_le _ _ _ (fun j _ => ?_)
    have h := (per j).1
    have e : 16 / loC w K k j - 16 / hiC w K k j = 16 * (1 / loC w K k j - 1 / hiC w K k j) := by ring
    rw [e]
    have : 16 * (1024 * (W / K)) = 16384 * W / K := by ring
    nlinarith
  · unfold a2i a2o
    refine sup'_sub_sup'_le _ _ _ (fun j _ => ?_)
    obtain ⟨h1, h2⟩ := per j
    obtain ⟨_, ho1, ho2⟩ := bd j
    have e : (1 + omC w A B₀ j) / loC w K k j - (1 - omC w A B₀ j) / hiC w K k j =
        (1 / loC w K k j - 1 / hiC w K k j) + omC w A B₀ j * (1 / loC w K k j + 1 / hiC w K k j) := by
      ring
    rw [e]
    have hlo0 : 0 < loC w K k j := by linarith [h32 j]
    have hhi0 : 0 < hiC w K k j := lt_of_lt_of_le hlo0 (lo_le_hi w K k j)
    have hc : 0 ≤ 1 / loC w K k j + 1 / hiC w K k j :=
      add_nonneg (div_nonneg zero_le_one hlo0.le) (div_nonneg zero_le_one hhi0.le)
    have := mul_le_mul ho2 h2 hc (div_nonneg hW0 hAB.le)
    have : 1024 * (W / K) ≤ 16384 * W / K := by
      rw [show 1024 * (W / K) = 1024 * W / K by ring, div_le_div_iff_of_pos_right hK0]; linarith
    nlinarith
  · unfold b2o b2i
    refine inf'_sub_inf'_le _ _ _ (fun j _ => ?_)
    obtain ⟨h1, h2⟩ := per j
    obtain ⟨_, ho1, ho2⟩ := bd j
    have e : (2 + omC w A B₀ j) / loC w K k j - (2 - omC w A B₀ j) / hiC w K k j =
        2 * (1 / loC w K k j - 1 / hiC w K k j) +
          omC w A B₀ j * (1 / loC w K k j + 1 / hiC w K k j) := by
      ring
    rw [e]
    have hlo0 : 0 < loC w K k j := by linarith [h32 j]
    have hhi0 : 0 < hiC w K k j := lt_of_lt_of_le hlo0 (lo_le_hi w K k j)
    have hc : 0 ≤ 1 / loC w K k j + 1 / hiC w K k j :=
      add_nonneg (div_nonneg zero_le_one hlo0.le) (div_nonneg zero_le_one hhi0.le)
    have := mul_le_mul ho2 h2 hc (div_nonneg hW0 hAB.le)
    have : 2048 * (W / K) ≤ 16384 * W / K := by
      rw [show 2048 * (W / K) = 2048 * W / K by ring, div_le_div_iff_of_pos_right hK0]; linarith
    nlinarith

end Celula

end H1Lichtman

#print axioms H1Lichtman.fora
#print axioms H1Lichtman.dentro
#print axioms H1Lichtman.cobre
#print axioms H1Lichtman.larguras
